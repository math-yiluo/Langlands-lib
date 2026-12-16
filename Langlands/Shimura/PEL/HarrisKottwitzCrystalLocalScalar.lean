import Langlands.Shimura.PEL.HarrisKottwitzCrystalIntegralDual
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAction
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedIso
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationPullback
import Langlands.RingTheory.PrimeLocalRationalScalar
import Langlands.AbelianScheme.PDivisibleGroupDieudonneRank

/-! # Prime-local scalar reflection via Dieudonné modules -/

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open scoped TensorProduct NumberField

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)

private theorem valuation_nonneg_of_witt [CharP k p] [PerfectRing k p] (q : ℚ)
    (h : (q : L) ∈ (algebraMap W L).range) : 0 ≤ (q : ℚ_[p]).valuation := by
  let : CharZero L := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  obtain ⟨y, hy⟩ := h
  have he : (q.num : W) = y * q.den := by
    apply IsFractionRing.injective W L
    rw [map_intCast, map_mul, map_natCast, hy, Rat.cast_def]
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)).symm
  have hn : ¬p ∣ q.den := by
    intro hd
    have hc := congrArg (WittVector.constantCoeff (p := p) (R := k)) he
    rw [map_intCast, map_mul, map_natCast, (CharP.cast_eq_zero_iff k p _).mpr hd,
      mul_zero, CharP.intCast_eq_zero_iff k p] at hc
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, Fact.out, Int.natCast_dvd.mp hc, hd⟩ q.reduced
  rw [Padic.valuation_ratCast, padicValRat_def, padicValNat.eq_zero_of_not_dvd hn]
  omega

variable (Δ : VirtualDieudonne p k) {X Y : AbelianScheme (Spec (CommRingCat.of k))}
local notation "M" => Δ.realization.obj (X.pDivisibleGroup p)

private theorem valuation_nonneg_of_multiple
    (hd : letI := Δ.charP; letI := Δ.perfect; 0 < Module.finrank W (M).X)
    (μ lam : HomP p X Y) (hlam : IsPrimeToPQuasiIsogeny p lam)
    (q : ℚ) (hq : homPToHom0 p X Y μ = q • homPToHom0 p X Y lam) :
    0 ≤ (q : ℚ_[p]).valuation := by
  let := Δ.charP
  let := Δ.perfect
  let b := Module.finBasis W (M).X
  let i : Fin (Module.finrank W (M).X) := ⟨0, hd⟩
  let w := (Δ.integralEquiv lam hlam).symm (b i)
  have hw : Δ.integralPull lam w = b i := (Δ.integralEquiv lam hlam).apply_symm_apply _
  have h := congrArg (Δ.pull p k X Y) hq
  rw [Δ.pull_smul, Δ.pull_homP, Δ.pull_homP] at h
  have hp := DFunLike.congr_fun h ((1 : L) ⊗ₜ[W] w)
  rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul, hw] at hp
  have hc := congrArg (fun v => (b.baseChange L).repr v i) hp
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, map_smul,
    Finsupp.smul_apply, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul, smul_eq_mul, mul_one] at hc
  exact valuation_nonneg_of_witt (k := k) q ⟨_, hc⟩

/-- A rational proportionality between two prime-local isomorphisms of abelian
varieties of positive dimension over an algebraically closed field comes from a prime-local unit. -/
def localScalarOfMultiple
    [IsAlgClosed k] (g : ℕ) (hg : 0 < g) (hdim : X.HasRelativeDimension g)
    (μ lam : HomP p X Y) (hμ : IsPrimeToPQuasiIsogeny p μ) (hlam : IsPrimeToPQuasiIsogeny p lam)
    (q : ℚˣ) (hq : homPToHom0 p X Y μ = (q : ℚ) • homPToHom0 p X Y lam) :
    {u : (PrimeLocalIntegers p)ˣ // μ = (u : PrimeLocalIntegers p) • lam} := by
  let := Δ.charP
  let := Δ.perfect
  have hd : 0 < Module.finrank W (M).X := by
    rw [Δ.realization.finrank_eq_height _ _ (X.pDivisibleGroup_hasHeight p hdim)]
    exact Nat.mul_pos (by decide) hg
  have h₁ := Δ.valuation_nonneg_of_multiple hd μ lam hlam _ hq
  have h₂ := Δ.valuation_nonneg_of_multiple hd lam μ hμ (q⁻¹ : ℚˣ) (by
    rw [hq, smul_smul, Units.inv_mul, one_smul])
  refine ⟨PrimeLocalIntegers.unitOfRat p q h₁ h₂,
    homPToHom0_injective_of_multiplicationIsogeny p X Y ?_⟩
  rw [homPToHom0_smul, PrimeLocalIntegers.toRat_unitOfRat, hq]

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {k : Type} [Field k] [IsAlgClosed k] {P : Prerequisites.{0}}
variable {b : Spec (CommRingCat.of k) ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X Y : HarrisKottwitzPrimeLocalTuple Dat P b}

local notation "BX" => X.abelian
local notation "BY" => Y.abelian
local notation "WX" => X.dualWitness
local notation "WY" => Y.dualWitness
local notation "DX" => (WX).dual P
local notation "DY" => (WY).dual P

private theorem pullback_isPrimeToP {S₁ : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    (P : Prerequisites.{0}) {B B' : AbelianScheme S₁}
    (u : DualWitness B) (w : DualWitness B') (f : HomP p B B') (lam : HomP p B' (w.dual P))
    (hf : IsPrimeToPQuasiIsogeny p f) (hlam : IsPrimeToPQuasiIsogeny p lam) :
    IsPrimeToPQuasiIsogeny p (u.pullbackP P p w f lam) :=
  (hf.comp hlam).comp (u.isPrimeToPQuasiIsogeny_dualP P w hf)


set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000
/-- Upgrade a prime-local isomorphism over an algebraically closed field to one of
Harris tuples using its rational compatibilities and the integral crystal. -/
def primeToPIsoOfCrystalCompatibilities (Δ : PEL.KottwitzPointCount.VirtualDieudonne p k)
    (f : (CoefficientExtension.of BX : PrimeToPCategory p (Spec (CommRingCat.of k))) ≅
      CoefficientExtension.of BY)
    (l : Hom0 BX BY) (hf : homPToHom0 p BX BY f.hom = l)
    (ha : ∀ a : A, comp0 _ _ _ (X.rationalAction a).asHom l =
      comp0 _ _ _ l (Y.rationalAction a).asHom)
    (q : ℚˣ) (hq : (WX).rationalPullback P WY l (homPToHom0 p BY DY Y.polarization) =
      (q : ℚ) • homPToHom0 p BX DX X.polarization) : PrimeToPIso X Y := by
  have hn : 0 < n := lt_trans Nat.zero_lt_one D.rank_gt_one
  have hg : 0 < Module.finrank ℚ E * n ^ 2 := Nat.mul_pos Module.finrank_pos (pow_pos hn 2)
  let μ : HomP p BX DX := (WX).pullbackP P p WY f.hom Y.polarization
  have hμ : IsPrimeToPQuasiIsogeny p μ := by
    have he : IsPrimeToPQuasiIsogeny p f.hom := f.isIso_hom
    exact pullback_isPrimeToP p P WX WY f.hom Y.polarization he Y.isPolarization.1
  have heq : homPToHom0 p BX DX μ = (q : ℚ) • homPToHom0 p BX DX X.polarization := by
    dsimp only [μ]
    rw [DualWitness.homPToHom0_pullbackP, hf]
    exact hq
  let v := Δ.localScalarOfMultiple (X := BX) (Y := DX) _ hg X.dimension μ X.polarization hμ
    X.isPolarization.1 q heq
  refine ⟨f, ?_, v.1, v.2⟩
  intro x
  apply homPToHom0_injective_of_multiplicationIsogeny p BX BY
  change homPToHom0 p BX BY (compP p BX BX BY (X.action x).asHom f.hom) =
    homPToHom0 p BX BY (compP p BX BY BY f.hom (Y.action x).asHom)
  have hx : (X.rationalAction (x : A)).asHom =
      homPToHom0 p BX BX (X.action x).asHom :=
    congrArg (fun z : End0 BX => z.asHom) (X.rationalAction_order x)
  have hy : (Y.rationalAction (x : A)).asHom =
      homPToHom0 p BY BY (Y.action x).asHom :=
    congrArg (fun z : End0 BY => z.asHom) (Y.rationalAction_order x)
  rw [homPToHom0_compP, homPToHom0_compP, hf, ← hx, ← hy]
  exact ha (x : A)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
