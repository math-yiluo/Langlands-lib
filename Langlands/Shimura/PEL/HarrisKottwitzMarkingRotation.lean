import Langlands.Shimura.PEL.HarrisKottwitzMarkingAtPTransport
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPComparison

/-! # Frobenius rotation of crystalline coordinates -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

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
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
namespace VirtualDatum
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "σ" => WittVector.FractionRing.frobenius p k
open VirtualWitt
open AlgebraInvolution hiding map_mul map_one

namespace PairedFrame

private theorem embedding_orbit (i j : J →+* QW) [CharP k p] [PerfectRing k p]
    (hi : ∀ a, i (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a)
    (hj : ∀ a, j (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a) :
    ∃ n : ℕ, ∀ x, i ((U.frobenius ^ n) x) = j x := by
  let : Algebra ℚ_[p] QW := (DieudonneModule.padicToWittFraction p k).toAlgebra
  let f : J →ₐ[ℚ_[p]] QW := { i with commutes' := hi }
  let g : J →ₐ[ℚ_[p]] QW := { j with commutes' := hj }
  have := U.cyclic.1
  let orbit (s : Fin r) := f.comp (U.frobenius ^ s.val).toAlgHom
  have hcard : Nat.card (J →ₐ[ℚ_[p]] QW) ≤ Nat.card (Fin r) := by
    rw [Nat.card_fin]
    exact (card_algHom_le_finrank ℚ_[p] J QW).trans_eq U.cyclic.2.1
  have hinj : Function.Injective orbit := by
    intro a b h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := U.frobenius) (show a.val < _ by rw [U.cyclic.2.2.2.1]; exact a.isLt)
      (show b.val < _ by rw [U.cyclic.2.2.2.1]; exact b.isLt)
    exact AlgEquiv.ext fun x => f.injective (DFunLike.congr_fun h x)
  obtain ⟨s, hs⟩ := (hinj.bijective_of_nat_card_le hcard).2 g
  exact ⟨s.val, DFunLike.congr_fun hs⟩

variable {t : KottwitzTriple D p U.field.Carrier} {action : A →ₐ[ℚ] End0 B}
    {π : End0 B} {μ : Hom0 B (Y.dual P)}
    (q : PairedFrame C U Y Δ t.delta action π μ)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ))

local notation "φ" => virtualPhi U t.delta
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "ν" => Points.multiplier D.rationalInvolution J t.delta

/-- Precompose the coordinates by the twisted Frobenius, rotating the
coefficient embedding and dividing the scale by the embedded multiplier. -/
def rotate (q : PairedFrame C U Y Δ t.delta action π μ)
    (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ)) :
    PairedFrame C U Y Δ t.delta action π μ := by
  let := Δ.charP
  let := Δ.perfect
  let i := q.ι.comp U.frobenius.toRingEquiv.toRingHom
  let η := q.η.comp (phiLinear U t.delta).toAddMonoidHom
  have surj : Function.Surjective (φ) := phiLinear_surjective U t.delta
  have inj : Function.Injective (φ) := by
    intro x y h
    change changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom x * t.delta.val.1.inv =
      changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom y * t.delta.val.1.inv at h
    have h' := congrArg (· * t.delta.val.1.val) h
    rw [mul_assoc, mul_assoc, Units.inv_val, mul_one, mul_one] at h'
    let τ := U.frobenius.restrictScalars ℚ
    have e := congrArg (changeCoefficients τ.symm.toAlgHom) h'
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← changeCoefficients_comp,
      show τ.symm.toAlgHom.comp τ.toAlgHom = AlgHom.id ℚ J by ext a; exact τ.symm_apply_apply a,
      changeCoefficients_id] at e
    exact e
  refine ⟨i, η, q.scale * Units.map q.ι (ν)⁻¹, ?_, ?_, ?_, q.injective.comp inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    change q.ι (U.frobenius _) = _
    rw [U.frobenius.commutes, q.extends_padic]
  · exact fun a => q.sigma _
  · intro z
    rw [← q.fixed]
    exact ⟨fun ⟨x, hx⟩ => ⟨U.frobenius x, hx⟩, fun ⟨x, hx⟩ =>
      ⟨U.frobenius.symm x, by change q.ι (U.frobenius _) = z; rw [AlgEquiv.apply_symm_apply, hx]⟩⟩
  · change Submodule.span QW (Set.range (q.η ∘ φ)) = ⊤
    rw [Set.range_comp, surj.range_eq, Set.image_univ, q.span]
  · intro a x
    change q.η (phiLinear U t.delta (a • x)) = _
    rw [map_smulₛₗ, q.scalar]
    rfl
  · intro a x z
    change q.η (φ ((1 ⊗ₜ[ℚ] a) * x)) z = _
    unfold virtualPhi
    rw [map_mul (changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom), changeCoefficients_tmul, map_one, mul_assoc, q.left]
    rfl
  · exact fun x z => q.frobenius (φ x) z
  · intro x z
    change q.η (φ ((φ)^[r] x)) _ = _
    rw [← Function.iterate_succ_apply' (φ) r x, Function.iterate_succ_apply (φ) r x, q.period]
    rfl
  · intro x y
    have h := (KottwitzTriple.hodge_law C U t hm).step x y
    change (ν).val * H (φ x) (φ y) = U.frobenius (H x y) at h
    change q.η (φ x) (frameOperator _ μ (q.η (φ y))) =
      (q.scale.val * q.ι (ν).inv) * q.ι (U.frobenius (H x y))
    rw [q.pairing, ← h, mul_assoc, ← map_mul, ← mul_assoc, Units.inv_val, one_mul]

include q hm in
/-- Any prescribed embedding over the p-adic base can be used in a frame. -/
theorem exists_embedding (j : J →+* QW)
    (hj : letI := Δ.charP
          letI := Δ.perfect
          ∀ a, j (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a) :
    ∃ q' : PairedFrame C U Y Δ t.delta action π μ, q'.ι = j := by
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨n, hn⟩ := embedding_orbit (U := U) q.ι j q.extends_padic hj
  suffices ∀ m : ℕ, ∃ u : PairedFrame C U Y Δ t.delta action π μ,
      ∀ x, u.ι x = q.ι ((U.frobenius ^ m) x) by
    obtain ⟨u, hu⟩ := this n
    exact ⟨u, RingHom.ext fun x => (hu x).trans (hn x)⟩
  intro m
  induction m with
  | zero => exact ⟨q, fun x => rfl⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u.rotate hm, fun x => ?_⟩
    rw [pow_succ]
    exact hu (U.frobenius x)

end PairedFrame
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
