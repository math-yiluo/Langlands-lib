import Langlands.Shimura.PEL.HarrisKottwitzMarkingWeil
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWeilTower
import Langlands.Shimura.PEL.HarrisKottwitzVirtualIsogeny
import Langlands.Geometry.FormalGroup.PDivisibleSplitOrderAction

/-! # Changing the abelian scheme of a virtual frame -/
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
    [Algebra ℚ A] [IsScalarTower ℚ E A]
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
open private VirtualDatum.frameOperator_eq from Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

section
variable {k : Type} [Field k] {B B' : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Y' : DualWitness B'} {Δ : VirtualDieudonne p k}

local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "i₀" => weilTowerIso P Y Δ

/-- The condition on characters determines the comparison of dual towers. -/
theorem IsWeilDual.eq_weilTowerIso {i : Gd ≅ (G).dual Δ.exactness}
    (hi : IsWeilDual B Y Δ i) : i = i₀ := by
  have h := IsWeilDual.natural i (i₀) hi (isWeilDual_weilTowerIso P Y Δ) (𝟙 B)
  erw [DualWitness.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, PDivisibleGroup.Hom.dual_id] at h
  erw [Category.id_comp, Category.comp_id] at h
  exact Iso.ext h

variable {δ : D.rationalInvolution.Points U.field.Carrier}
    {action : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}

section
variable (C U Y Δ)

/-- Crystalline coordinates for a specified rational form. The pairing
is evaluated on rational vectors using the canonical Weil comparison. -/
structure PairedFrame (δ : D.rationalInvolution.Points J)
    (action : A →ₐ[ℚ] End0 B) (π : End0 B) (μ : Hom0 B (Y.dual P)) where
  ι : J →+* QW
  η : letI := Δ.charP
      letI := Δ.perfect
      V →+ Module.Dual QW S
  scale : QWˣ
  extends_padic : letI := Δ.charP
                  letI := Δ.perfect
                  ∀ a, ι (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a
  sigma : letI := Δ.charP
          letI := Δ.perfect
          ∀ a, ι (U.frobenius a) = σ (ι a)
  fixed : letI := Δ.charP
          letI := Δ.perfect
          ∀ z, z ∈ ι.range ↔ σ^[r] z = z
  injective : Function.Injective η
  span : Submodule.span QW (Set.range η) = ⊤
  scalar : ∀ (a : J) x, η (a • x) = ι a • η x
  left : ∀ (a : A) (x : V) z, η ((1 ⊗ₜ[ℚ] a) * x) z = η x (Δ.pull p k B B (action a).asHom z)
  frobenius : letI := Δ.charP
              letI := Δ.perfect
              ∀ x z, η (virtualPhi U δ x) ((M).rationalFrobenius z) = σ (η x z)
  period : ∀ x z, η ((virtualPhi U δ)^[r] x) (Δ.pull p k B B π.asHom z) = η x z
  pairing : ∀ x y, η x (frameOperator (i₀) μ (η y)) =
    scale.val * ι (D.harrisHodgePELFormBaseChange C J x y)

end

/-- Clearing Witt denominators in the definition of a virtual frame is
 equivalent to evaluating the rational pairing operator. -/
theorem isVirtualFrame_iff_nonempty_pairedFrame :
    IsVirtualFrame (C := C) U B Y Δ δ action π μ ↔ Nonempty (PairedFrame C U Y Δ δ action π μ) := by
  let := Δ.charP
  let := Δ.perfect
  constructor
  · rintro ⟨i, ι, η, d, hi, hι, hσ, hr, hinj, hspan, hlin, ha, hf, hp, hμ⟩
    obtain rfl := hi.eq_weilTowerIso
    refine ⟨⟨ι, η, d, hι, hσ, hr, hinj, hspan, hlin, ha, hf, hp, ?_⟩⟩
    intro x y
    obtain ⟨b, m, hb, h⟩ := hμ y
    apply mul_left_cancel₀ b.ne_zero
    rw [← smul_eq_mul, ← map_smul, ← VirtualDatum.frameOperator_eq (i₀) μ _ b m hb, ← mul_assoc]
    exact h x
  · rintro ⟨q⟩
    refine ⟨i₀, q.ι, q.η, q.scale, isWeilDual_weilTowerIso P Y Δ, q.extends_padic,
      q.sigma, q.fixed, q.injective, q.span, q.scalar, q.left, q.frobenius, q.period, ?_⟩
    intro y
    obtain ⟨a, l, hl⟩ := exists_scaled_dual QW (q.η y)
    have he : ∀ z, algebraMap W QW (l z) = (a : QW) * q.η y (1 ⊗ₜ[W] z) := by
      intro z
      have hh := DFunLike.congr_fun hl (1 ⊗ₜ[W] z)
      change l z • (1 : QW) = _ at hh
      rw [Algebra.smul_def, mul_one] at hh
      exact hh
    refine ⟨a, l, he, ?_⟩
    intro x
    have hx := congrArg (q.η x) (VirtualDatum.frameOperator_eq (i₀) μ (q.η y) a l he)
    rw [map_smul, q.pairing, smul_eq_mul, ← mul_assoc] at hx
    exact hx

variable {action' : A →ₐ[ℚ] End0 B'} {π' : End0 B'} {μ' : Hom0 B' (Y'.dual P)}

/-- Move the coordinates by the inverse rational isomorphism. The Weil
comparison on the source gives the same scale for the pulled-back form. -/
def PairedFrame.pullback (q : PairedFrame C U Y' Δ δ action' π' μ')
    (e : Rationalization.of B ≅ Rationalization.of B')
    (ha : ∀ a, comp0 _ _ _ (action' a).asHom e.inv = comp0 _ _ _ e.inv (action a).asHom)
    (hp : comp0 _ _ _ π'.asHom e.inv = comp0 _ _ _ e.inv π.asHom)
    (he : μ = Y.rationalPullback P Y' e.hom μ') : PairedFrame C U Y Δ δ action π μ := by
  let := Δ.charP
  let := Δ.perfect
  let u := (pullEquiv Δ e).symm
  let η := u.dualMap.toLinearMap.toAddMonoidHom.comp q.η
  have hu (a : Hom0 B B) (b : Hom0 B' B')
      (h : comp0 _ _ _ b e.inv = comp0 _ _ _ e.inv a) (z : S) :
      Δ.pull p k B' B' b (u z) = u (Δ.pull p k B B a z) := by
    have H := congrArg (Δ.pull p k B' B) h
    rw [Δ.pull_comp, Δ.pull_comp] at H
    exact DFunLike.congr_fun H z
  refine ⟨q.ι, η, q.scale, q.extends_padic, q.sigma, q.fixed, u.dualMap.injective.comp q.injective,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Submodule.span QW (Set.range (u.dualMap.toLinearMap ∘ q.η)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, q.span, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u.dualMap.surjective
  · intro a x
    change u.dualMap (q.η (a • x)) = _
    rw [q.scalar a x, map_smul]
    rfl
  · intro a x z
    exact (q.left a x (u z)).trans (congrArg (q.η x) (hu _ _ (ha a) z))
  · intro x z
    have hF := Δ.realization.rationalMap_intertwines (virtualTowerMap p k
      (X := B') (Y := B) e.inv) z
    exact (congrArg (q.η (virtualPhi U δ x)) hF.symm).trans (q.frobenius x (u z))
  · intro x z
    exact (congrArg (q.η ((virtualPhi U δ)^[r] x)) (hu _ _ hp z).symm).trans (q.period x (u z))
  · intro x y
    subst μ
    exact (congrArg (q.η x) (pullEquiv_frameOperator _ _ (isWeilDual_weilTowerIso P Y Δ)
      (isWeilDual_weilTowerIso P Y' Δ) e μ' (q.η y))).trans (q.pairing x y)

end

local notation "κ" => LocalResidueClosure v.1

/-- The matching condition at the residue prime pulls back along an
identification respecting the algebra action and virtual Frobenius. -/
theorem MatchesAtP.pullback {X X' : VirtualDatum C P v r} {Δ : VirtualDieudonne p κ}
    {δ : D.rationalInvolution.Points J} {b : End0 X.abelian} {b' : End0 X'.abelian}
    (q : X'.MatchesAtP U Δ δ b') (e : Rationalization.of X.abelian ≅ Rationalization.of X'.abelian)
    (he : X.Intertwines X' e.hom)
    (hm : X.changeForm b = X.dualWitness.rationalPullback P X'.dualWitness e.hom (X'.changeForm b')) :
    X.MatchesAtP U Δ δ b := by
  have hi := Intertwines.inv (f := e) he
  unfold MatchesAtP at q ⊢
  obtain ⟨w⟩ := (isVirtualFrame_iff_nonempty_pairedFrame (k := κ) (C := C) (U := U) (Δ := Δ)
    (B := X'.abelian) (Y := X'.dualWitness) (P := P) (δ := δ) (π := X'.frobenius)
    (action := X'.action) (μ := X'.changeForm b')).mp q
  apply isVirtualFrame_iff_nonempty_pairedFrame.mpr
  exact ⟨w.pullback e hi.2 hi.1 hm⟩

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
