import Langlands.Endoscopy.GenericIntertwining.ArchimedeanQuotientTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReflection

/-! # Conjugation of radical quotients from an ambient component -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory MeasureTheory.Measure
open scoped NNReal
open private ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining
namespace SmoothModel.OpenRealization

universe u v z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type z} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (i : OpenRealization S R) {P Q T : ParabolicPair S} (k : R.maximalCompact)
  (τ : H ≃* H) (hτ : ∀ x, i.inc (τ x) = (k : G)⁻¹ * i.inc x * k)

/-- Push the representative and both parabolics forward. The given `τ` is pullback. -/
def outerLift (w : WeylLift P Q) : WeylLift (i.outer P k) (i.outer Q k) where
  rep := τ.symm w.rep
  levi := (i.outerLevi Q k τ hτ).trans (w.levi.trans (i.outerLevi P k τ hτ).symm)
  split := (i.outerSplit Q k).trans (w.split.trans (i.outerSplit P k).symm)
  conjM m := by
    apply τ.injective
    change (i.outerLevi P k τ hτ ((i.outerLevi P k τ hτ).symm
      (w.levi (i.outerLevi Q k τ hτ m))) : H) = τ ((τ.symm w.rep)⁻¹ * (m : H) * τ.symm w.rep)
    rw [ContinuousMulEquiv.apply_symm_apply, w.conjM, i.coe_outerLevi, map_mul, map_mul,
      map_inv, MulEquiv.apply_symm_apply]
  conjA X := by
    apply τ.injective
    rw [← i.outer_coverA P k τ hτ, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, w.conjA, i.outer_coverA Q k τ hτ, map_mul, map_mul,
      map_inv, MulEquiv.apply_symm_apply]

include hτ in
theorem inc_push (x : H) : i.inc (τ.symm x) = (k : G) * i.inc x * (k : G)⁻¹ := by
  have h := hτ (τ.symm x)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  group

include hτ in
theorem push_ad (x : H) (X : A) :
    S.ad (τ.symm x) (R.ad k X) = R.ad k (S.ad x X) := by
  rw [← i.ad_inc, ← i.ad_inc x, i.inc_push k τ hτ, ← R.ad_mul, inv_mul_cancel_right, R.ad_mul]

theorem opposite_eq (D : ParabolicPair S) : (i.ambient D).oppositeNilradical = D.oppositeNilradical := by
  have h : (i.ambient D).negativeRoots = D.negativeRoots := by
    ext α
    change (α ≠ 0 ∧ (i.ambient D).rootSpace α ≠ ⊥) ∧ α D.regularElement < 0 ↔ _
    rw [i.rootSpace_eq]
    rfl
  unfold ParabolicPair.oppositeNilradical
  rw [h, i.rootSpace_eq]

theorem outer_nil (D : ParabolicPair S) (X : A) :
    R.ad k X ∈ (i.outer D k).nilradical ↔ X ∈ D.nilradical := by
  rw [← i.nilradical_eq, ← i.nilradical_eq D]
  have hc := WeylLift.carries_compact (i.ambient D) k
  refine ⟨fun hx => ?_, fun hx => hc.push_nil hx⟩
  have h : R.ad (k : G)⁻¹ (R.ad k X) ∈ (i.ambient D).nilradical := hc.inverse.push_nil hx
  rwa [← R.ad_mul, inv_mul_cancel, R.ad_one] at h

theorem outer_opposite (D : ParabolicPair S) (X : A) :
    R.ad k X ∈ (i.outer D k).oppositeNilradical ↔ X ∈ D.oppositeNilradical := by
  rw [← i.opposite_eq, ← i.opposite_eq D]
  have hc := WeylLift.carries_compact (i.ambient D) k
  refine ⟨fun hx => ?_, fun hx => hc.push_opposite hx⟩
  have h : R.ad (k : G)⁻¹ (R.ad k X) ∈ (i.ambient D).oppositeNilradical := hc.inverse.push_opposite hx
  rwa [← R.ad_mul, inv_mul_cancel, R.ad_one] at h

variable (w : WeylLift P Q)

theorem outer_reverse (X : A) :
    R.ad k X ∈ (i.outerLift k τ hτ w).reverseSpace ↔ X ∈ w.reverseSpace := by
  change (_ ∈ (i.outer Q k).nilradical ∧ S.ad (τ.symm w.rep)⁻¹ (R.ad k X) ∈
    (i.outer P k).oppositeNilradical) ↔ (X ∈ Q.nilradical ∧ S.ad w.rep⁻¹ X ∈ P.oppositeNilradical)
  rw [i.outer_nil, ← map_inv, i.push_ad k τ hτ, i.outer_opposite]

/-- Restrict the ambient adjoint action to the inversion spaces. -/
def outerLinear : w.reverseSpace ≃L[ℝ] (i.outerLift k τ hτ w).reverseSpace :=
  ((ambientAdjoint R k).ofSubmodules _ _ (by
    ext Y
    obtain ⟨X,rfl⟩ := (ambientAdjoint R k).surjective Y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (i.outer_reverse k τ hτ w X).symm)).toContinuousLinearEquiv

theorem coe_outerLinear (X : w.reverseSpace) :
    (i.outerLinear k τ hτ w X : A) = R.ad k X := rfl

include hτ in
theorem push_radical (n : radical Q) : τ.symm (n : H) ∈ radical (i.outer Q k) := by
  apply (i.outer_coverN Q k τ hτ _).mpr
  rw [MulEquiv.apply_symm_apply]
  exact n.property

def outerRadical (n : radical Q) : radical (i.outer Q k) := ⟨_, i.push_radical k τ hτ n⟩

theorem outer_class {m n : radical Q} (he : (Quotient.mk _ m : w.domain) = Quotient.mk _ n) :
    (Quotient.mk _ (i.outerRadical k τ hτ m) : (i.outerLift k τ hτ w).domain) =
      Quotient.mk _ (i.outerRadical k τ hτ n) := by
  apply ((i.outerLift k τ hτ w).class_eq_iff _ _).mpr
  change (τ.symm w.rep)⁻¹ * (τ.symm (n : H) * (τ.symm (m : H))⁻¹) * τ.symm w.rep ∈ _
  simp only [← map_inv, ← map_mul]
  exact i.push_radical k τ hτ ⟨_, (w.class_eq_iff _ _).mp he⟩

/-- Component action on the quotient in exponential coordinates. -/
def outerDomain : w.domain ≃ₜ (i.outerLift k τ hτ w).domain :=
  w.expDomain.symm.trans ((i.outerLinear k τ hτ w).toHomeomorph.trans
    (i.outerLift k τ hτ w).expDomain)

theorem outerDomain_exp (X : w.reverseSpace) : i.outerDomain k τ hτ w (w.expDomain X) =
    (i.outerLift k τ hτ w).expDomain (i.outerLinear k τ hτ w X) := by
  simp only [outerDomain, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

theorem outerDomain_mk (n : radical Q) : i.outerDomain k τ hτ w (Quotient.mk _ n) =
    Quotient.mk _ (i.outerRadical k τ hτ n) := by
  obtain ⟨X,hx⟩ := w.expDomain.surjective (Quotient.mk _ n)
  refine (congrArg (i.outerDomain k τ hτ w) hx.symm).trans ((i.outerDomain_exp k τ hτ w X).trans ?_)
  refine Eq.trans ?_ (i.outer_class k τ hτ w (m := (w.reverseExpHomeomorph X).val) hx)
  apply congrArg (Quotient.mk _ : radical (i.outer Q k) → (i.outerLift k τ hτ w).domain)
  apply Subtype.ext
  apply S.toUnits_injective
  change S.toUnits (((i.outerLift k τ hτ w).reverseExpHomeomorph
    (i.outerLinear k τ hτ w X)).val : H) = S.toUnits (τ.symm ((w.reverseExpHomeomorph X).val : H))
  rw [WeylLift.toUnits_reverseExpHomeomorph, i.coe_outerLinear, R.ad_apply, expUnit_conj,
    ← i.units, i.inc_push k τ hτ, map_mul, map_mul, map_inv, i.units, w.toUnits_reverseExpHomeomorph]

theorem outer_root (D : ParabolicPair S) (α : Dual ℝ D.splitPart) :
    (D.rootSpace α).map (R.ad k) = (i.outer D k).rootSpace ((i.outerSplit D k).dualMap α) := by
  rw [← i.rootSpace_eq D, ← i.rootSpace_eq (i.outer D k)]
  exact WeylLift.rootSpace_map (P := i.ambient D) (Q := (i.ambient D).compactConjugate k) k rfl α

def outerRootEquiv (D : ParabolicPair S) (β : Dual ℝ (i.outer D k).splitPart) :
    D.rootSpace ((i.outerSplit D k).dualMap.symm β) ≃ₗ[ℝ] (i.outer D k).rootSpace β :=
  (ambientAdjoint R k).ofSubmodules _ _ (by
    change (D.rootSpace _).map (R.ad k) = _
    rw [i.outer_root, LinearEquiv.apply_symm_apply])

/-- Transport all root frames, allowing the split part to change. -/
def outerFrame (B : RootBases T) : RootBases (i.outer T k) where
  basis β :=
    let C := (B.basis _).map (i.outerRootEquiv k T β)
    C.reindex (C.indexEquiv (Module.finBasis ℝ _))

theorem vector_outerFrame (B : RootBases T) (j : RootBases.Index T) :
    ∃ l, (i.outerFrame k B).vector l = R.ad k (B.vector j) := by
  obtain ⟨α,j⟩ := j
  obtain ⟨β,rfl⟩ := (i.outerSplit T k).dualMap.symm.surjective α
  have h : i.outerRootEquiv k T β (B.basis _ j) ∈ Set.range ((i.outerFrame k B).basis β) := by
    simp only [outerFrame, Basis.range_reindex]
    exact ⟨j,rfl⟩
  obtain ⟨l,hl⟩ := h
  exact ⟨⟨β,l⟩, congrArg Subtype.val hl⟩

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [ms : MeasurableSpace (i.outerLift k τ hτ w).domain] [hs : BorelSpace (i.outerLift k τ hτ w).domain]

/-- With all labels pushed forward, there is no component factor. -/
theorem measurePreserving_outerDomain (B : RootBases T) (r : ℝ≥0) (b : WeylLift T Q) :
    MeasurePreserving (i.outerDomain k τ hτ w) (B.rootVolume r b w)
      ((i.outerFrame k B).rootVolume r (i.outerLift k τ hτ b) (i.outerLift k τ hτ w)) := by
  let w' := i.outerLift k τ hτ w
  let L := i.outerLinear k τ hτ w
  let : MeasurableSpace w.reverseSpace := borel _
  let : BorelSpace w.reverseSpace := ⟨rfl⟩
  let : MeasurableSpace w'.reverseSpace := borel _
  let : BorelSpace w'.reverseSpace := ⟨rfl⟩
  have hm := (i.outerDomain k τ hτ w).measurable
  have hl := L.continuous.measurable
  have he : i.outerDomain k τ hτ w ∘ w.expDomain = w'.expDomain ∘ L :=
    funext (i.outerDomain_exp k τ hτ w)
  have hv : ((B.inversionBasis b w).map L.toLinearEquiv).addHaar =
      ((i.outerFrame k B).inversionBasis (i.outerLift k τ hτ b) w').addHaar := by
    apply RootBases.addHaar_eq_of_subset
    intro a
    obtain ⟨j,hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self a)
    obtain ⟨l,hl⟩ := i.vector_outerFrame k B j
    rw [Basis.map_apply, RootBases.mem_inversionBasis]
    refine ⟨l, ?_⟩
    rw [hl]
    change S.ad (τ.symm b.rep) (R.ad k (B.vector j)) = _
    rw [i.push_ad k τ hτ, hj]
    rfl
  refine ⟨hm, ?_⟩
  rw [RootBases.rootVolume, RootBases.rootVolume, Measure.map_map hm w.expDomain.measurable,
    he, ← Measure.map_map w'.expDomain.measurable hl, Measure.map_smul _ hl.aemeasurable,
    Basis.map_addHaar, hv, L.toLinearEquiv.finrank_eq]

end SmoothModel.OpenRealization

namespace ClassicalForm
open Langlands.Shimura SmoothModel
open scoped _root_.Matrix

variable (m : ℕ) (split : Bool) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  {P Q T : ParabolicPair (specialGroup _ (evenModel m split K hp) rfl)}

local notation "ιₑ" => evenInclusion m split K hp
local notation "kₑ" => compactEpsilon m split K hp
local notation "τₑ" => epsilonTwist m split K
local notation "hₑ" => epsilon_pullback m split K hp

/-- The determinant-minus-one component acts on special orthogonal lifts. -/
abbrev epsilonLift (w : WeylLift P Q) : WeylLift (epsilonPair m split K hp P) (epsilonPair m split K hp Q) :=
  (ιₑ).outerLift kₑ τₑ hₑ w

theorem epsilonLift_rep (w : WeylLift P Q) : (epsilonLift m split K hp w).rep = τₑ w.rep := rfl

def epsilonDomain (w : WeylLift P Q) : w.domain ≃ₜ (epsilonLift m split K hp w).domain :=
  (ιₑ).outerDomain kₑ τₑ hₑ w

theorem epsilonDomain_mk (w : WeylLift P Q) (n : radical Q) :
    epsilonDomain m split K hp w (Quotient.mk _ n) =
      Quotient.mk _ (⟨τₑ (n : evenSO m split K), (ιₑ).push_radical kₑ τₑ hₑ n⟩ :
        radical (epsilonPair m split K hp Q)) :=
  (ιₑ).outerDomain_mk kₑ τₑ hₑ w n

theorem measurePreserving_epsilonDomain (w : WeylLift P Q)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [ms : MeasurableSpace (epsilonLift m split K hp w).domain]
    [hs : BorelSpace (epsilonLift m split K hp w).domain]
    (B : RootBases T) (r : ℝ≥0) (b : WeylLift T Q) :
    MeasurePreserving (epsilonDomain m split K hp w) (B.rootVolume r b w)
      (((ιₑ).outerFrame kₑ B).rootVolume r (epsilonLift m split K hp b) (epsilonLift m split K hp w)) :=
  (ιₑ).measurePreserving_outerDomain kₑ τₑ hₑ w (ms := ms) (hs := hs) B r b

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
