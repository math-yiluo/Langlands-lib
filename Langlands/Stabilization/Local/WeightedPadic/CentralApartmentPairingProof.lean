import Langlands.Stabilization.Local.WeightedPadic.CentralApartmentPairing
import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.LanglandsInvariantForm
import Langlands.Geometry.Building.CentralIsogenyTranslation

/-! # Evaluation on the split component and the relative Weyl sum -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace BruhatTits.Cartan

universe u

namespace CentralApartment

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem bijective (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    Function.Bijective ((restrictionEvaluation i).domRestrict (relativeCentralDirections i)) := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨hinj, hfin⟩ := GroupScheme.characterRestriction F G hG A a ha
  have he := restrictionEvaluation_bijective ha.1.1.1 a hinj
  obtain ⟨_, _, _, _, _, _, hc⟩ := relativeSplitCentralDirections F G hG T i hi
  obtain ⟨f, hf, _, _, hr, _⟩ := hc A a ha
  have hm (v : V A) : restrictionEvaluation i (cocharacterMapReal f v) =
      restrictionEvaluation a v := by
    apply AddMonoidHom.ext
    intro χ
    rw [restrictionEvaluation_apply, Geometry.Building.eval_cocharacterMapReal,
      restrictionEvaluation_apply, ← hf]
    rfl
  constructor
  · intro x y h
    have hx := (show x.val ∈ (cocharacterMapReal f).range from hr.symm.le x.property)
    have hy := (show y.val ∈ (cocharacterMapReal f).range from hr.symm.le y.property)
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    change restrictionEvaluation i x.val = restrictionEvaluation i y.val at h
    rw [← hv, ← hw, hm, hm] at h
    exact Subtype.ext (hv.symm.trans ((congrArg (cocharacterMapReal f) (he.1 h)).trans hw))
  · intro z
    obtain ⟨v, rfl⟩ := he.2 z
    exact ⟨⟨_, hr ▸ LinearMap.mem_range_self (cocharacterMapReal f) v⟩, hm v⟩

variable [Mono i.hom.hom.left]

omit [IsAffineHom G.X.hom] in
private theorem eval_action (w : relativeWeylGroup i) (x : V T) :
    restrictionEvaluation i (relativeWeylRealAction i w x) = restrictionEvaluation i x := by
  apply AddMonoidHom.ext
  intro χ
  have h := pair_relativeWeyl i w (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) x
  rw [relativeWeylFullRealAction_restrictionRange] at h
  rw [restrictionEvaluation_apply, restrictionEvaluation_apply, eval_eq_pair]
  exact h

private theorem central_of_fixed (D : RelativeRootReflectionData i) (x : V T)
    (hx : ∀ w, relativeWeylRealAction i w x = x) : x ∈ relativeCentralDirections i := by
  rw [mem_relativeCentralDirections]
  intro α hα
  let β : relativeRoots i := ⟨α, hα⟩
  have h := pair_relativeWeyl i (QuotientGroup.mk (D.representative β))
    ((1 : ℝ) ⊗ₜ[ℤ] β.val) x
  rw [D.real_reflection_self i, hx, map_neg, LinearMap.neg_apply] at h
  rw [eval_eq_pair]
  change pair T ((1 : ℝ) ⊗ₜ[ℤ] β.val) x = 0
  linarith

end CentralApartment

open CentralApartment

set_option maxHeartbeats 800000 in
/-- The relative Weyl sum has the same vanishing tests as the original vector
for rational characters and for inner products with central vectors. -/
theorem centralApartmentPairing : CentralApartmentPairingStatement.{u} := by
  intro F _ G _ T i hG hi
  let := hi.isSplitSubtorus.mono
  have hb := bijective hG hi
  refine ⟨hb, ?_⟩
  intro n e hw x
  obtain ⟨D, _⟩ := relativeRootReflectionExistence F G hG T i hi
  obtain ⟨_, _, _, _, _, hc, _⟩ := relativeSplitCentralDirections F G hG T i hi
  let := hG.finite_relativeWeylGroup i hi
  let := Fintype.ofFinite (relativeWeylGroup i)
  let s := ∑ w : relativeWeylGroup i, relativeWeylRealAction i w x
  have hs : s ∈ relativeCentralDirections i := by
    apply central_of_fixed D
    intro w
    dsimp only [s]
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft w) (fun z => relativeWeylRealAction i z x))
    apply Finset.sum_congr rfl
    intro z _
    change _ = relativeWeylRealAction i (w * z) x
    rw [map_mul, LinearEquiv.mul_apply]
  have hk : restrictionEvaluation i s = 0 ↔ restrictionEvaluation i x = 0 := by
    simp only [s, map_sum, eval_action, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero]
    simp [Fintype.card_ne_zero]
  have hp (y) (hy : y ∈ relativeCentralDirections i) : ⟪e y, e s⟫ = 0 ↔ ⟪e y, e x⟫ = 0 := by
    have hw' (w : relativeWeylGroup i) : ⟪e y, e (relativeWeylRealAction i w x)⟫ = ⟪e y, e x⟫ := by
      have hu : ⟪e (relativeWeylRealAction i w y), e (relativeWeylRealAction i w x)⟫ =
          ⟪e y, e x⟫ := Quotient.inductionOn w fun z => hw z y x
      rwa [hc w y hy] at hu
    simp only [s, map_sum, inner_sum, hw', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_ne_zero]
  rw [← hk]
  constructor
  · intro h y hy
    have hz : (⟨s, hs⟩ : relativeCentralDirections i) = 0 :=
      hb.1 (h.trans (map_zero ((restrictionEvaluation i).domRestrict (relativeCentralDirections i))).symm)
    have hs0 : s = 0 := congrArg Subtype.val hz
    exact (hp y hy).mp (by rw [hs0, map_zero, inner_zero_right])
  · intro h
    have hs0 : s = 0 := e.injective ((inner_self_eq_zero.mp ((hp s hs).mpr (h s hs))).trans
      (map_zero e).symm)
    rw [hs0, map_zero]

#check centralApartmentPairing

end Langlands.Stabilization.Local.WeightedPadic
