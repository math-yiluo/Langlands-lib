import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroDegreeTwo
import Langlands.AlgebraicGeometry.AffineCechDeRhamSchemePullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamCupH2
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementPullback

/-! # Degree-two pullback of an actual morphism as a local pullback system -/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

namespace RelativeForms

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal R} (f : A →ₐ[R] B) (hI : I * I = ⊥)
  (hff : ∀ a, f a - f a ∈ I.map (algebraMap R B))

/-- The degree-two contraction of the difference of a map with itself vanishes. -/
lemma contractDifferenceTwo_self (ω : Two R A) : contractDifferenceTwo f f hI hff ω = 0 := by
  have hω : ω ∈ (⊤ : Submodule A (Two R A)) := Submodule.mem_top
  rw [← exteriorPower.ιMulti_span] at hω
  induction hω using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    change contractDifferenceTwo f f hI hff (wedge (v 0) (v 1)) = 0
    rw [contractDifferenceTwo_wedge, contractDifferenceOne_self, contractDifferenceOne_self,
      zero_smul, zero_smul, sub_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [(contractDifferenceTwo f f hI hff).map_smulₛₗ, hx, smul_zero]

end RelativeForms

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (I : Ideal R) (hI : I * I = ⊥)
  (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
  (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

/-- For the local pullback system of an actual morphism the degree-two
corrections vanish and the corrected pullback is the ordinary one. -/
lemma ofMorphism_cochainTwo (z : C2 g V) :
    (LocalPullbacks.ofMorphism I a ha α hα).cochainTwo hI z = pullTwoCochain a ha α hα z := by
  let L := LocalPullbacks.ofMorphism I a ha α hα
  refine Prod.ext (funext fun τ => ?_) (Prod.ext (funext fun τ => ?_) (funext fun τ => ?_))
  · rw [LocalPullbacks.cochainTwo_fst]
    let r := L.sections τ 0
    change r (z.1 (α ∘ τ)) - RelativeForms.contractDifferenceOne r r hI (L.congruent τ 1 0) _ =
      r (z.1 (α ∘ τ))
    rw [RelativeForms.contractDifferenceOne_self, sub_zero]
  · rw [LocalPullbacks.cochainTwo_snd_fst]
    let r := L.sections τ 0
    change RelativeForms.mapOne r (z.2.1 (α ∘ τ)) +
      RelativeForms.contractDifferenceTwo r r hI (L.congruent τ 1 0) _ =
        RelativeForms.mapOne r (z.2.1 (α ∘ τ))
    rw [RelativeForms.contractDifferenceTwo_self, add_zero]
  · rfl

variable [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]

/-- The ordinary degree-two pullback, read in the degree-two total cochain
quotient, is the corrected pullback of the system of the morphism. -/
theorem h2ToDegreeTwoQuotient_exteriorCechH2Pullback (x : H2 g V) :
    h2ToDegreeTwoQuotient f U (exteriorCechH2Pullback a ha α hα x) =
      (LocalPullbacks.ofMorphism I a ha α hα).degreeTwoQuotientPullback hI
        (h2ToDegreeTwoQuotient g V x) := by
  obtain ⟨z, rfl⟩ := (boundariesTwo g V).mkQ_surjective x
  rw [exteriorCechH2Pullback_mkQ_eq, h2ToDegreeTwoQuotient_class, h2ToDegreeTwoQuotient_class,
    LocalPullbacks.degreeTwoQuotientPullback_class, ofMorphism_cochainTwo]

omit [Smooth g] [IsSeparated g] [Finite V.I₀] in
/-- Refinement of degree-two classes, read in the degree-two total cochain
quotient, is the corrected pullback of the identity with the refinement
chart assignment. -/
theorem h2ToDegreeTwoQuotient_refinementH2 {W : Scheme.AffineOpenCover.{u} X} [Finite W.I₀]
    (β : W.I₀ → U.I₀) (hβ : ∀ i, coverOpens W i ≤ coverOpens U (β i)) (x : H2 f U) :
    h2ToDegreeTwoQuotient f W (refinementH2 f U W β hβ x) =
      (LocalPullbacks.ofMorphism I (𝟙 X) (Category.id_comp f) β hβ).degreeTwoQuotientPullback hI
        (h2ToDegreeTwoQuotient f U x) := by
  rw [refinementH2_eq_pullback]
  exact h2ToDegreeTwoQuotient_exteriorCechH2Pullback I hI (𝟙 X) (Category.id_comp f) β hβ x

end Langlands.AlgebraicGeometry.AffineCechDeRham
