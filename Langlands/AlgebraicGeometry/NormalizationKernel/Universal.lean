import Langlands.AlgebraicGeometry.NormalizationKernel.AffineTests
import Langlands.AlgebraicGeometry.NormalizationKernel.Families

/-! # Constructing the universal framed line from a comparison on affine tests -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationKernel
open NormalizationUnits Picard

variable {B Y Z : Scheme.{u}} (y : Y ⟶ B) (ξ : Z ⟶ Y) (G : CommGroupScheme B)

abbrev Family (T : Over B) := RigidifiedLineBundle (normalizationBaseChange y ξ T.hom)

/-- A natural classification on affine tests, given as a relation to avoid choosing
representatives functorially. -/
structure AffineComparison where
  inj : ∀ (T : Over B) W, Function.Injective ((normalizationBaseChange y ξ T.hom).app W)
  relates : ∀ (T : Over B) [IsAffine T.left], (T ⟶ G.X) → Family y ξ T → Prop
  total : ∀ (T : Over B) [IsAffine T.left] (L : Family y ξ T), ∃ f, relates T f L
  onto : ∀ (T : Over B) [IsAffine T.left] (f : T ⟶ G.X), ∃ L, relates T f L
  exact : ∀ (T : Over B) [IsAffine T.left] {f g : T ⟶ G.X} {L M : Family y ξ T},
    relates T f L → relates T g M → (f = g ↔ Nonempty (L ≅ M))
  natural : ∀ (T P : Over B) [IsAffine T.left] [IsAffine P.left] (p : T ⟶ P)
    {f : P ⟶ G.X} {L : Family y ξ P}, relates P f L → relates T (p ≫ f) (value y ξ L p)
  mul : ∀ (T : Over B) [IsAffine T.left] {f g : T ⟶ G.X} {L M : Family y ξ T},
    relates T f L → relates T g M → relates T (f * g) (tensor L M)

namespace AffineComparison
variable {y ξ G} (C : AffineComparison y ξ G)

/-- Send a framed line on an affine test to its unique parameter. -/
def point (T : Over B) [IsAffine T.left] (L : Family y ξ T) := (C.total T L).choose

lemma point_spec (T : Over B) [IsAffine T.left] (L : Family y ξ T) :
    C.relates T (C.point T L) L := (C.total T L).choose_spec

lemma natural_point (T : Over B) (L : Family y ξ T) (U V : Over B)
    [IsAffine U.left] [IsAffine V.left] (p : U ⟶ V) (q : V ⟶ T) :
    C.point U (value y ξ L (p ≫ q)) = p ≫ C.point V (value y ξ L q) :=
  (C.exact U (C.point_spec U _) (C.natural U V p (C.point_spec V _))).mpr
    ⟨(value_comp y ξ L p q).symm⟩

variable [IsAffine G.X.left] {N : Family y ξ G.X}

lemma eval (hn : C.relates G.X (𝟙 _) N) (T : Over B) [IsAffine T.left] (f : T ⟶ G.X) :
    C.relates T f (value y ξ N f) := by
  simpa only [Category.comp_id] using C.natural T G.X f hn

lemma classify (hn : C.relates G.X (𝟙 _) N) (T : Over B) (L : Family y ξ T) :
    ∃! f : T ⟶ G.X, Nonempty (value y ξ N f ≅ L) := by
  obtain ⟨f, hf, huniq⟩ := extend_tests T G.X
    (fun U _ p => C.point U (value y ξ L p)) (C.natural_point T L)
  refine ⟨f, iso_of_tests y ξ C.inj ?_, ?_⟩
  · intro U _ p
    obtain ⟨e⟩ := (C.exact U (C.eval hn U (p ≫ f)) (C.point_spec U _)).mp (hf U p)
    exact ⟨value_comp y ξ N p f ≪≫ e⟩
  · rintro g ⟨e⟩
    refine huniq g ?_
    intro U _ p
    exact (C.exact U (C.eval hn U (p ≫ g)) (C.point_spec U _)).mpr
      ⟨(value_comp y ξ N p g).symm ≪≫ value_iso y ξ e p⟩

lemma product (hn : C.relates G.X (𝟙 _) N) (T : Over B) (f g : T ⟶ G.X) :
    Nonempty (value y ξ N (f * g) ≅ tensor (value y ξ N f) (value y ξ N g)) := by
  apply iso_of_tests y ξ C.inj
  intro U _ p
  have aux (u : T ⟶ G.X) : C.relates U (p ≫ u) (value y ξ (value y ξ N u) p) := by
    have eq := (C.exact U (C.eval hn U (p ≫ u))
      (C.point_spec U (value y ξ (value y ξ N u) p))).mpr ⟨(value_comp y ξ N p u).symm⟩
    rw [eq]
    exact C.point_spec U _
  obtain ⟨e₂⟩ := pull_tensor (value_square y ξ p) (C.inj U) (value y ξ N f) (value y ξ N g)
  obtain ⟨e₀⟩ := (C.exact U (C.eval hn U (p ≫ (f * g)))
    (C.mul U (aux f) (aux g))).mp (MonObj.comp_mul p f g)
  exact ⟨value_comp y ξ N p (f * g) ≪≫ e₀ ≪≫ e₂.symm⟩

include C in
theorem represents (ha : IsAffineHom G.X.hom) (ht : LocallyOfFiniteType G.X.hom) :
    ∃ E : Representation y ξ, E.group = G := by
  obtain ⟨N, hn⟩ := C.onto G.X (𝟙 _)
  exact ⟨⟨G, ha, ht, N, fun T => thin _ (C.inj T), C.classify hn, C.product hn⟩, rfl⟩

end AffineComparison
end Langlands.AlgebraicGeometry.NormalizationKernel
