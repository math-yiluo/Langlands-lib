import Langlands.Representation.Aubert.General.Naturality
import Langlands.Representation.Aubert.General.InductionColimits
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Linearity of the normalized Aubert complex and its terminal functors -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

section
variable {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hMU : M ≤ Subgroup.normalizer (U : Set G))

instance normalizedInductionFunctor_linear :
    (normalizedInductionFunctor.{uG, uV} h hU).Linear ℂ where
  map_smul f c := by
    apply ObjectProperty.hom_ext
    ext x
    rfl

instance normalizedJacquetFunctor_additive :
    (normalizedJacquetFunctor.{uG, uV} U M hU hMU).Additive where
  map_add {A B} f g := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation U 1 x
    exact map_add (Jacquet.Localization.mk B.representation U 1)
      (SmoothRep.hom f v) (SmoothRep.hom g v)

instance normalizedJacquetFunctor_linear :
    (normalizedJacquetFunctor.{uG, uV} U M hU hMU).Linear ℂ where
  map_smul {A B} f c := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation U 1 x
    exact map_smul (Jacquet.Localization.mk B.representation U 1)
      c (SmoothRep.hom f v)

instance inductionJacquetFunctor_additive :
    (inductionJacquetFunctor.{uG, uV} h hU).Additive := by
  unfold inductionJacquetFunctor
  infer_instance

instance inductionJacquetFunctor_linear :
    (inductionJacquetFunctor.{uG, uV} h hU).Linear ℂ := by
  unfold inductionJacquetFunctor
  infer_instance

end

namespace Complex
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)

instance degreeFunctor_additive (k : ℕ) :
    (degreeFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).Additive where
  map_add {A B} f g := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext s
    exact congrArg (fun φ => SmoothRep.hom φ (x s))
      ((inductionJacquetFunctor.{uG, uV} (h s.1) (hclosed s.1)).map_add (f := f) (g := g))

instance degreeFunctor_linear (k : ℕ) :
    (degreeFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).Linear ℂ where
  map_smul {A B} f c := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext s
    exact congrArg (fun φ => SmoothRep.hom φ (x s))
      ((inductionJacquetFunctor.{uG, uV} (h s.1) (hclosed s.1)).map_smul c f)

instance terminalFunctor_additive (k : ℕ) :
    (terminalFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).Additive where
  map_add {A B} f g := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := terminalProjection_surjective P M U h hclosed hδ hP hU A k x
    let F := degreeFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k
    let q := terminalProjection P M U h hclosed hδ hP hU B k
    change q (SmoothRep.hom (F.map (f + g)) v) =
      q (SmoothRep.hom (F.map f) v) + q (SmoothRep.hom (F.map g) v)
    rw [F.map_add]
    exact map_add q _ _

instance terminalFunctor_linear (k : ℕ) :
    (terminalFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).Linear ℂ where
  map_smul {A B} f c := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := terminalProjection_surjective P M U h hclosed hδ hP hU A k x
    let F := degreeFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k
    let q := terminalProjection P M U h hclosed hδ hP hU B k
    change q (SmoothRep.hom (F.map (c • f)) v) = c • q (SmoothRep.hom (F.map f) v)
    rw [F.map_smul]
    exact map_smul q c _

/-- The action on intertwining operators between two smooth representations,
transported to given models of their terminal cokernels. -/
def terminalTransport (k : ℕ) {A B : SmoothRep.{0, uG, max uG uV} ℂ G}
    {X Y : SmoothRep.{0, uG, max uI uG uV} ℂ G}
    (a : (terminalFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).obj A ≅ X)
    (b : (terminalFunctor.{uI, uG, uV} P M U h hclosed hδ hP hU k).obj B ≅ Y) :
    (A ⟶ B) →ₗ[ℂ] (X ⟶ Y) where
  toFun f := a.inv ≫ (terminalFunctor P M U h hclosed hδ hP hU k).map f ≫ b.hom
  map_add' f g := by rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]; rfl

end Complex
end Langlands.Aubert.General
