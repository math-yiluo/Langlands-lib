import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotient
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree

/-! # The finite free analytic quotient on zero-dimensional projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

local notation "P₀" => complexProjectiveSpace 0 complexBasePoint

set_option backward.isDefEq.respectTransparency false in
private theorem exists_epi_free_of_subsingleton {X : TopCat.{0}} [Subsingleton X] [Nonempty X]
    {R : X.Sheaf RingCat.{0}} (F : SheafOfModules.{0} R) (hF : F.IsFiniteType) :
    ∃ (r : ℕ) (p : SheafOfModules.free (Fin r) ⟶ F), Epi p := by
  let x : X := Classical.arbitrary X
  let : F.IsFiniteType := hF
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  have hc := (Opens.coversTop_iff X σ.X).mp σ.coversTop
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ i, σ.X i from hc.symm ▸ Set.mem_univ x)
  have ht : σ.X i = ⊤ := by
    apply top_unique
    intro y _
    rwa [Subsingleton.elim y x]
  obtain ⟨g, hg⟩ : ∃ (g : (F.over (⊤ : Opens X)).GeneratingSections), g.IsFiniteType := by
    rw [← ht]
    exact ⟨σ.generators i, hσ.isFiniteType i⟩
  let J := Opens.grothendieckTopology X
  let U : Opens X := ⊤
  let e := Over.equivalenceOfIsTerminal (isTerminalTop (α := Opens X))
  let : e.functor.IsContinuous (J.over U) J :=
    inferInstanceAs ((Over.forget U).IsContinuous (J.over U) J)
  let : e.functor.IsCocontinuous (J.over U) J :=
    inferInstanceAs ((Over.forget U).IsCocontinuous (J.over U) J)
  let : e.inverse.IsContinuous J (J.over U) :=
    e.toAdjunction.isContinuous_of_isCocontinuous _ _
  let G := SheafOfModules.overFunctor R U
  have : G.IsEquivalence :=
    SheafOfModules.isEquivalence_pushforward_of_isIso e (𝟙 (R.over U))
  let : g.IsFiniteType := hg
  let r := Nat.card g.I
  let b := SheafOfModules.freeFunctor (R := R.over U)
  let q : G.obj (SheafOfModules.free (Fin r)) ⟶ G.obj F :=
    (SheafOfModules.overFunctorFreeIso R U (Fin r)).inv ≫
      (b.mapIso (Finite.equivFin g.I).symm.toIso).hom ≫ g.π
  let p := G.preimage q
  have hp : Epi (G.map p) := by
    rw [Functor.map_preimage]
    infer_instance
  exact ⟨r, p, G.epi_of_epi_map hp⟩

/-- Every finite-type holomorphic module on `ℙ⁰(ℂ)` is a quotient of the analytification
of a finite free algebraic module. -/
def ProjectiveSpaceAnalyticCoherentQuotientZeroStatement : Prop :=
  ∀ (F : SheafOfModules.{0} (complexHolomorphicRings P₀)), F.IsFiniteType →
    ∃ (r : ℕ) (p : (complexModuleAnalytification P₀).obj
        (SheafOfModules.free (Fin r)) ⟶ F), Epi p

set_option backward.isDefEq.respectTransparency false in
/-- The point case follows from finite type on the single nonempty open. -/
theorem projectiveSpaceAnalyticCoherentQuotientZero :
    ProjectiveSpaceAnalyticCoherentQuotientZeroStatement := by
  intro F hF
  let e : P₀ ≅ complexBasePoint :=
    Over.isoMk (asIso (projectiveSpaceOver 0 complexBasePoint.left ↘ complexBasePoint.left))
      (by simp [complexProjectiveSpace])
  let E : (complexPoints P₀ : Type) ≅ (complexPoints complexBasePoint : Type) :=
    (schemePointTopCatFunctor ℂ ℂ ⋙ forget TopCat).mapIso e
  let : Subsingleton (complexPoints P₀) :=
    ⟨fun x y ↦ E.toEquiv.injective (Subsingleton.elim _ _)⟩
  let : Nonempty (complexPoints P₀) :=
    ⟨E.toEquiv.symm (Classical.arbitrary (complexPoints complexBasePoint))⟩
  obtain ⟨r, p, hp⟩ := exists_epi_free_of_subsingleton F hF
  let : (Opens.map (complexPointToScheme P₀)).IsContinuous
      (Opens.grothendieckTopology (P₀).left.toTopCat)
      (Opens.grothendieckTopology (complexPoints P₀)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (complexPointToScheme P₀))
      (coverPreserving_opens_map (complexPointToScheme P₀))
  let b := SheafOfModules.pullbackObjFreeIso (F := Opens.map (complexPointToScheme P₀))
    (J := Opens.grothendieckTopology (P₀).left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints P₀))
    (complexAnalytificationRingMap P₀) (Fin r)
  exact ⟨r, b.hom ≫ p, inferInstance⟩

/-- The dimension-zero case of the coherent analytic quotient theorem. -/
theorem projectiveSpaceAnalyticCoherentQuotient_zero
    (F : SheafOfModules.{0} (complexHolomorphicRings P₀)) (hF : F.IsCoherent) :
    ∃ (E : (P₀).left.Modules) (p : (complexModuleAnalytification P₀).obj E ⟶ F),
      IsFiniteLocallyFreeModule E ∧ Epi p := by
  obtain ⟨r, p, hp⟩ := projectiveSpaceAnalyticCoherentQuotientZero F hF.isFiniteType
  let E := SheafOfModules.free (R := (P₀).left.ringCatSheaf) (Fin r)
  exact ⟨E, p, fun x ↦ ⟨⊤, trivial, r, ⟨SheafOfModules.overFunctorFreeIso _ _ _⟩⟩, hp⟩

end Langlands.Cohomology.ArtinComparison
