import Langlands.Geometry.Perverse.GeometricSplitting
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof
import Langlands.Geometry.Perverse.ArithmeticVanishingProof
import Langlands.Geometry.Perverse.ArithmeticWeightsProof
import Langlands.Geometry.Perverse.GeometricTruncationProof
import Langlands.Geometry.Perverse.PerverseExtensionsProof
import Langlands.Geometry.Perverse.PerverseSplittingProof

/-! # The geometric connecting maps for complexes with pure graded factors -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (t : TStructure C) (s : TStructure D)

private def previousStepIso (K : C) (i : ℤ) :
    (shiftFunctor C i).obj ((t.truncLE (i - 1)).obj K) ≅
      (t.truncLE (-1)).obj ((t.truncLE 0).obj (K⟦i⟧)) := by
  have := t.isIso_truncLE_map_truncLEι_app (-1) 0 (by decide) (K⟦i⟧)
  let e := asIso ((t.truncLE (-1)).map ((t.truncLEι 0).app (K⟦i⟧)))
  exact shiftTruncLEIso t K (i - 1) i (-1) (by omega) ≪≫ e.symm

omit [IsTriangulated C] in
/-- Transfer vanishing through the comparison of the projections to lower truncation. -/
private lemma transferStep (P : C ⥤ D) [P.CommShift ℤ] [P.IsTriangulated]
    (e : t.truncGE 0 ⋙ P ≅ P ⋙ s.truncGE 0)
    (he : ∀ K, P.map ((t.truncGEπ 0).app K) ≫ e.hom.app K = (s.truncGEπ 0).app (P.obj K))
    (A : C) (B : D) (u : P.obj A ≅ B)
    (hz : P.map ((t.truncGEδLE (-1) 0 (by decide)).app A) = 0) :
    (s.truncGEδLE (-1) 0 (by decide)).app B = 0 := by
  have hπ : Epi (P.map ((t.truncGEπ 0).app A)) := by
    apply Triangle.epi₂ _ (P.map_distinguished _ (t.triangleLEGE_distinguished (-1) 0
      (by decide) A))
    change P.map ((t.truncGEδLE (-1) 0 (by decide)).app A) ≫
      (P.commShiftIso (1 : ℤ)).hom.app ((t.truncLE (-1)).obj A) = 0
    rw [hz, zero_comp]
  have hπ' : Epi ((s.truncGEπ 0).app (P.obj A)) := by
    rw [← he]
    infer_instance
  have hδ : (s.truncGEδLE (-1) 0 (by decide)).app (P.obj A) = 0 :=
    Triangle.mor₃_eq_zero_of_epi₂ _ (s.triangleLEGE_distinguished (-1) 0
      (by decide) (P.obj A)) hπ'
  rw [← cancel_epi ((s.truncGE 0).map u.hom), NatTrans.naturality, hδ, zero_comp, comp_zero]

end

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} {K : Db ℓ X.left}

lemma GradedPure.truncations (hg : GradedPure ι w X K) :
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    ArithmeticPure ι w X K ∧ ∀ n : ℤ, ArithmeticPure ι w X ((t.truncLE n).obj K) ∧
      ArithmeticPure ι w X ((t.truncGE n).obj K) := by
  have hp := ((arithmeticExtensions k ℓ X).2 ι w).2.2
  apply (perverseExtensions k (.inl inferInstance) ℓ Fact.out X.left X.hom K).2 _ hp
  intro i
  have hi := ((arithmeticWeights k ℓ X).1 ι (w + i) _ (-i)).mpr (hg i)
  rw [Int.cast_neg, add_neg_cancel_right] at hi
  exact hi

private lemma step_zero (hg : GradedPure ι w X K) (i : ℤ) :
    let h := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
    let t := middleTStructure ℓ X.left h
    let A := (t.truncLE 0).obj (K⟦i⟧)
    (pull ℓ X.hom.geometricFiberProj).map ((t.truncGEδLE (-1) 0 (by decide)).app A) = 0 := by
  intro h t A
  have hp := ((arithmeticExtensions k ℓ X).2 ι (w + i)).2.2
  have hm := ((arithmeticWeights k ℓ X).1 ι w _ i).mpr ((hg.truncations.2 (i - 1)).1)
  have : (ObjectProperty.IsClosedUnderIsomorphisms (ArithmeticPure ι (w + i) X)) := hp.2.1
  have hprev := ObjectProperty.prop_of_iso (ArithmeticPure ι (w + i) X)
    (previousStepIso t K i) hm
  exact (arithmeticVanishing k ℓ X).2.2 ι (w + i) (w + i) ((t.truncGE 0).obj A)
    ((t.truncLE (-1)).obj A) 1 (hg i).1 hprev.2 (by simp) _

theorem geometricSplitting : GeometricSplittingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ Y h h' t ι w K hg L
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : TopologicalSpace.NoetherianSpace X.hom.geometricFiber :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace Y.left)
  let s := middleTStructure ℓ Y.left h'
  let P := pull ℓ X.hom.geometricFiberProj
  obtain ⟨⟨eL, _⟩, ⟨eG, heG⟩, _⟩ := geometricTruncation k ℓ X 0
  have hv : VanishingSteps ℓ Y.left h' L := by
    intro i
    let u := eL.app (K⟦i⟧) ≪≫ (s.truncLE 0).mapIso ((P.commShiftIso i).app K)
    exact transferStep t s P eG heG _ _ u (step_zero hg i)
  refine ⟨hg.truncations.1, hg.truncations.2, hv, fun a b ha hb ↦ ?_⟩
  obtain ⟨_, hs⟩ := perverseSplitting (AlgebraicClosure k)
    (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out Y.left Y.hom
  exact hs L hv a b ((((geometricBounds k ℓ X).2 K).2 a).2.mp ha)
    ((((geometricBounds k ℓ X).2 K).2 b).1.mp hb)

end Langlands.Geometry.Perverse
