import Langlands.Geometry.Perverse.ProjectiveCoordinates
import WeilConjectures.AlgebraicGeometry.GenericFiber.ProjectiveCoordinate

/-! # Compactifying a coordinate projection and bounding the exceptional fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

open AffineSpace in
private lemma coordinateChart (S : Scheme.{u}) (N : Type u) (r : N) :
    ∃ j : 𝔸(N; S) ⟶ ℙ(N; 𝔸(PUnit; S)), IsOpenImmersion j ∧
      j ≫ ℙ(N; 𝔸(PUnit; S)) ↘ 𝔸(PUnit; S) = reindex (fun _ : PUnit ↦ r) S := by
  classical
  let L := 𝔸(PUnit.{u+1}; S)
  let M := {i : N // i ≠ r}
  let X := 𝔸(M; L)
  let p : X ⟶ L := X ↘ L
  let t : 𝔸(N; S) ⟶ L := reindex (fun _ : PUnit ↦ r) S
  let f := homOfVector t (fun i : M ↦ coord S i.val)
  let v : N → Γ(X, ⊤) := fun i ↦ if hi : i = r then p.appTop (coord S PUnit.unit)
    else coord L (⟨i, hi⟩ : M)
  let g := homOfVector (p ≫ L ↘ S) v
  have fp : f ≫ p = t := homOfVector_over _ _
  have hr : v r = p.appTop (coord S PUnit.unit) := by simp [v]
  have hi (i : M) : v i.val = coord L i := by simp [v, i.property]
  have gf : g ≫ t = p := by
    apply AffineSpace.hom_ext
    · simp [t, g]
    · intro i
      cases i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
        homOfVector_appTop_coord, hr]
  have : IsIso f := by
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, homOfVector_over, ← Category.assoc, fp,
          reindex_over, Category.id_comp]
      · intro i
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord]
        by_cases hi : i = r
        · subst i
          rw [hr, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, fp,
            reindex_appTop_coord]
          rfl
        · rw [show v i = coord L (⟨i, hi⟩ : M) by simp [v, hi], homOfVector_appTop_coord]
          rfl
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, homOfVector_over, gf, Category.id_comp]
      · intro i
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
          homOfVector_appTop_coord, hi]
        rfl
  refine ⟨f ≫ (ProjectiveSpace.standardOpenIso N L r).inv ≫
    (ProjectiveSpace.standardOpen N L r).ι, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, ProjectiveSpace.standardOpenIso_inv_ι_over]
  exact homOfVector_over _ _

/-- Coordinate avoidance reduces to the affine finiteness theorem on each chart. -/
theorem projectiveCoordinates : ProjectiveCoordinatesStatement.{u} := by
  intro S _ N _
  refine ⟨coordinateChart S N, ?_⟩
  intro E hE
  let A := E ∩ (ℙ(N; S) ↘ S) ⁻¹' {genericPoint S}
  let U := ProjectiveSpace.standardOpen N S
  have hf (i : N) : (A ∩ (U i : Set ℙ(N; S))).Finite := by
    choose V hV havoid using hE i
    let e := ProjectiveSpace.standardOpenIso N S i
    let j := e.inv ≫ (U i).ι
    refine ((finite_setOf_over_genericPoint V hV).image j).subset ?_
    rintro y ⟨⟨hyE, hyS⟩, hyU⟩
    let z : (U i).toScheme := ⟨y, hyU⟩
    have he : j (e.hom z) = y := by
      rw [← Scheme.Hom.comp_apply, show e.hom ≫ j = (U i).ι by simp [j]]
      rfl
    refine ⟨e.hom z, ⟨?_, fun r ↦ havoid r _ (he.symm ▸ hyE)⟩, he⟩
    rw [← ProjectiveSpace.standardOpenIso_inv_ι_over N S i, ← Category.assoc,
      Scheme.Hom.comp_apply]
    change (ℙ(N; S) ↘ S) (j (e.hom z)) = _
    rw [he]
    exact hyS
  refine (Set.finite_iUnion hf).subset ?_
  intro x hx
  have hu : x ∈ ⨆ i, U i := by rw [ProjectiveSpace.iSup_standardOpen]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hu
  exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩

end Langlands.Geometry.Perverse
