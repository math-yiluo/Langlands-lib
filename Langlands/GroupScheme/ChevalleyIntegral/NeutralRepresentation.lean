import Langlands.GroupScheme.ChevalleyIntegral.Existence

/-! # The neutral Chevalley model with its matrix representation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.ChevalleyIntegral

open SplitExistence SplitExistence.ChevalleyData

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} {b : P.Base} (D : ChevalleyData P b)
  (R : Type u) [CommRing R]

/-- A reductive matrix group over the base ring which realizes the given Chevalley
representation on every field fibre. The map into GL factors through an open
subgroup of an affine closed subgroup. -/
structure NeutralRepresentation where
  N : GroupScheme (Spec (CommRingCat.of R))
  red : IsReductive N
  i : N ⟶ D.GLR (CommRingCat.of R)
  factor : ∃ (T : GroupScheme (Spec (CommRingCat.of R))) (j : N ⟶ T)
      (l : T ⟶ D.GLR (CommRingCat.of R)),
      IsAffineHom T.X.hom ∧ IsOpenImmersion j.hom.hom.left ∧ IsClosedSubgroup l ∧ j ≫ l = i
  fieldIso : ∀ (k : Type u) [Field k] [Algebra R k] (H : D.ChevGroup k),
      H.H ≅ (baseChange (Spec.algebraMap R k)).obj N
  comp : ∀ (k : Type u) [Field k] [Algebra R k] (H : D.ChevGroup k),
      (fieldIso k H).hom ≫ (baseChange (Spec.algebraMap R k)).map i ≫
        (GeneralLinear.baseChangeIso (Fin D.n) (Spec.algebraMap R k)).hom = H.i

variable (K : Type u) [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] (C : D.ChevGroup K)
  [Fintype J] [DecidableEq J] [P.IsReduced] [Module.Finite ℤ X]

/-- The field Chevalley subgroup fills the neutral fibre and retains its inclusion in GL. -/
theorem exists_neutralFieldIso
    {N : GroupScheme (Spec (CommRingCat.of R))}
    {iN : N ⟶ (genericModel D R K C).group}
    (hi : IsRelativeIdentityComponent (genericModel D R K C).group iN)
    [GeometricallyConnected N.X.hom] [Smooth N.X.hom] [IsAffineHom N.X.hom]
    (k : Type u) [Field k] [Algebra R k] (H : D.ChevGroup k) :
    ∃ a : H.H ≅ (baseChange (Spec.algebraMap R k)).obj N,
      a.hom ≫ (baseChange (Spec.algebraMap R k)).map (iN ≫ modelInclusion D R K C) ≫
        (GeneralLinear.baseChangeIso (Fin D.n) (Spec.algebraMap R k)).hom = H.i := by
  let Nk := (baseChange (Spec.algebraMap R k)).obj N
  let j := (baseChange (Spec.algebraMap R k)).map iN
  have : Smooth H.H.X.hom := H.smooth
  have : IsAffineHom H.H.X.hom := H.affine
  have : ConnectedSpace H.H.X.left := H.connected
  have : GeometricallyConnected H.H.X.hom := H.H.geometricallyConnected_of_connected
  let ρ := CommRingCat.ofHom (algebraMap R k)
  let e := fieldEmbedding D R K C k ρ H
  obtain ⟨f, hfj⟩ := (hi.baseChange (Spec.algebraMap R k)).exists_hom_lift e
  have hclosed : IsClosedSubgroup f := by
    apply (hi.baseChange (Spec.algebraMap R k)).isClosedSubgroup_of_comp
    rw [hfj]
    exact fieldEmbedding_closed D R K C k ρ H
  let U := fullFieldCellOpen D R K C k ρ
  have hUne := fullFieldCellOpen_nonempty D R K C k ρ
  have hU := fullFieldCellOpen_subset D R K C k ρ H
  have hcomp : f.hom.hom.left ≫ j.hom.hom.left = e.hom.hom.left :=
    congrArg (fun a => a.hom.hom.left) hfj
  have hpoint (y : H.H.X.left) : j.hom.hom.left (f.hom.hom.left y) = e.hom.hom.left y :=
    congrArg (fun a => a y) hcomp
  let V : Set Nk.X.left := j.hom.hom.left ⁻¹' U.1
  have hVo : IsOpen V := U.isOpen.preimage j.hom.hom.left.continuous
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨y, hy⟩ := hU hx
    refine ⟨f.hom.hom.left y, ?_⟩
    change j.hom.hom.left (f.hom.hom.left y) ∈ U.1
    rw [hpoint, hy]
    exact hx
  have hj : IsOpenImmersion j.hom.hom.left :=
    (hi.baseChange (Spec.algebraMap R k)).isOpenImmersion
  let := hj
  have hVrange : V ⊆ Set.range f.hom.hom.left := by
    intro x hx
    obtain ⟨y, hy⟩ := hU hx
    refine ⟨y, j.hom.hom.left.isOpenEmbedding.injective ?_⟩
    exact (hpoint y).trans hy
  let : Smooth Nk.X.hom :=
    inferInstanceAs (Smooth (pullback.snd N.X.hom (Spec.algebraMap R k)))
  let : IsAffineHom Nk.X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd N.X.hom (Spec.algebraMap R k)))
  let : ConnectedSpace Nk.X.left :=
    connectedSpace_baseChange_of_geometricallyConnected N (Spec.algebraMap R k)
  let : GeometricallyIntegral Nk.X.hom :=
    smoothConnectedAffineGeometry.1 k Nk inferInstance inferInstance inferInstance
  let : IsIntegral Nk.X.left := GeometricallyIntegral.isIntegral_of_subsingleton Nk.X.hom
  have hf : IsClosedImmersion f.hom.hom.left := hclosed
  let := hf
  let : Surjective f.hom.hom.left := ⟨fun x =>
    (hVo.dense hVne).induction hVrange
      (IsClosedImmersion.isClosedEmbedding f.hom.hom.left).isClosed_range x⟩
  have : IsIso f.hom.hom.left := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso ((Over.forget _).map f.hom.hom) := ‹IsIso f.hom.hom.left›
  have : IsIso f.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((Mon.forget _).map f.hom) := ‹IsIso f.hom.hom›
  have : IsIso f.hom := isIso_of_reflects_iso _ (Mon.forget _)
  have : IsIso ((Grp.forget₂Mon _).map f) := ‹IsIso f.hom›
  have : IsIso f := isIso_of_reflects_iso f (Grp.forget₂Mon _)
  refine ⟨asIso f, ?_⟩
  rw [Functor.map_comp, Category.assoc, asIso_hom, ← Category.assoc, hfj]
  exact fieldEmbedding_comp D R K C k ρ H

include K in
/-- A single reductive realization with all field comparisons over a Dedekind domain. -/
theorem nonempty_neutralRepresentation : Nonempty (NeutralRepresentation D R) := by
  obtain ⟨C⟩ := D.nonempty_chevGroup K
  have : Smooth C.H.X.hom := C.smooth
  have : IsAffineHom C.H.X.hom := C.affine
  have : ConnectedSpace C.H.X.left := C.connected
  have : GeometricallyConnected C.H.X.hom := C.H.geometricallyConnected_of_connected
  have : GeometricallyIntegral C.H.X.hom :=
    smoothConnectedAffineGeometry.1 K C.H inferInstance inferInstance inferInstance
  have : IsIntegral C.H.X.left := GeometricallyIntegral.isIntegral_of_subsingleton C.H.X.hom
  obtain ⟨M, φ, hi, hsm, hgc⟩ := (genericModel D R K C).exists_dedekindNeutralModel
    (genericModel_isSmooth D R K C)
  have : Smooth M.group.X.hom := hsm
  have : IsAffineHom M.group.X.hom := M.affine
  choose a ha using exists_neutralFieldIso D R K C hi
  have hred : IsReductive M.group := by
    apply isReductive_of_fieldReductive M.group hsm M.affine
    intro k _ _
    obtain ⟨H⟩ := D.nonempty_chevGroup k
    exact IsConnectedReductive.of_iso (a k H).symm H.isConnectedReductive
  exact ⟨⟨M.group, hred, φ.hom ≫ modelInclusion D R K C,
    ⟨_, φ.hom, modelInclusion D R K C, (genericModel D R K C).affine,
      hi.isOpenImmersion, modelInclusion_closed D R K C, rfl⟩, a, ha⟩⟩

end Langlands.GroupScheme.ChevalleyIntegral
