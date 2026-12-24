import Langlands.Stabilization.Geometric.Descent.CentralQuotientComponent
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.NormalQuotientEtaleGluing

/-! # Frames on central quotient components -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme

section Scheme

variable {S S' : Scheme.{u}} {Z W M N Q R : GroupScheme S}
    {z : Z ⟶ M} {w : W ⟶ N} {q : M ⟶ Q} {r : N ⟶ R}

private theorem qc (f : M ⟶ N) [IsAffineHom M.X.hom] [IsAffineHom N.X.hom] :
    QuasiCompact f.hom.hom.left := by
  have : QuasiCompact (f.hom.hom.left ≫ N.X.hom) := by rw [Over.w]; infer_instance
  exact QuasiCompact.of_comp _ N.X.hom

/-- Compatible isomorphisms of groups and kernels induce a compatible
    isomorphism of the quotients. -/
theorem exists_quotientIso [IsAffineHom M.X.hom] [IsAffineHom Q.X.hom] [IsAffineHom R.X.hom]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range w) r)
    (e : M ≅ N) (i : Z ≅ W) (h : z ≫ e.hom = i.hom ≫ w) :
    ∃! f : Q ≅ R, q ≫ f.hom = e.hom ≫ r := by
  have he := RelativeRoot.IsFppfQuotient.of_iso_square w z r e i h hr
  let := qc q
  let := qc (e.hom ≫ r)
  exact ⟨FppfQuotientComparison.iso hq he, FppfQuotientComparison.iso_fac hq he,
    FppfQuotientComparison.iso_unique hq he⟩

theorem quotient_baseChange (b : S' ⟶ S)
    (h : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((GroupScheme.baseChange b).map z))
      ((GroupScheme.baseChange b).map q) := by
  rw [SubgroupFunctor.range_baseChangeHom]
  exact h.baseChange b

open LocalGroupIso

/-- A local isomorphism preserving the two embeddings of the same torus
    descends on every test scheme with a point of the cover. -/
theorem exists_localQuotientIso [IsAffineHom M.X.hom] [IsAffineHom Q.X.hom]
    [IsAffineHom R.X.hom] {U : Over S} {v : Z ⟶ N}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range v) r)
    (e : LocalGroupIso M N U)
    (h : ∀ {T : Over S} (a : T ⟶ U) (x : T ⟶ Z.X), e.toFun a (x ≫ z.hom.hom) = x ≫ v.hom.hom) :
    ∃ f : LocalGroupIso Q R U, ∀ {T : Over S} (a : T ⟶ U) (x : T ⟶ M.X),
      f.toFun a (x ≫ q.hom.hom) = e.toFun a x ≫ r.hom.hom := by
  let B := GroupScheme.baseChange U.hom
  let : IsAffineHom (B.obj M).X.hom := MorphismProperty.pullback_snd M.X.hom U.hom inferInstance
  let : IsAffineHom (B.obj Q).X.hom := MorphismProperty.pullback_snd Q.X.hom U.hom inferInstance
  let : IsAffineHom (B.obj R).X.hom := MorphismProperty.pullback_snd R.X.hom U.hom inferInstance
  have ht : B.map z ≫ e.toBaseChangeIso.hom = (Iso.refl (B.obj Z)).hom ≫ B.map v := by
    rw [Iso.refl_hom, Category.id_comp]
    apply hom_ext_points
    intro T x
    apply (baseChangePointsEquiv U.hom N T).injective
    rw [Grp.comp_hom_hom, ← Category.assoc, toBaseChangeIso_hom_points, baseChangePointsEquiv_comp,
      baseChangePointsEquiv_comp, h]
  obtain ⟨f, hf, _⟩ := exists_quotientIso (quotient_baseChange U.hom hq)
    (quotient_baseChange U.hom hr) e.toBaseChangeIso (Iso.refl _) ht
  refine ⟨ofBaseChangeIso f, ?_⟩
  intro T a x
  obtain ⟨y, rfl⟩ := (coverPointsEquiv M a).surjective x
  rw [← coverPointsEquiv_comp, ← ofBaseChangeIso_toBaseChangeIso e]
  change coverPointsEquiv R a (((coverPointsEquiv Q a).symm (coverPointsEquiv Q a
    (y ≫ (B.map q).hom.hom))) ≫ f.hom.hom.hom) =
    coverPointsEquiv N a (((coverPointsEquiv M a).symm (coverPointsEquiv M a y)) ≫
      e.toBaseChangeIso.hom.hom.hom) ≫ r.hom.hom
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, Category.assoc,
    ← Grp.comp_hom_hom, hf, Grp.comp_hom_hom, ← Category.assoc, coverPointsEquiv_comp]

/-- Every point of the quotient lifts after an epimorphic change of test. -/
theorem exists_epi_lift (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    {T : Over S} (x : T ⟶ Q.X) :
    ∃ (V : Over S) (b : V ⟶ T), Epi b ∧ ∃ y : V ⟶ M.X, b ≫ x = y ≫ q.hom.hom := by
  let := hq.1
  let := hq.2.1
  let V : Over S := Over.mk (Limits.pullback.fst x.left q.hom.hom.left ≫ T.hom)
  let b : V ⟶ T := Over.homMk (Limits.pullback.fst x.left q.hom.hom.left) rfl
  let y : V ⟶ M.X := Over.homMk (Limits.pullback.snd x.left q.hom.hom.left) (by
    rw [← Over.w q.hom.hom, ← Category.assoc, ← Limits.pullback.condition,
      Category.assoc, Over.w x]
    rfl)
  have : Epi b.left := Flat.epi_of_flat_of_surjective
    (Limits.pullback.fst x.left q.hom.hom.left)
  exact ⟨V, b, Over.epi_of_epi_left _, y, Over.OverMorphism.ext Limits.pullback.condition⟩

end Scheme

namespace QuotientFrame

variable {F : Type u} [Field F] [CharZero F] {H : MultipleGroup F}
    (W : CentralTorus H) {f : Frame H.component} (hf : f ∈ H.frames)

include hf in
private theorem exists_iso (i j : H.Index) :
    ∃ e : LocalGroupIso (quotientAt W j).group (quotientAt W i).group (barSpec F),
      ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ (H.component j).G.X),
        e.toFun a (x ≫ (quotientAt W j).map.hom.hom) =
          (f.ψ i j).toFun a x ≫ (quotientAt W i).map.hom.hom := by
  let := (H.component j).reductive.isAffineHom
  let := (quotientAt W j).central.target.isAffineHom
  let := (quotientAt W i).central.target.isAffineHom
  exact exists_localQuotientIso (quotientAt W j).central.quotient
    (quotientAt W i).central.quotient (f.ψ i j) (fun a z => W.compatible f hf i j a z)

/-- The isomorphism induced by the given frame on the indicated components. -/
def iso (i j : H.Index) :
    LocalGroupIso (quotientAt W j).group (quotientAt W i).group (barSpec F) :=
  (exists_iso W hf i j).choose

theorem iso_map (i j : H.Index) {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ barSpec F) (x : T ⟶ (H.component j).G.X) :
    (iso W hf i j).toFun a (x ≫ (quotientAt W j).map.hom.hom) =
      (f.ψ i j).toFun a x ≫ (quotientAt W i).map.hom.hom :=
  (exists_iso W hf i j).choose_spec a x

set_option maxHeartbeats 800000 in
/-- Descend the frame isomorphisms, retaining their simply connected lifts
    and their Galois cochains. -/
def frame : Frame (fun i => (quotientAt W i).component) where
  ψ := iso W hf
  ψsc := f.ψsc
  lift i j T a x := by
    change T ⟶ (H.component j).sc.X at x
    change (quotientAt W i).component.project ((f.ψsc i j).toFun a x) =
      (iso W hf i j).toFun a ((quotientAt W j).component.project x)
    rw [(quotientAt W i).project, f.lift, (quotientAt W j).project, iso_map]
  u := f.u
  locallyConstant := f.locallyConstant
  inner i j σ T a x := by
    change T ⟶ (quotientAt W j).group.X at x
    change (iso W hf i j).toFun a x =
      MulAut.conj ((quotientAt W i).component.project (a ≫ f.u i j σ))
        ((iso W hf i j).toFun (a ≫ galArrow σ) x)
    obtain ⟨V, b, hb, y, hy⟩ := exists_epi_lift (quotientAt W j).central.quotient x
    apply (cancel_epi b).mp
    rw [← LocalGroupIso.naturality, hy, iso_map, f.inner i j σ]
    rw [ComponentQuotient.project]
    simp only [MulAut.conj_apply, MonObj.mul_comp,
      GrpObj.inv_comp, MonObj.comp_mul, GrpObj.comp_inv, ← LocalGroupIso.naturality, hy,
      iso_map, Component.project, Category.assoc]
  comp i j k T a x := by
    change T ⟶ (quotientAt W k).group.X at x
    change (iso W hf i k).toFun a x = (iso W hf i j).toFun a ((iso W hf j k).toFun a x)
    obtain ⟨V, b, hb, y, hy⟩ := exists_epi_lift (quotientAt W k).central.quotient x
    apply (cancel_epi b).mp
    rw [← LocalGroupIso.naturality, ← LocalGroupIso.naturality, ← LocalGroupIso.naturality,
      hy, iso_map, iso_map, iso_map, f.comp i j k]
  comp_u := f.comp_u

/-- An inner change upstairs gives the same change on the quotient. -/
theorem equivalent {f' : Frame H.component} (hf' : f' ∈ H.frames)
    (h : f.Equivalent f') : (frame W hf).Equivalent (frame W hf') := by
  obtain ⟨g, hg, hu⟩ := h
  refine ⟨g, ?_, hu⟩
  intro i j T a x
  change T ⟶ (quotientAt W j).group.X at x
  change (iso W hf' i j).toFun a x =
    MulAut.conj ((quotientAt W i).component.project (a ≫ g i j)) ((iso W hf i j).toFun a x)
  obtain ⟨V, b, hb, y, hy⟩ := exists_epi_lift (quotientAt W j).central.quotient x
  apply (cancel_epi b).mp
  rw [← LocalGroupIso.naturality, hy, iso_map, hg, ComponentQuotient.project]
  simp only [MulAut.conj_apply, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul,
    GrpObj.comp_inv, ← LocalGroupIso.naturality, hy, iso_map, Component.project, Category.assoc]

/-- The quotient family with the full inner class of a descended frame. -/
def multiple : MultipleGroup F where
  Index := H.Index
  nonempty := H.nonempty
  finite := H.finite
  component i := (quotientAt W i).component
  frames := {g | (frame W H.isClass.choose_spec.1).Equivalent g}
  isClass := by
    let h := H.isClass.choose_spec.1
    exact ⟨frame W h, equivalent W h h ((H.isClass.choose_spec.2 _).mp h), fun _ => Iff.rfl⟩

theorem frame_mem : frame W hf ∈ (multiple W).frames :=
  equivalent W H.isClass.choose_spec.1 hf ((H.isClass.choose_spec.2 _).mp hf)

/-- The quotient projection on multiple groups uses the identity on the
    simply connected groups and the identity on component indices. -/
def extension : CentralExtension H (multiple W) where
  index i := i
  map i := (quotientAt W i).map
  mapSC _ := 𝟙 _
  lift i := by rw [Category.id_comp]; exact (quotientAt W i).lift
  compatible := by
    let h := H.isClass.choose_spec.1
    refine ⟨_, h, frame W h, frame_mem W h, ?_, ?_⟩
    · intro i j T a x
      exact (iso_map W h i j a x).symm
    · intro i j σ
      exact (Category.comp_id _).symm
  kernel := W
  bijective := Function.bijective_id
  quotient i := (quotientAt W i).central.quotient

end QuotientFrame

end Langlands.Stabilization.Geometric.Descent
