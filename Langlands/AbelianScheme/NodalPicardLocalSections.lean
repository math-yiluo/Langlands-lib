import Langlands.AbelianScheme.NodalPicardTorusKernel
import Langlands.AbelianScheme.NodalPicardLocalLiftStatement
import Langlands.GroupScheme.FiniteEtaleImage

/-! # Local sections of the normalization map on the identity component of the Picard scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.NodalPicardData

open Langlands.GroupScheme
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} (S : NodalPicardData p)

/-- A line bundle `L` on `X ×_k T` lifts a point `g` of the product of the Jacobians when, for
every component `C j` of the normalization, the pullback of `L` to `C j ×_k T` has fibrewise
degree zero and its class in `J j` is the `j`-th coordinate of `g`. -/
def IsLift {T : Over (Spec (.of k))} (g : T ⟶ S.jacobian.X) (L : (pullback p T.hom).Pic) :
    Prop :=
  ∀ j : Fin S.D.numComponents,
    ∃ h : Scheme.Pic.map (S.D.baseChange j T) L ∈
        (picardSubfunctorDegree (S.D.c j) 0).obj (op T),
      degreeZeroClass (S.rJ j) T ⟨_, h⟩ = g ≫ S.jacobianπ ⟨j⟩

variable {S}

/-- Lifts are stable under base change. -/
theorem IsLift.map {T T' : Over (Spec (.of k))} {g : T ⟶ S.jacobian.X}
    {L : (pullback p T.hom).Pic} (hL : S.IsLift g L) (a : T' ⟶ T) :
    S.IsLift (a ≫ g) (Scheme.Pic.map (baseChangeMap p a) L) := by
  intro j
  obtain ⟨h, hg⟩ := hL j
  let x := (picardSubfunctorDegree (S.D.c j) 0).toFunctor.map a.op ⟨_, h⟩
  have e : Scheme.Pic.map (S.D.baseChange j T') (Scheme.Pic.map (baseChangeMap p a) L) = x.1 :=
    S.D.pic_map_baseChange_baseChangeMap j a L
  refine ⟨e ▸ x.2, ?_⟩
  have e' : (⟨_, e ▸ x.2⟩ : (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op T')) = x :=
    Subtype.ext e
  rw [e', degreeZeroClass_map, hg, Category.assoc]

/-- If `L` lifts `g` and the class of `L` is a point `y` of `P`, then the normalization map
sends `y` to `g`. -/
theorem IsLift.comp_normalizationMap {T : Over (Spec (.of k))} {g : T ⟶ S.jacobian.X}
    {L : (pullback p T.hom).Pic} (hL : S.IsLift g L) {y : T ⟶ S.P.X}
    (hy : picardClass S.e T L = y ≫ S.incl) :
    y ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom = g := by
  apply S.jacobian_ext
  intro j
  rw [Category.assoc, S.comp_normalizationMap_π]
  obtain ⟨h, hφ⟩ := S.exists_degreeZeroClass_eq j.down y L hy
  obtain ⟨h', hg⟩ := hL j.down
  exact hφ.symm.trans hg

/-- Two lifts of the same point differ by a point of the torus and a line bundle from the base,
so the class of one lies in `P` when the class of the other does. -/
theorem IsLift.exists_factor {T : Over (Spec (.of k))} {g : T ⟶ S.jacobian.X}
    {L₁ L₂ : (pullback p T.hom).Pic} (h₁ : S.IsLift g L₁) (h₂ : S.IsLift g L₂)
    {y₂ : T ⟶ S.P.X} (hy₂ : y₂ ≫ S.incl = picardClass S.e T L₂) :
    ∃ y₁ : T ⟶ S.P.X, y₁ ≫ S.incl = picardClass S.e T L₁ := by
  have hj : ∀ j : Fin S.D.numComponents, Scheme.Pic.map (S.D.baseChange j T) (L₁ * L₂⁻¹) ∈
      (Scheme.Pic.mapHom (pullback.snd (S.D.c j) T.hom)).range := by
    intro j
    obtain ⟨h₁', hg₁⟩ := h₁ j
    obtain ⟨h₂', hg₂⟩ := h₂ j
    have heq := (degreeZeroClass_eq_iff (S.rJ j) _ _).1 (hg₁.trans hg₂.symm)
    rw [range_pic_mapHom_snd_eq_ker_toPicardFunctorHom (S.D.c j) (S.hc j) T, MonoidHom.mem_ker,
      ← Scheme.Pic.mapHom_apply, _root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_inv,
      mul_inv_eq_one]
    exact heq
  obtain ⟨z, M, hzM⟩ := S.exists_eq T _ hj
  refine ⟨(z ≫ S.torusMap.hom.hom) * y₂, ?_⟩
  have e : L₁ = (L₁ * L₂⁻¹) * L₂ := (inv_mul_cancel_right L₁ L₂).symm
  rw [e, picardClass_mul S.he, hzM, picardClass_mul S.he,
    (picardClass_eq_one_iff S.he S.hf (Scheme.Pic.map (pullback.snd p T.hom) M)).2 ⟨M, rfl⟩,
    mul_one, ← hy₂, ← S.comp_torusMap_incl, MonObj.mul_comp]

variable (S) in
/-- Over a scheme with one point, a point of the Picard scheme lies in `P` exactly when its
image does. -/
theorem factors_iff_mem_range {T : Over (Spec (.of k))} [Subsingleton T.left] (w : T ⟶ S.Q.X)
    (t : T.left) : (∃ y : T ⟶ S.P.X, y ≫ S.incl = w) ↔ w.left t ∈ Set.range S.incl.left := by
  rw [RelativeIdentityComponent.factors_iff_range_subset_connectedComponent S.hi,
    ← RelativeIdentityComponent.range_eq_connectedComponent S.hi]
  constructor
  · intro h
    exact h ⟨t, rfl⟩
  · rintro h _ ⟨t', rfl⟩
    rwa [Subsingleton.elim t' t]

/-- **Comparison of lifts at a point.** Let `L₁` lift a point `g₁` given by an open immersion
and `L₂` lift a point `g₂`, and let `t₁, t₂` have the same image in the product of the
Jacobians. Then the class of `L₁` at `t₁` lies in `P` exactly when the class of `L₂` at `t₂`
does. -/
theorem IsLift.mem_range_incl_iff {T₁ T₂ : Over (Spec (.of k))} {g₁ : T₁ ⟶ S.jacobian.X}
    (hg₁ : IsOpenImmersion g₁.left) {g₂ : T₂ ⟶ S.jacobian.X} {L₁ : (pullback p T₁.hom).Pic}
    {L₂ : (pullback p T₂.hom).Pic} (h₁ : S.IsLift g₁ L₁) (h₂ : S.IsLift g₂ L₂) {t₁ : T₁.left}
    {t₂ : T₂.left} (ht : g₁.left t₁ = g₂.left t₂) :
    (picardClass S.e T₁ L₁).left t₁ ∈ Set.range S.incl.left ↔
      (picardClass S.e T₂ L₂).left t₂ ∈ Set.range S.incl.left := by
  let R : Over (Spec (.of k)) := Over.mk (T₂.left.fromSpecResidueField t₂ ≫ T₂.hom)
  let r : R ⟶ T₂ := Over.homMk (T₂.left.fromSpecResidueField t₂) rfl
  have : Subsingleton R.left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (T₂.left.residueField t₂)))
  obtain ⟨s⟩ : Nonempty R.left := inferInstanceAs (Nonempty (Spec (T₂.left.residueField t₂)))
  have hrs : r.left s = t₂ := Scheme.fromSpecResidueField_apply _ _
  have hrange : Set.range (r ≫ g₂).left ⊆ Set.range g₁.left := by
    rintro _ ⟨s', rfl⟩
    refine ⟨t₁, ?_⟩
    rw [Subsingleton.elim s' s, Over.comp_left, Scheme.Hom.comp_apply, hrs, ht]
  let m : R ⟶ T₁ := liftOver g₁ (r ≫ g₂) hrange
  have hm : m ≫ g₁ = r ≫ g₂ := liftOver_fac _ _ _
  have hms : m.left s = t₁ := by
    apply g₁.left.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hm, Over.comp_left, Scheme.Hom.comp_apply,
      hrs, ht]
  have h₁' : S.IsLift (r ≫ g₂) (Scheme.Pic.map (baseChangeMap p m) L₁) := by
    rw [← hm]
    exact h₁.map m
  have h₂' := h₂.map r
  have k₁ : (∃ y : R ⟶ S.P.X, y ≫ S.incl =
      picardClass S.e R (Scheme.Pic.map (baseChangeMap p m) L₁)) ↔
      (picardClass S.e T₁ L₁).left t₁ ∈ Set.range S.incl.left := by
    rw [picardClass_map, S.factors_iff_mem_range _ s, Over.comp_left, Scheme.Hom.comp_apply, hms]
  have k₂ : (∃ y : R ⟶ S.P.X, y ≫ S.incl =
      picardClass S.e R (Scheme.Pic.map (baseChangeMap p r) L₂)) ↔
      (picardClass S.e T₂ L₂).left t₂ ∈ Set.range S.incl.left := by
    rw [picardClass_map, S.factors_iff_mem_range _ s, Over.comp_left, Scheme.Hom.comp_apply, hrs]
  rw [← k₁, ← k₂]
  exact ⟨fun ⟨_, hy⟩ ↦ h₂'.exists_factor h₁' hy, fun ⟨_, hy⟩ ↦ h₁'.exists_factor h₂' hy⟩

variable (S)

/-- The trivial line bundle lifts the identity point. -/
theorem isLift_one (T : Over (Spec (.of k))) : S.IsLift (1 : T ⟶ S.jacobian.X) 1 := by
  intro j
  have h1 : (1 : (pullback (S.D.c j) T.hom).Pic) ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op T) :=
    (picardSubgroupDegreeZero (S.D.c j) T).one_mem
  have e : Scheme.Pic.map (S.D.baseChange j T) 1 = 1 := Scheme.Pic.map_one _
  refine ⟨e ▸ h1, ?_⟩
  have e' : (⟨_, e ▸ h1⟩ : (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op T)) =
      ⟨(1 : (pullback (S.D.c j) T.hom).Pic), h1⟩ := Subtype.ext e
  rw [e', degreeZeroClass_one (S.hrJ j), S.one_comp_jacobianπ]

/-- The universal line bundle of fibrewise degree zero on `C j ×_k ∏ᵢ Jᵢ`, pulled back from
`C j ×_k J j`. -/
def universalJacobianBundle (j : Fin S.D.numComponents) :
    (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op S.jacobian.X) :=
  (_root_.Langlands.AbelianScheme.exists_degreeZeroClass_eq (r := S.rJ j) (S.σC j) (S.hσC j) (S.hc j) (S.jacobianπ ⟨j⟩)).choose

theorem degreeZeroClass_universalJacobianBundle (j : Fin S.D.numComponents) :
    degreeZeroClass (S.rJ j) S.jacobian.X (S.universalJacobianBundle j) = S.jacobianπ ⟨j⟩ :=
  (_root_.Langlands.AbelianScheme.exists_degreeZeroClass_eq (r := S.rJ j) (S.σC j) (S.hσC j) (S.hc j) (S.jacobianπ ⟨j⟩)).choose_spec

/-- Every point of the product of the Jacobians has an open neighbourhood over which the
universal point lifts to a line bundle on `X`. -/
theorem exists_isLift_opens (hlift : NodalPicardLocalLiftStatement.{u})
    (a : S.jacobian.X.left) :
    ∃ (U : S.jacobian.X.left.Opens) (_ : a ∈ U)
      (M : (pullback p (U.ι ≫ S.jacobian.X.hom)).Pic),
      S.IsLift (T := Over.mk (U.ι ≫ S.jacobian.X.hom)) (Over.homMk U.ι rfl) M := by
  obtain ⟨U, ha, M, hM⟩ :=
    hlift k X p S.D S.jacobian.X (fun j ↦ (S.universalJacobianBundle j).1) a
  refine ⟨U, ha, M, fun j ↦ ?_⟩
  let x := (picardSubfunctorDegree (S.D.c j) 0).toFunctor.map
    (Over.homMk U.ι rfl : Over.mk (U.ι ≫ S.jacobian.X.hom) ⟶ S.jacobian.X).op
    (S.universalJacobianBundle j)
  have e := hM j
  have hx : Scheme.Pic.map (S.D.baseChange j (Over.mk (U.ι ≫ S.jacobian.X.hom))) M ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op (Over.mk (U.ι ≫ S.jacobian.X.hom))) := by
    rw [e]; exact x.2
  refine ⟨hx, ?_⟩
  have e' : (⟨_, hx⟩ : (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj
      (op (Over.mk (U.ι ≫ S.jacobian.X.hom)))) = x := Subtype.ext e
  rw [e', degreeZeroClass_map, degreeZeroClass_universalJacobianBundle]

variable {S} in
/-- If `M` lifts the inclusion of an open `U` and the class of `M` at a point `t` of `U` lies in
`P`, then the normalization map has a section over an open neighbourhood of `t`. -/
theorem exists_section_of_isLift {U : S.jacobian.X.left.Opens}
    {M : (pullback p (U.ι ≫ S.jacobian.X.hom)).Pic}
    (hM : S.IsLift (T := Over.mk (U.ι ≫ S.jacobian.X.hom)) (Over.homMk U.ι rfl) M) (t : U)
    (ht : (picardClass S.e (Over.mk (U.ι ≫ S.jacobian.X.hom)) M).left t ∈
      Set.range S.incl.left) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S.jacobian.X.left) (_ : IsOpenImmersion f)
      (s : V ⟶ S.P.X.left),
      t.1 ∈ Set.range f ∧ s ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom.left = f := by
  let Ta : Over (Spec (.of k)) := Over.mk (U.ι ≫ S.jacobian.X.hom)
  let O : U.toScheme.Opens := (picardClass S.e Ta M).left ⁻¹ᵁ S.incl.left.opensRange
  let TO : Over (Spec (.of k)) := Over.mk (O.ι ≫ Ta.hom)
  let m : TO ⟶ Ta := Over.homMk O.ι rfl
  have hfac : ∃ y : TO ⟶ S.P.X, y ≫ S.incl = m ≫ picardClass S.e Ta M := by
    rw [RelativeIdentityComponent.factors_iff_range_subset_connectedComponent S.hi,
      ← RelativeIdentityComponent.range_eq_connectedComponent S.hi]
    rintro _ ⟨o, rfl⟩
    exact o.2
  obtain ⟨y, hy⟩ := hfac
  have hlift' := hM.map m
  have hy' : picardClass S.e TO (Scheme.Pic.map (baseChangeMap p m) M) = y ≫ S.incl := by
    rw [picardClass_map, hy]
  have hsec := hlift'.comp_normalizationMap hy'
  have htO : t ∈ O := ht
  refine ⟨O.toScheme, O.ι ≫ U.ι, inferInstance, y.left, ⟨⟨t, htO⟩, rfl⟩, ?_⟩
  exact (Over.comp_left ..).symm.trans (congrArg (fun f ↦ f.left) hsec)

variable {S} in
/-- Comparison of two lifts over open neighbourhoods at a common point. -/
theorem mem_range_incl_iff_of_isLift_opens {U : S.jacobian.X.left → S.jacobian.X.left.Opens}
    (hU : ∀ b, b ∈ U b) {M : ∀ b, (pullback p ((U b).ι ≫ S.jacobian.X.hom)).Pic}
    (hM : ∀ b, S.IsLift (T := Over.mk ((U b).ι ≫ S.jacobian.X.hom)) (Over.homMk (U b).ι rfl)
      (M b)) (b c : S.jacobian.X.left) (hc : c ∈ U b) :
    (picardClass S.e (Over.mk ((U c).ι ≫ S.jacobian.X.hom)) (M c)).left ⟨c, hU c⟩ ∈
        Set.range S.incl.left ↔
      (picardClass S.e (Over.mk ((U b).ι ≫ S.jacobian.X.hom)) (M b)).left ⟨c, hc⟩ ∈
        Set.range S.incl.left :=
  (hM c).mem_range_incl_iff (inferInstanceAs (IsOpenImmersion (U c).ι)) (hM b)
    (t₁ := ⟨c, hU c⟩) (t₂ := ⟨c, hc⟩) rfl

variable {S} in
/-- At the identity point, the class of a lift over an open neighbourhood lies in `P`. -/
theorem mem_range_incl_of_isLift_one {U : S.jacobian.X.left.Opens}
    {M : (pullback p (U.ι ≫ S.jacobian.X.hom)).Pic}
    (hM : S.IsLift (T := Over.mk (U.ι ≫ S.jacobian.X.hom)) (Over.homMk U.ι rfl) M)
    (t : U) (ht : t.1 = (1 : 𝟙_ (Over (Spec (.of k))) ⟶ S.jacobian.X).left
      (IdentityComponent.basePoint k)) :
    (picardClass S.e (Over.mk (U.ι ≫ S.jacobian.X.hom)) M).left t ∈ Set.range S.incl.left := by
  refine (hM.mem_range_incl_iff (inferInstanceAs (IsOpenImmersion U.ι))
    (S.isLift_one _) (t₁ := t) (t₂ := IdentityComponent.basePoint k) ht).2 ?_
  have h1 : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ S.Q.X) = 1 ≫ S.incl :=
    (MonObj.one_comp S.incl).symm
  rw [picardClass_one S.he, h1, Over.comp_left, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

variable {S} in
/-- Given lifts of the universal point over open neighbourhoods of all points of the product of
the Jacobians, the class of each lift at the centre of its neighbourhood lies in `P`: the set of
centres where it does is open, closed and contains the identity, and the product of the
Jacobians is connected. -/
theorem mem_range_incl_of_isLift_opens {U : S.jacobian.X.left → S.jacobian.X.left.Opens}
    (hU : ∀ b, b ∈ U b) {M : ∀ b, (pullback p ((U b).ι ≫ S.jacobian.X.hom)).Pic}
    (hM : ∀ b, S.IsLift (T := Over.mk ((U b).ι ≫ S.jacobian.X.hom)) (Over.homMk (U b).ι rfl)
      (M b)) (a : S.jacobian.X.left) :
    (picardClass S.e (Over.mk ((U a).ι ≫ S.jacobian.X.hom)) (M a)).left ⟨a, hU a⟩ ∈
      Set.range S.incl.left := by
  let Rg : Set S.Q.X.left := Set.range S.incl.left
  let F : ∀ b, (U b).toScheme ⟶ S.Q.X.left := fun b ↦
    (picardClass S.e (Over.mk ((U b).ι ≫ S.jacobian.X.hom)) (M b)).left
  let G : Set S.jacobian.X.left := {b | F b ⟨b, hU b⟩ ∈ Rg}
  have key : ∀ (b c : S.jacobian.X.left) (hc : c ∈ U b), c ∈ G ↔ F b ⟨c, hc⟩ ∈ Rg :=
    mem_range_incl_iff_of_isLift_opens hU hM
  have hRopen : IsOpen Rg := S.incl.left.isOpenEmbedding.isOpen_range
  have hRclosed : IsClosed Rg := by
    change IsClosed (Set.range (CommGroupScheme.groupHom S.i).hom.hom.left)
    rw [RelativeIdentityComponent.range_eq_connectedComponent S.hi]
    exact isClosed_connectedComponent
  have hGopen : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    intro b hb
    refine ⟨(U b).ι '' (F b ⁻¹' Rg), ?_, ?_, ⟨⟨b, hU b⟩, hb, rfl⟩⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (key b c.1 c.2).2 hc
    · exact (U b).ι.isOpenEmbedding.isOpenMap _ (hRopen.preimage (F b).continuous)
  have hGclosed : IsClosed G := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    refine ⟨(U b).ι '' (F b ⁻¹' Rgᶜ), ?_, ?_, ⟨⟨b, hU b⟩, hb, rfl⟩⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact fun h ↦ hc ((key b c.1 c.2).1 h)
    · exact (U b).ι.isOpenEmbedding.isOpenMap _ (hRclosed.isOpen_compl.preimage (F b).continuous)
  have he₀ : ∃ e₀, e₀ ∈ G := by
    let e₀ : S.jacobian.X.left :=
      (1 : 𝟙_ (Over (Spec (.of k))) ⟶ S.jacobian.X).left (IdentityComponent.basePoint k)
    exact ⟨e₀, mem_range_incl_of_isLift_one (hM e₀) ⟨e₀, hU e₀⟩ rfl⟩
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : ConnectedSpace S.jacobian.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton S.jacobian.X.hom
  have hG : G = Set.univ := IsClopen.eq_univ ⟨hGclosed, hGopen⟩ he₀
  have ha : a ∈ G := by rw [hG]; exact Set.mem_univ a
  exact ha

/-- **Local sections of the normalization map.** Every point of the product of the Jacobians
has an open neighbourhood over which the normalization map `P ⟶ ∏ⱼ Jⱼ` has a section. -/
theorem exists_local_section (hlift : NodalPicardLocalLiftStatement.{u})
    (a : S.jacobian.X.left) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S.jacobian.X.left) (_ : IsOpenImmersion f)
      (s : V ⟶ S.P.X.left),
      a ∈ Set.range f ∧ s ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom.left = f := by
  choose U hU M hM using S.exists_isLift_opens hlift
  exact exists_section_of_isLift (hM a) ⟨a, hU a⟩ (mem_range_incl_of_isLift_opens hU hM a)

end Langlands.AbelianScheme.NodalPicardData
