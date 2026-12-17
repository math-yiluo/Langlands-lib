import Langlands.Ngo.Hitchin.NeutralMark

/-! # Exceptional fibres of the neutral inclusion in a family

The finitely many points of the curve where the fibre of the group is not covered by
the neutral subgroup (the support of `π₀` in Ngô, Lemma 4.10.2), the sections of a
family of curves over these points, and labels of components on the corresponding
fibres of a bundle. -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.RelativeIdentityComponent

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin.Neutral

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}

/-- The exceptional points of a homomorphism: the points of the curve over which
some point of the ambient group lies outside the image. -/
def exceptionalSet (i : J ⟶ K) : Set X.left :=
  {v | ¬ K.toGrp.X.hom ⁻¹' {v} ⊆ Set.range (CommGroupScheme.groupHom i).hom.hom.left}

variable (i : J ⟶ K)

/-- Over a point with connected residue fibre, the relative identity component
contains the entire fibre. -/
theorem fibre_subset_range
    (hi : IsRelativeIdentityComponent K.toGrp (CommGroupScheme.groupHom i))
    (s : X.left) (hs : ConnectedSpace (residueFiber K.toGrp s).X.left) :
    K.toGrp.X.hom ⁻¹' {s} ⊆ Set.range (CommGroupScheme.groupHom i).hom.hom.left := by
  intro y hy
  obtain ⟨z, hz⟩ : y ∈ Set.range (K.toGrp.X.hom.fiberι s) := by
    rw [Scheme.Hom.range_fiberι]
    exact hy
  rw [← hz]
  change z ∈ K.toGrp.X.hom.fiberι s ⁻¹' Set.range (CommGroupScheme.groupHom i).hom.hom.left
  rw [preimage_range_inclusion_eq_identitySet K.toGrp _ hi s]
  change z ∈ connectedComponent (IdentityComponent.identityPoint (residueFiber K.toGrp s))
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

variable {i} [IrreducibleSpace X.left] [NoetherianSpace X.left]

/-- For the neutral inclusion over a curve, the exceptional points are finitely
many closed points. -/
theorem exceptionalSet_finite_closed (h : NeutralInclusion i) :
    (exceptionalSet i).Finite ∧ ∀ v ∈ exceptionalSet i, IsClosed ({v} : Set X.left) := by
  obtain ⟨W, hne, hc⟩ := h.connected
  have hsub : exceptionalSet i ⊆ (W : Set X.left)ᶜ := fun v hv hvW =>
    hv (fibre_subset_range i h.neutral v (hc v hvW))
  exact ⟨(W.isOpen.finite_compl_of_topologicalKrullDim_le_one h.dim hne).subset hsub,
    fun v hv => W.isOpen.isClosed_singleton_of_mem_compl h.dim hne (hsub hv)⟩

theorem finite_exceptionalSet (h : NeutralInclusion i) : Finite (exceptionalSet i) :=
  (exceptionalSet_finite_closed h).1.to_subtype

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom]

/-- The rational point of the curve at an exceptional point. -/
def rationalPoint (h : NeutralInclusion i) (v : exceptionalSet i) : Spec (.of k) ⟶ X.left :=
  pointOfClosedPoint X.hom v.1 ((exceptionalSet_finite_closed h).2 v.1 v.2)

variable (h : NeutralInclusion i) (v : exceptionalSet i)

@[reassoc (attr := simp)]
theorem rationalPoint_comp : rationalPoint h v ≫ X.hom = 𝟙 _ :=
  pointOfClosedPoint_comp _ _ _

theorem rationalPoint_apply (a : Spec (.of k)) : rationalPoint h v a = v.1 :=
  pointOfClosedPoint_apply _ _ _ _

theorem range_rationalPoint : Set.range (rationalPoint h v) = {v.1} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact rationalPoint_apply h v a
  · intro hx
    exact ⟨IsLocalRing.closedPoint k, (rationalPoint_apply h v _).trans hx.symm⟩

instance : IsClosedImmersion (rationalPoint h v) :=
  isClosedImmersion_of_comp_eq_id X.hom _ (rationalPoint_comp h v)

/-- The copy of a parameter scheme over an exceptional point inside the family. -/
def fibreSection (S : Over (Spec (.of k))) : S.left ⟶ (family X S).left :=
  pullback.lift (𝟙 S.left) (S.hom ≫ rationalPoint h v) (by simp)

variable (S : Over (Spec (.of k)))

@[reassoc (attr := simp)]
theorem fibreSection_fst : fibreSection h v S ≫ pullback.fst S.hom X.hom = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibreSection_snd :
    fibreSection h v S ≫ pullback.snd S.hom X.hom = S.hom ≫ rationalPoint h v :=
  pullback.lift_snd _ _ _

/-- The section is the base change of the rational point along the family. -/
theorem fibreSection_isPullback :
    IsPullback (fibreSection h v S) S.hom (family X S).hom (rationalPoint h v) := by
  have ho : IsPullback (fibreSection h v S ≫ pullback.fst S.hom X.hom) S.hom S.hom
      (rationalPoint h v ≫ X.hom) := by
    rw [fibreSection_fst, rationalPoint_comp]
    exact IsPullback.of_id_fst
  exact IsPullback.of_right ho (fibreSection_snd h v S) (IsPullback.of_hasPullback _ _)

instance : IsClosedImmersion (fibreSection h v S) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (fibreSection_isPullback h v S).flip
    (inferInstanceAs (IsClosedImmersion (rationalPoint h v)))

/-- The section is exactly the fibre of the family over the exceptional point. -/
theorem range_fibreSection :
    Set.range (fibreSection h v S) = (family X S).hom ⁻¹' {v.1} := by
  rw [range_of_isPullback (fibreSection_isPullback h v S), range_rationalPoint]

theorem pairwise_disjoint_range_fibreSection :
    Pairwise (fun v w : exceptionalSet i =>
      Disjoint (Set.range (fibreSection h v S)) (Set.range (fibreSection h w S))) := by
  intro v w hvw
  rw [range_fibreSection, range_fibreSection]
  exact Disjoint.preimage _ (Set.disjoint_singleton.mpr fun e => hvw (Subtype.ext e))

/-- Compatibility of the sections with base change of the parameter. -/
@[reassoc]
theorem fibreSection_naturality {T : Over (Spec (.of k))} (p : T ⟶ S) :
    p.left ≫ fibreSection h v S = fibreSection h v T ≫ ((Over.pullback X.hom).map p).left := by
  apply pullback.hom_ext
  · simp [fibreSection]
  · simp only [Category.assoc, fibreSection_snd, Over.w_assoc]
    simp [fibreSection]

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- At a rational point `s` of the parameter scheme, the section restricts to the
rational point on the corresponding copy of the curve. -/
@[reassoc]
theorem fibreSection_parameter (s : pt ⟶ S) :
    s.left ≫ fibreSection h v S = rationalPoint h v ≫ (parameterFiber X s).left := by
  apply pullback.hom_ext
  · simp [fibreSection, parameterFiber]
  · simp only [Category.assoc, fibreSection_snd, Over.w_assoc]
    simp [parameterFiber]

/-- Away from the exceptional fibres, every point of the ambient group of the family
comes from the subgroup. -/
theorem mem_range_of_forall_not_mem (y : ((baseChange (family X S).hom).obj K.toGrp).X.left)
    (hy : ∀ v, ((baseChange (family X S).hom).obj K.toGrp).X.hom y ∉
      Set.range (fibreSection h v S)) :
    y ∈ Set.range ((baseChange (family X S).hom).map (CommGroupScheme.groupHom i)).hom.hom.left := by
  have hr : Set.range ((baseChange (family X S).hom).map
      (CommGroupScheme.groupHom i)).hom.hom.left =
      pullback.fst K.toGrp.X.hom (family X S).hom ⁻¹'
        Set.range (CommGroupScheme.groupHom i).hom.hom.left :=
    range_of_isPullback (overPullback_isPullback (family X S).hom
      (CommGroupScheme.groupHom i).hom.hom)
  rw [hr]
  let z := (family X S).hom (((baseChange (family X S).hom).obj K.toGrp).X.hom y)
  have hfib : K.toGrp.X.hom ⁻¹' {z} ⊆ Set.range (CommGroupScheme.groupHom i).hom.hom.left := by
    by_contra hc
    exact hy ⟨z, hc⟩ (by rw [range_fibreSection]; exact rfl)
  apply hfib
  change (pullback.fst K.toGrp.X.hom (family X S).hom ≫ K.toGrp.X.hom) y = z
  rw [pullback.condition]
  rfl

/-- The group of the family restricted along the section is the constant family of the
fibre of the group at the rational point. -/
def sectionGroupIso :
    (baseChange (fibreSection h v S)).obj ((baseChange (family X S).hom).obj K.toGrp) ≅
      (baseChange S.hom).obj ((baseChange (rationalPoint h v)).obj K.toGrp) :=
  Descent.pullbackComparison (family X S).hom (fibreSection h v S) (S.hom ≫ rationalPoint h v)
      (fibreSection_snd h v S) K.toGrp ≪≫
    (Descent.pullbackComparison (rationalPoint h v) S.hom (S.hom ≫ rationalPoint h v) rfl
      K.toGrp).symm

theorem sectionGroupIso_fst :
    (sectionGroupIso h v S).hom.hom.hom.left ≫
        pullback.fst ((baseChange (rationalPoint h v)).obj K.toGrp).X.hom S.hom ≫
          pullback.fst K.toGrp.X.hom (rationalPoint h v) =
      pullback.fst ((baseChange (family X S).hom).obj K.toGrp).X.hom (fibreSection h v S) ≫
        pullback.fst K.toGrp.X.hom (family X S).hom := by
  simp [sectionGroupIso]

/-- Over an exceptional fibre, the components of any bundle over the family are labelled
by a finite étale cover, two points having the same label exactly when they differ by
a point of the subgroup. -/
theorem mark_nonempty [IsAffineHom K.X.hom] [LocallyOfFiniteType K.X.hom]
    (Q : Bun X K.toGrp S) :
    Nonempty (Mark Q (fibreSection h v S)
      (Set.range ((baseChange (family X S).hom).map (CommGroupScheme.groupHom i)).hom.hom.left)) := by
  have : IsAffineHom ((baseChange (rationalPoint h v)).obj K.toGrp).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom K.X.hom›
  have : LocallyOfFiniteType ((baseChange (rationalPoint h v)).obj K.toGrp).X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ ‹LocallyOfFiniteType K.X.hom›
  have : IsAffineHom ((baseChange (family X S).hom).obj K.toGrp).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom K.X.hom›
  have hc : pullback.fst K.toGrp.X.hom (rationalPoint h v) ⁻¹'
      Set.range (CommGroupScheme.groupHom i).hom.hom.left =
      IdentityComponent.identitySet ((baseChange (rationalPoint h v)).obj K.toGrp) :=
    closedRange h.neutral v.1 _
  have hU : Set.range ((baseChange (family X S).hom).map
      (CommGroupScheme.groupHom i)).hom.hom.left =
      pullback.fst K.toGrp.X.hom (family X S).hom ⁻¹'
        Set.range (CommGroupScheme.groupHom i).hom.hom.left :=
    range_of_isPullback (overPullback_isPullback (family X S).hom
      (CommGroupScheme.groupHom i).hom.hom)
  have hset : (sectionGroupIso h v S).hom.hom.hom.left ⁻¹'
      (pullback.fst ((baseChange (rationalPoint h v)).obj K.toGrp).X.hom S.hom ⁻¹'
        IdentityComponent.identitySet ((baseChange (rationalPoint h v)).obj K.toGrp)) =
      pullback.fst ((baseChange (family X S).hom).obj K.toGrp).X.hom (fibreSection h v S) ⁻¹'
        Set.range ((baseChange (family X S).hom).map
          (CommGroupScheme.groupHom i)).hom.hom.left := by
    rw [← hc, hU]
    ext y
    simp only [Set.mem_preimage]
    have hy := congrArg (fun f => f y) (sectionGroupIso_fst h v S)
    simp only [Scheme.Hom.comp_apply] at hy
    exact Iff.of_eq (congrArg (· ∈ Set.range (CommGroupScheme.groupHom i).hom.hom.left) hy)
  exact markExists Q (fibreSection h v S) _
    (hset ▸ ((componentQuotient ((baseChange (rationalPoint h v)).obj K.toGrp)).pull
      S.hom).transport (sectionGroupIso h v S))

end Langlands.Ngo.Hitchin.Neutral
