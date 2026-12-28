import Langlands.Endoscopy.Rigid.Global.CompactIdeleImage

/-! # The degree-one cokernel as a quotient of the norm-one image

An equivariant idèle lift determines a cokernel element independently of the
lift. The kernel is cut out by restrictions from norm-one class maps on the
permutation lattice, which form a compact set.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.NormOneIdeleClass

universe u v w

section Closed

variable {G : Type u} [Group G] {L : Type v} [AddCommGroup L] {D : Type w} [CommGroup D]
  [TopologicalSpace D] [T2Space D] [IsTopologicalGroup D]

private theorem closed_all {T I : Type*} [TopologicalSpace T] {P : T → I → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

theorem isClosed_equivMaps (A : G →* Module.End ℤ L) (B : G → D →* D)
    (hc : ∀ g, Continuous (B g)) : IsClosed (equivMaps A B : Set (L → D)) := by
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) (IsClosed.inter ?_ ?_)
  · exact closed_all fun x => closed_all fun y => isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).mul (continuous_apply y))
  · exact closed_all fun g => closed_all fun x => isClosed_eq (continuous_apply (A g x))
      ((hc g).comp (continuous_apply x))

theorem isCompact_normMaps (A : G →* Module.End ℤ L) (B : G → D →* D)
    (hc : ∀ g, Continuous (B g)) (N : Subgroup D) (hN : IsCompact (N : Set D)) :
    IsCompact ({p : L → D | ∀ x, p x ∈ N} ∩ (equivMaps A B : Set (L → D))) :=
  (isCompact_pi_infinite (s := fun _ : L => (N : Set D)) fun _ => hN).inter_right
    (isClosed_equivMaps A B hc)

end Closed

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}
  {E : IntermediateField F (AlgebraicClosure F)} [NumberField E] [IsGalois F E]

/-- An equivariant lift of the norm-one class map. -/
def normLift (f : normImage ι i E) : relationIdeles ι i E := f.property.2.choose

theorem normLift_class (f : normImage ι i E) (x : X ι i) :
    ideleClassMap E ((normLift f).val x) = f.val x :=
  congrFun f.property.2.choose_spec x

theorem normLift_full (f : normImage ι i E) (x : X ι i) :
    IdeleAbsoluteValue.full E ((normLift f).val x) = 1 := by
  change IdeleAbsoluteValue.ideleClass E (ideleClassMap E ((normLift f).val x)) = 1
  rw [normLift_class]
  exact f.property.1 x

variable (hE : E.fixingSubgroup ≤ i.level.subgroup)

include hE in
theorem ideleC_congr (p q : relationIdeles ι i E)
    (h : ∀ x, ideleClassMap E (p.val x) = ideleClassMap E (q.val x)) :
    ideleC ι i E p = ideleC ι i E q := by
  apply div_eq_one.mp
  refine (map_div (ideleC ι i E) p q).symm.trans ((ideleC_eq_one_iff hE _).mpr ?_)
  refine ⟨1, fun x => ?_⟩
  change 1 = ideleClassMap E (p.val x / q.val x)
  rw [map_div, h]
  exact (div_self' (ideleClassMap E (q.val x))).symm

/-- Send a norm-one idèle-class map on the relation lattice to the class of
any one of its equivariant lifts. -/
def normC (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) : normImage ι i E →* Coker ι i where
  toFun f := ideleC ι i E (normLift f)
  map_one' := by
    refine (ideleC_congr hE _ 1 ?_).trans (map_one _)
    intro x
    rw [normLift_class]
    exact (map_one (ideleClassMap E)).symm
  map_mul' f g := by
    rw [← map_mul]
    apply ideleC_congr hE
    intro x
    rw [normLift_class]
    change f.val x * g.val x = ideleClassMap E ((normLift f).val x * (normLift g).val x)
    rw [map_mul, normLift_class, normLift_class]

theorem normC_eq (f : normImage ι i E) (p : relationIdeles ι i E)
    (h : ∀ x, ideleClassMap E (p.val x) = f.val x) :
    normC ι hE f = ideleC ι i E p :=
  ideleC_congr hE (normLift f) p fun x => (normLift_class f x).trans (h x).symm

theorem normC_surjective (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) : Function.Surjective (normC ι hE) := by
  intro c
  obtain ⟨p, hp, rfl⟩ := exists_normOne_ideleC hE c
  let f : normImage ι i E := ⟨fun x => ideleClassMap E (p.val x), fun x => hp x, p, rfl⟩
  exact ⟨f, normC_eq hE f p fun _ => rfl⟩

private def restrictedClasses (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E] :
    Set (X ι i → IdeleClasses E) :=
  (fun (p : Y ι i → IdeleClasses E) (x : X ι i) => p x.val) ''
    ({p : Y ι i → IdeleClasses E | ∀ x, IdeleAbsoluteValue.ideleClass E (p x) = 1} ∩
      (permClasses ι i E : Set (Y ι i → IdeleClasses E)))

private theorem closed_restrictedClasses (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E] :
    IsClosed (restrictedClasses ι i E) := by
  have : T2Space (IdeleClasses E) := t2_ideleClasses E
  have hS := isCompact_normMaps (D := IdeleClasses E) (actY ι i) (classAction E)
    (fun g => (ideleClassEquiv (g.restrictNormal E).toRingEquiv).continuous)
    (IdeleAbsoluteValue.ideleClass E).toMonoidHom.ker (isCompact_ker_ideleClass E)
  let r (p : Y ι i → IdeleClasses E) (x : X ι i) := p x.val
  have hr : Continuous r := continuous_pi fun x => continuous_apply x.val
  exact (hS.image hr).isClosed

theorem isClosed_ker_normC (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) :
    IsClosed {f | normC ι hE f = 1} := by
  have he : {f | normC ι hE f = 1} =
      Subtype.val ⁻¹' (restrictedClasses ι i E) := by
    apply Set.ext
    intro f
    change ideleC ι i E (normLift f) = 1 ↔ f.val ∈ restrictedClasses ι i E
    rw [ideleC_eq_one_iff hE]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.val, ⟨normOne_of_extension _ (normLift_full f) p hp, p.property⟩,
        funext fun x => (hp x).trans (normLift_class f x)⟩
    · rintro ⟨p, ⟨-, hp⟩, he⟩
      exact ⟨⟨p, hp⟩, fun x => (congrFun he x).trans (normLift_class f x).symm⟩
  rw [he]
  exact (closed_restrictedClasses ι i E).preimage continuous_subtype_val

private theorem quotientTopology {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Type w} [Group H]
    (q : G →* H) (hs : Function.Surjective q) (hk : IsClosed {f | q f = 1}) :
    ∃ t : TopologicalSpace H, letI := t
      CompactSpace H ∧ T2Space H ∧ IsTopologicalGroup H ∧ Continuous q := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hs
  have : IsClosed (q.ker : Set G) := hk
  let t : TopologicalSpace H := TopologicalSpace.induced e.symm inferInstance
  have he : Topology.IsEmbedding e.symm := e.symm.injective.isEmbedding_induced
  have hc : Continuous q := by
    apply he.continuous_iff.mpr
    have h : e.symm ∘ q = (QuotientGroup.mk : G → G ⧸ q.ker) :=
      funext fun x => e.symm_apply_apply (QuotientGroup.mk x)
    rw [h]
    exact QuotientGroup.continuous_mk
  exact ⟨t, hs.compactSpace hc, he.t2Space, isTopologicalGroup_induced e.symm, hc⟩

/-- A compact Hausdorff group topology for which a given splitting field's
norm-one image maps continuously onto the cokernel. -/
theorem exists_coker_topology (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (hE : E.fixingSubgroup ≤ i.level.subgroup) :
    ∃ t : TopologicalSpace (Coker ι i), letI := t
      CompactSpace (Coker ι i) ∧ T2Space (Coker ι i) ∧ IsTopologicalGroup (Coker ι i) ∧
      Continuous (normC ι hE) := by
  have : CompactSpace (normImage ι i E) := isCompact_iff_compactSpace.mp (isCompact_normImage ι hE)
  exact quotientTopology (G := normImage ι i E) (H := Coker ι i)
    (normC ι hE) (normC_surjective ι hE) (isClosed_ker_normC ι hE)

end Langlands.Endoscopy.Rigid.Global.LevelFirst
