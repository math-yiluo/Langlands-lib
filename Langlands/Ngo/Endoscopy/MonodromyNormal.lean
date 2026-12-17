import Langlands.Ngo.Endoscopy.MonodromyComparison
import Langlands.AlgebraicGeometry.EtaleLocalSystemLevelStructure
import Langlands.AlgebraicGeometry.FiniteLocallyConstantRepresentableProof
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.ShrinkYoneda

/-! # A finite family of frames over a normal base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

universe u v

namespace Langlands.Ngo.EtaleRightTorsor.Monodromy

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {D : Type v} [Group D] {P : EtaleRightTorsor X D}
  {T S : Over X}

/-- A framed irreducible étale chart with quasi-compact self-overlap. -/
structure Chart (P : EtaleRightTorsor X D) where
  base : Over X
  frame : P.F.obj (op base)
  etale : Etale base.hom
  irr : IrreducibleSpace base.left
  compact : CompactSpace (pairObj base base).left

namespace Chart

attribute [local instance] etale irr compact

theorem exists_through [IrreducibleSpace X]
    (hn : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
    (P : EtaleRightTorsor X D) (x : X) : ∃ V : Chart P, ∃ y, V.base.hom y = x := by
  obtain ⟨𝒰, h⟩ := P.locally_nonempty
  obtain ⟨i, y, rfl⟩ := ((Scheme.presieve₀_mem_precoverage_iff _).1 𝒰.mem₀).1 x
  obtain ⟨a⟩ := h i
  let f := 𝒰.f i
  have : Etale f := 𝒰.map_prop i
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  obtain ⟨hC, ho⟩ :=
    EtaleNormalLocallyIrreducible.isIrreducible_connectedComponent_of_etale f hn y
  let O : (𝒰.X i).Opens := ⟨connectedComponent y ∩ (f ⁻¹ᵁ U : Set (𝒰.X i)),
    ho.inter (f ⁻¹ᵁ U).2⟩
  have hy : y ∈ O := ⟨mem_connectedComponent, hxU⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hw⟩ :=
    (𝒰.X i).isBasis_affineOpens.exists_subset_of_mem_open hy O.2
  have hirr : IsIrreducible (W : Set (𝒰.X i)) :=
    ⟨⟨y, hyW⟩, hC.2.open_subset W.2 (hw.trans Set.inter_subset_left)⟩
  let W' : (𝒰.X i).Opens := W
  let U' : X.Opens := U
  let g := W'.ι ≫ f
  let k : Over.mk g ⟶ Over.mk f := Over.homMk W'.ι rfl
  have hc : CompactSpace ↥(Limits.pullback g g) := by
    have : IsAffine W'.toScheme := hW
    have hr : Set.range g ⊆ Set.range U'.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact (hw z.2).2
    let b := IsOpenImmersion.lift U'.ι g hr
    have hg : g = b ≫ U'.ι := (IsOpenImmersion.lift_fac ..).symm
    have := EtaleLocalSystem.isAffine_pullback_comp_ι hU b
    rw [hg]
    infer_instance
  exact ⟨⟨Over.mk g, P.F.map k.op a, inferInstanceAs (Etale g),
    Subtype.irreducibleSpace hirr, hc⟩, ⟨y, hyW⟩, rfl⟩

variable (A B C : Chart P)

abbrev sectionAt (f : T ⟶ A.base) := P.F.map f.op A.frame

def label : LocallyConstant (pairObj A.base B.base).left D :=
  coord P (A.sectionAt (fst _ _)) (B.sectionAt (snd _ _))

theorem label_pair (f : T ⟶ A.base) (g : T ⟶ B.base) :
    (A.label B).comap (pair f g).left.base.hom = coord P (A.sectionAt f) (B.sectionAt g) := by
  unfold label sectionAt
  rw [← coord_map, res_comp, res_comp, pair_fst, pair_snd]

theorem mem_label (f : T ⟶ A.base) (g : T ⟶ B.base) (t : T.left) :
    coord P (A.sectionAt f) (B.sectionAt g) t ∈ Set.range (A.label B) := by
  rw [← label_pair]
  exact ⟨(pair f g).left t, rfl⟩

theorem range_nonempty [IrreducibleSpace X] : (Set.range (A.label B)).Nonempty := by
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := nonempty_preirreducible_inter
    A.base.hom.isOpenMap.isOpen_range B.base.hom.isOpenMap.isOpen_range
    (Set.range_nonempty _) (Set.range_nonempty _)
  obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback a b (ha.trans hb.symm)
  exact ⟨_, t, rfl⟩

/-- Transition values compose because their two open images in the middle
chart meet. The two overlap points then lift to a common test scheme. -/
theorem range_mul {d e : D} (hd : d ∈ Set.range (A.label B)) (he : e ∈ Set.range (B.label C)) :
    d * e ∈ Set.range (A.label C) := by
  let i := snd A.base B.base
  let j := fst B.base C.base
  have hi : Etale i.left := inferInstanceAs (Etale (pullback.snd A.base.hom B.base.hom))
  have hj : Etale j.left := inferInstanceAs (Etale (pullback.fst B.base.hom C.base.hom))
  obtain ⟨_, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := nonempty_preirreducible_inter
    (i.left.isOpenMap _ ((A.label B).isLocallyConstant.isOpen_fiber d))
    (j.left.isOpenMap _ ((B.label C).isLocallyConstant.isOpen_fiber e))
    (Set.Nonempty.image _ hd) (Set.Nonempty.image _ he)
  obtain ⟨t, ht, ht'⟩ := Scheme.Pullback.exists_preimage_pullback a b (ha'.trans hb'.symm)
  let R := Over.mk (pullback.fst i.left j.left ≫ (pairObj A.base B.base).hom)
  let r : R ⟶ pairObj A.base B.base := Over.homMk (pullback.fst i.left j.left) rfl
  let s : R ⟶ pairObj B.base C.base := Over.homMk (pullback.snd i.left j.left) (by
    change _ = pullback.fst i.left j.left ≫ (pairObj A.base B.base).hom
    rw [← Over.w j, ← Over.w i, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hmid : r ≫ i = s ≫ j := Over.OverMorphism.ext pullback.condition
  have h₁ : coord P (A.sectionAt (r ≫ fst _ _)) (B.sectionAt (r ≫ i)) t = d := by
    unfold sectionAt
    rw [← res_comp, ← res_comp, coord_map]
    change A.label B (pullback.fst i.left j.left t) = d
    rw [ht]; exact ha
  have h₂ : coord P (B.sectionAt (s ≫ j)) (C.sectionAt (s ≫ snd _ _)) t = e := by
    unfold sectionAt
    rw [← res_comp, ← res_comp, coord_map]
    change B.label C (pullback.snd i.left j.left t) = e
    rw [ht']; exact hb
  rw [hmid] at h₁
  rw [← h₁, ← h₂, ← LocallyConstant.mul_apply, coord_mul]
  exact mem_label _ _ _ _ _

theorem range_finite [IrreducibleSpace X] : (Set.range (A.label B)).Finite := by
  obtain ⟨d, hd⟩ := B.range_nonempty A
  have hf := (B.label B).isLocallyConstant.range_finite
  exact (hf.preimage (f := fun e => d * e) (mul_right_injective d).injOn).subset
    (fun _ he => B.range_mul A B hd he)

/-- Frames which, in every chart, take coordinates among the transitions
from that chart to the reference chart. -/
def finiteFrames : Subfunctor P.F where
  obj T := {p | ∀ (A : Chart P) {S : Over X} (i : S ⟶ T.unop) (f : S ⟶ A.base) (t : S.left),
    coord P (A.sectionAt f) (P.F.map i.op p) t ∈ Set.range (A.label C)}
  map := by
    intro T R i p hp A S j f t
    change coord P _ (P.F.map j.op (P.F.map i.unop.op p)) t ∈ _
    rw [res_comp]
    exact hp A (j ≫ i.unop) f t

theorem finiteFrames_sheaf :
    Presheaf.IsSheaf (Scheme.etaleTopology.over X) C.finiteFrames.toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply (C.finiteFrames.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf)).2
  intro T p hp A S i f t
  obtain ⟨R, j, hj, r, rfl⟩ := EtaleLocalSystem.exists_mem_sieve_apply_eq
    ((Scheme.etaleTopology.over X).pullback_stable i hp) t
  have hi : P.F.map (j ≫ i).op p ∈ C.finiteFrames.obj (op R) := hj
  have h := hi A (𝟙 R) (j ≫ f) r
  unfold sectionAt at h
  rw [op_id, P.F.map_id, types_id_apply, ← res_comp, ← res_comp, coord_map] at h
  exact h

theorem mem_iff (f : T ⟶ A.base) (p : P.F.obj (op T)) :
    p ∈ C.finiteFrames.obj (op T) ↔
      ∀ t, coord P (A.sectionAt f) p t ∈ Set.range (A.label C) := by
  constructor
  · intro hp t
    simpa using hp A (𝟙 T) f t
  · intro hp B S i g t
    rw [← coord_mul P _ (A.sectionAt (i ≫ f)), LocallyConstant.mul_apply]
    apply B.range_mul A C (B.mem_label A g (i ≫ f) t)
    unfold sectionAt
    rw [← res_comp, coord_map]
    exact hp (i.left t)

theorem frame_mem : C.frame ∈ C.finiteFrames.obj (op C.base) := by
  intro A S i f t
  exact A.mem_label C f i t

local instance rangeFinite [IrreducibleSpace X] : Finite (Set.range (A.label C)) := (A.range_finite C).to_subtype

theorem small (V : X → Chart P) (hv : ∀ i, ∃ y, (V i).base.hom y = i) :
    FunctorToTypes.Small.{u} C.finiteFrames.toFunctor := by
  intro T
  let ev : C.finiteFrames.toFunctor.obj T →
      ∀ i : X, (pairObj T.unop (V i).base).left → ↥(Set.range ((V i).label C)) :=
    fun p i t => ⟨_, p.property (V i) (fst _ _) (snd _ _) t⟩
  apply small_of_injective (f := ev)
  intro p q h
  apply Subtype.ext
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf) _
    (covered (fun i => (V i).base) (fun x => ⟨x, hv x⟩) T.unop)).isSeparatedFor.ext
  intro S i hi
  obtain ⟨j, g, rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hi
  rw [← res_comp, ← res_comp]
  apply congrArg (P.F.map g.op)
  let a := (V j).sectionAt (snd T.unop _)
  have he : coord P a (P.F.map (fst T.unop (V j).base).op p.val) =
      coord P a (P.F.map (fst T.unop (V j).base).op q.val) := by
    ext t
    exact congrArg Subtype.val (congrFun (congrFun h j) t)
  exact (act_coord P a _).symm.trans ((congrArg (P.act a) he).trans (act_coord P a _))

section LocalModel

variable {E : Type u} [TopologicalSpace E] [DiscreteTopology E]
  (e : ↥(Set.range (A.label C)) ≃ E)

/-- The coordinate map on a test scheme equipped with a map to the chart. -/
def encode (f : T ⟶ A.base) (p : C.finiteFrames.toFunctor.obj (op T)) :
    C(↥T.left, E) where
  toFun t := e ⟨_, (A.mem_iff C f p.val).mp p.property t⟩
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.comp (g := e)
    exact IsLocallyConstant.desc _ Subtype.val (coord P _ _).isLocallyConstant Subtype.val_injective

def decode (f : T ⟶ A.base) (g : C(↥T.left, E)) : C.finiteFrames.toFunctor.obj (op T) := by
  let d : LocallyConstant T.left D := ⟨fun t => (e.symm (g t)).val,
    ((IsLocallyConstant.iff_continuous g).mpr g.continuous).comp (fun z => (e.symm z).val)⟩
  refine ⟨P.act (A.sectionAt f) d, (A.mem_iff C f _).mpr ?_⟩
  rw [coord_eq P _ _ (d := d) rfl]
  exact fun t => (e.symm (g t)).property

def model (f : T ⟶ A.base) : C.finiteFrames.toFunctor.obj (op T) ≃ C(↥T.left, E) where
  toFun := A.encode C e f
  invFun := A.decode C e f
  left_inv p := by
    apply Subtype.ext
    refine Eq.trans (congrArg (P.act (A.sectionAt f)) ?_) (act_coord P _ p.val)
    ext t
    exact congrArg Subtype.val (e.symm_apply_apply ⟨_, (A.mem_iff C f p.val).mp p.property t⟩)
  right_inv g := by
    ext t
    apply e.symm.injective
    dsimp only [encode, ContinuousMap.coe_mk]
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact DFunLike.congr_fun (coord_eq P _ _ (d := ⟨fun t => (e.symm (g t)).val,
      ((IsLocallyConstant.iff_continuous g).mpr g.continuous).comp (fun z => (e.symm z).val)⟩) rfl) t

abbrev chartMap (V : Over A.base.left) : (Over.map A.base.hom).obj V ⟶ A.base :=
  Over.homMk V.hom rfl

variable [FunctorToTypes.Small.{u} C.finiteFrames.toFunctor]

abbrev shrunk := FunctorToTypes.shrink.{u} C.finiteFrames.toFunctor

theorem shrunk_sheaf : Presheaf.IsSheaf (Scheme.etaleTopology.over X) C.shrunk := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_of_nat_equiv (fun _ => equivShrink _)
    (fun _ _ _ _ => by simp [shrunk]) ((isSheaf_iff_isSheaf_of_type _ _).mp C.finiteFrames_sheaf)

def localIso : (Over.map A.base.hom).op ⋙ C.shrunk ≅
    (Over.forget A.base.left).op ⋙ continuousMapPresheaf.{u, u} E := by
  refine NatIso.ofComponents (fun V => ((equivShrink.{u} _).symm.trans
    (A.model C e (A.chartMap V.unop))).toIso) ?_
  intro V W i
  ext p
  apply ContinuousMap.ext
  intro t
  let j := (Over.map A.base.hom).map i.unop
  have hj : j ≫ A.chartMap V.unop = A.chartMap W.unop := Over.OverMorphism.ext (Over.w i.unop)
  apply congrArg e
  apply Subtype.ext
  let q := (equivShrink.{u} (C.finiteFrames.toFunctor.obj ((Over.map A.base.hom).op.obj V))).symm p
  change coord P (A.sectionAt (A.chartMap W.unop))
    ((equivShrink.{u} _).symm (equivShrink.{u} _ (C.finiteFrames.toFunctor.map j.op q))).val t =
    coord P (A.sectionAt (A.chartMap V.unop)) q.val (j.left t)
  rw [Equiv.symm_apply_apply]
  change coord P _ (P.F.map j.op q.val) t = _
  rw [← hj]
  unfold sectionAt
  rw [← res_comp, coord_map]
  rfl

end LocalModel

/-- The representing finite étale scheme has a universal frame. It is
nonempty because the reference chart carries its chosen frame. -/
theorem frameCover [IrreducibleSpace X] (V : X → Chart P) (hv : ∀ i, ∃ y, (V i).base.hom y = i) :
    ∃ Y : Cover X, Nonempty Y.obj.left ∧ Nonempty (P.F.obj (op Y.obj)) := by
  let C := V (Classical.arbitrary X)
  let := C.small V hv
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X :=
    Scheme.Cover.mkOfCovers X (fun i => (V i).base.left) (fun i => (V i).base.hom)
      (fun x => ⟨x, hv x⟩) (fun i => (V i).etale)
  obtain ⟨Y, q, hq, he, ⟨r⟩⟩ := finiteLocallyConstantRepresentable X C.shrunk C.shrunk_sheaf
    ⟨𝒰, fun i => by
      let E := Shrink.{u} ↥(Set.range ((V i).label C))
      let : TopologicalSpace E := ⊥
      have : DiscreteTopology E := ⟨rfl⟩
      exact ⟨E, inferInstance, ⟨(V i).localIso C (E := E) (equivShrink _)⟩⟩⟩
  let a : C.finiteFrames.toFunctor.obj (op C.base) := ⟨C.frame, C.frame_mem⟩
  let b : C.base ⟶ Over.mk q := r.homEquiv.symm (equivShrink _ a)
  let s : C.finiteFrames.toFunctor.obj (op (Over.mk q)) :=
    (equivShrink _).symm (r.homEquiv (𝟙 _))
  exact ⟨cover q, ⟨b.left (Classical.arbitrary C.base.left)⟩, ⟨s.val⟩⟩

end Chart

/-- Every geometric frame has monodromy on a normal base. -/
theorem normal [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (hn : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
    (P : EtaleRightTorsor X D) :
    Nonempty (P.Frame x) ∧ ∀ p : P.Frame x, ∃ ρ, P.HasMonodromy x p ρ := by
  have := irreducibleSpace_of_isDomain_stalk X (fun z => (hn z).1)
  choose V hv using Chart.exists_through hn P
  obtain ⟨Y, hY, ⟨s⟩⟩ := Chart.frameCover V hv
  obtain ⟨y⟩ := liftPoint x Y
  let a := P.F.map y.op s
  obtain ⟨ρ, hρ⟩ := section_monodromy P y s
  refine ⟨⟨a⟩, fun p => ?_⟩
  let d := coord P a p (IsLocalRing.closedPoint Ω)
  have hd : LocallyConstant.const (Over.mk x).left d = coord P a p := by
    ext z
    rw [show z = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
    rfl
  have h := hρ.translate d
  rw [hd, act_coord] at h
  exact ⟨_, h⟩

end Langlands.Ngo.EtaleRightTorsor.Monodromy
