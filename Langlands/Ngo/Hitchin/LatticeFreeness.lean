import Langlands.Ngo.Hitchin.LatticeReduction
import Langlands.Ngo.Counting.LatticeTransitionProof
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Freeness of a closed discrete lattice at quasi-compact stabilizers -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding kernel
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.Ngo.Counting
open Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open private quotientKernel from Langlands.Ngo.Counting.LatticeTransitionProof
open private invariant from Langlands.Ngo.Counting.LatticeActionProof

variable {K : Type u} [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 S)
variable {G Q : CommGroupScheme (Spec (CommRingCat.of K))}
  {X Y : Over (Spec (CommRingCat.of K))} (D : LatticeReduction G Q X Y)

/-- A represented group quotient forces the discrete subgroup to be closed. -/
theorem closed_lattice : IsClosedImmersion D.lattice.incl.hom.hom.left := by
  have : IsSeparated Q.X.hom := fieldSeparated K Q.toGrp
  have := D.lattice.mono
  let h := kernel_isPullback D.project
  let j := D.lattice.incl.hom.hom
  have hj : j ≫ D.project.hom.hom = 1 :=
    (quotientKernel D.groupQuotient j).mpr ⟨𝟙 _, Category.id_comp _⟩
  let i := h.lift j (toUnit _) hj
  have hi : i ≫ (kernelι D.project).hom.hom = j := h.lift_fst _ _ _
  obtain ⟨r, hr⟩ := (quotientKernel D.groupQuotient (kernelι D.project).hom.hom).mp h.w
  have : IsIso i := by
    refine ⟨r, (cancel_mono j).mp ?_, (cancel_mono (kernelι D.project).hom.hom).mp ?_⟩
    · change r ≫ j = (kernelι D.project).hom.hom at hr
      rw [Category.assoc, hr, hi, Category.id_comp]
    · rw [Category.assoc, hi, Category.id_comp]; exact hr
  have he : i.left ≫ (kernelι D.project).hom.hom.left = j.left :=
    congrArg CommaMorphism.left hi
  change IsClosedImmersion j.left
  rw [← he]
  infer_instance

/-- Translation by the subgroup is free over every field. -/
theorem projection_geometry :
    Etale D.project.hom.hom.left ∧ Surjective D.project.hom.hom.left := by
  let a : SchemeAction G.toGrp G.X := ModObj.regular G.X
  have hf (T : Over S) (x : T ⟶ G.X) :
      Function.Injective (fun d : T ⟶ D.lattice.D.X => (a.restrict D.lattice.incl).act d x) := by
    intro d e h
    have := D.lattice.mono
    simp only [SchemeAction.restrict_act] at h
    change (d ≫ D.lattice.incl.hom.hom) * x = (e ≫ D.lattice.incl.hom.hom) * x at h
    exact (cancel_mono D.lattice.incl.hom.hom).mp (mul_right_cancel h)
  have h := LatticeOrbit.quotient_geometry (a.restrict D.lattice.incl) D.lattice.étale
    hf D.project.hom.hom D.groupQuotient
  exact ⟨h.1, h.2.1⟩

variable [IsAlgClosed K]

private theorem point_injective : Function.Injective
    (fun d : pt ⟶ D.lattice.D.X => d.left (IsLocalRing.closedPoint K)) := by
  have := D.lattice.étale
  intro d e h
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq D.lattice.D.X.hom
    (Over.w d) (Over.w e) h)

/-- The torsion-free condition on geometric points also holds on ground-field points. -/
theorem point_torsionFree : IsMulTorsionFree (pt ⟶ D.lattice.D.X) := by
  let U := ringTest K (AlgebraicClosure K)
  let p : U ⟶ pt := Over.homMk U.hom
  let f : (pt ⟶ D.lattice.D.X) →* (U ⟶ D.lattice.D.X) :=
    { toFun := fun d => p ≫ d
      map_one' := MonObj.comp_one _
      map_mul' := fun d e => MonObj.comp_mul _ d e }
  have : IsMulTorsionFree (U ⟶ D.lattice.D.X) := D.lattice.torsionFree
  apply Function.Injective.isMulTorsionFree f
  intro d e h
  apply D.point_injective
  let t : U.left := IsLocalRing.closedPoint (AlgebraicClosure K)
  have ht : p.left t = IsLocalRing.closedPoint K := Subsingleton.elim (α := S) _ _
  change d.left _ = e.left _
  rw [← ht]
  exact congrArg (fun g => g.left t) h

/-- A lattice element fixing a point lies with all its powers over a single
quasi-compact open. Its finite order forces it to be trivial. -/
theorem free_point (z : pt ⟶ X)
    (hz : QuasiCompact (pullback.snd (stabProj D.action).left z.left))
    (d : pt ⟶ D.lattice.D.X) (hd : D.action.act (d ≫ D.lattice.incl.hom.hom) z = z) :
    d = 1 := by
  let p := (stabProj D.action).left
  let s := pullback.fst p z.left ≫ (stabGroup D.action).left
  have : CompactSpace (pt).left := inferInstanceAs (CompactSpace S)
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p z.left)
  obtain ⟨V, hc, ho, hs, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range s.continuous) isOpen_univ (Set.subset_univ _)
  have := D.closed_lattice
  have := D.lattice.étale
  have hdisc : _root_.IsDiscrete (Set.univ : Set S) := isDiscrete_univ_iff.mpr inferInstance
  have hfin := (QuasiCompact.isCompact_preimage (f := D.lattice.incl.hom.hom.left)
    V ho hc).finite ((D.lattice.D.X.hom.isDiscrete_preimage hdisc).mono (Set.subset_univ _))
  have := D.point_torsionFree
  apply IsOfFinOrder.eq_one'
  apply finite_powers.mp
  apply Set.Finite.of_finite_image _ D.point_injective.injOn
  apply hfin.subset
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  apply hs
  let g := (d ^ n) ≫ D.lattice.incl.hom.hom
  have hfix : D.action.act g z = z := by
    unfold g
    induction n with
    | zero => rw [pow_zero, MonObj.one_comp, SchemeAction.act_one]
    | succ n ih => rw [pow_succ, MonObj.mul_comp, SchemeAction.act_mul, hd, ih]
  let y := stabLift D.action g z hfix
  have hy : y.left ≫ p = 𝟙 _ ≫ z.left := by
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left (stabLift_stabProj D.action g z hfix)
  let w := pullback.lift y.left (𝟙 _) hy
  have hw : w ≫ s = g.left := by
    unfold w s
    rw [pullback.lift_fst_assoc]
    exact congrArg CommaMorphism.left (stabLift_stabGroup D.action g z hfix)
  exact ⟨w (IsLocalRing.closedPoint K), congrArg (fun a => a (IsLocalRing.closedPoint K)) hw⟩

variable [LocallyOfFiniteType X.hom]

/-- For a space locally of finite type it suffices to check the stabilizer
bound at ground-field points, even for freeness on nonreduced tests. -/
theorem free (hc : ∀ z : pt ⟶ X, QuasiCompact (pullback.snd (stabProj D.action).left z.left))
    (T : Over S) (x : T ⟶ X) :
    Function.Injective (fun d : T ⟶ D.lattice.D.X => (D.action.restrict D.lattice.incl).act d x) := by
  let b := D.action.restrict D.lattice.incl
  have := D.lattice.étale
  have : IsOpenImmersion η[D.lattice.D.X].left :=
    isOpenImmersion_of_etale_section D.lattice.D.X.hom _ (Over.w η[D.lattice.D.X])
  have : LocallyOfFiniteType (stab b).hom := by
    rw [← Over.w (stabProj b)]
    infer_instance
  have hs : stabGroup b = 1 := by
    apply eq_one_of_range_subset_unit
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, hzw⟩ := FieldSchemePoints.exists_closed_specialization (stab b).hom z
    apply (hzw.map (stabGroup b).left.continuous).mem_open
      η[D.lattice.D.X].left.isOpenEmbedding.isOpen_range
    let p : pt ⟶ stab b := Over.homMk (pointOfClosedPoint (stab b).hom w hw)
      (pointOfClosedPoint_comp _ _ _)
    have h := D.free_point (p ≫ stabProj b) (hc _) (p ≫ stabGroup b) (by
      rw [← SchemeAction.restrict_act]
      change b.act (p ≫ stabGroup b) (p ≫ stabProj b) = _
      rw [← b.naturality, act_stabGroup_stabProj])
    let c := IsLocalRing.closedPoint K
    have hp : p.left c = w := pointOfClosedPoint_apply _ _ _ _
    refine ⟨c, ?_⟩
    rw [← hp]
    exact congrArg (fun f => f.left c) h.symm
  intro d e h
  change b.act d x = b.act e x at h
  have he : b.act (e⁻¹ * d) x = x := by
    rw [b.act_mul, h, ← b.act_mul, inv_mul_cancel, b.act_one]
  have h₁ := stabLift_stabGroup b _ _ he
  rw [hs, MonObj.comp_one] at h₁
  exact (inv_mul_eq_one.mp h₁.symm).symm

/-- The space projection is an étale surjection with the kernel acting
simply transitively on the lifts of any test section. -/
theorem kernel_torsor
    (hc : ∀ z : pt ⟶ X, QuasiCompact (pullback.snd (stabProj D.action).left z.left)) :
    IsKernelTorsor D.action D.project D.reduce := by
  obtain ⟨he, hs, ht⟩ := LatticeOrbit.quotient_geometry (D.action.restrict D.lattice.incl)
    D.lattice.étale (D.free hc) D.reduce D.orbitQuotient
  refine ⟨he, hs, fun T x => ⟨?_, ?_⟩⟩
  · intro g hg
    rw [D.reduce_act, hg, SchemeAction.act_one]
  intro z hxz
  simp only [SchemeAction.restrict_act] at ht
  obtain ⟨d, hd, hu⟩ := (ht T x z).mp hxz
  refine ⟨d ≫ D.lattice.incl.hom.hom,
    ⟨(quotientKernel D.groupQuotient _).mpr ⟨d, rfl⟩, hd⟩, ?_⟩
  rintro g ⟨hg, hgz⟩
  obtain ⟨e, rfl⟩ := (quotientKernel D.groupQuotient g).mp hg
  rw [hu e hgz]

section

variable (hc : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X,
  QuasiCompact (pullback.snd (stabProj D.action).left z.left))

include hc in
private theorem quotient_square :
    IsPullback ((D.action.restrict D.lattice.incl).act prod.fst prod.snd :
      D.lattice.D.X ⨯ X ⟶ X) prod.snd D.reduce D.reduce := by
  obtain ⟨_, _, ht⟩ := LatticeOrbit.quotient_geometry (D.action.restrict D.lattice.incl)
    D.lattice.étale (D.free hc) D.reduce D.orbitQuotient
  simpa only [Category.id_comp, Category.comp_id] using
    (D.action.restrict D.lattice.incl).isPullback_of_point_of_exact_orbits D.reduce
      (fun _ => invariant D.orbitQuotient) (fun T x y => (ht T x y).mp) (𝟙 X)

/-- The two projections from the relation of the space quotient are the
action of the lattice and projection to the original space. -/
def relationIso : D.lattice.D.X ⨯ X ≅ pullback D.reduce D.reduce :=
  (D.quotient_square hc).isoPullback

@[reassoc]
theorem relationIso_fst : (D.relationIso hc).hom ≫ pullback.fst D.reduce D.reduce =
    (D.action.restrict D.lattice.incl).act prod.fst prod.snd :=
  (D.quotient_square hc).isoPullback_hom_fst

@[reassoc]
theorem relationIso_snd : (D.relationIso hc).hom ≫ pullback.snd D.reduce D.reduce = prod.snd :=
  (D.quotient_square hc).isoPullback_hom_snd

end

end Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction
