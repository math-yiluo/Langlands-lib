import Langlands.Endoscopy.Generic.OrdinaryFibres
import Langlands.Endoscopy.Generic.OrdinaryClassesProof
import Langlands.Endoscopy.Generic.OrdinaryRegularProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Weyl orbits and rational transversals for the two image fibres -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality Weighted.StableToralClassProof MulAction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000

namespace OrdinaryFibres

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]

private theorem reflexive (x : Space G) : x ∈ stable G K x :=
  ⟨1, by rw [map_one, Module.End.one_apply]⟩

private theorem same (p : GaloisPinningData F K G) {x y : Space G}
    {t : lieKernel p.toSplitPinning.torus.toGrp K} (hx : OnPin p x t) (hy : OnPin p y t) :
    y ∈ stable G K x := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨h,hh⟩ := hy
  refine ⟨h⁻¹ * g, ?_⟩
  rw [adjoint_mul_apply, hg, ← hh, adjoint_inv_apply]

attribute [local instance] ordinaryImageIsometry_baseChangeAffine

private theorem geometric {g : Lie.AffinePoints G K}
    {u v : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K)}
    (h : adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K u) =
      Lie.kernelBaseChangeLinearEquiv F K G K v) :
    adjoint _ K ((Lie.affineBaseChangeEquiv F K G K).symm g) u = v := by
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, h]

private theorem finite_coords {I : Type*} (p : GaloisPinningData F K G)
    (x : I → Space G) (t : I → lieKernel p.toSplitPinning.torus.toGrp K)
    (hp : ∀ i, OnPin p (x i) (t i)) (hs : ∀ i j, x j ∈ stable G K (x i)) :
    (Set.range t).Finite := by
  cases isEmpty_or_nonempty I with
  | inl h => exact Set.finite_range t
  | inr h =>
    obtain ⟨i⟩ := h
    have := Ngo.finite_weylGroup p.toSplitPinning.rootDatum
    let f := fun w : p.toSplitPinning.rootDatum.weylGroup =>
      fun χ : characterLattice p.toSplitPinning.torus => coord (t i) (w • χ)
    apply Set.Finite.of_finite_image (f := fun v => fun χ => coord v χ) _
      (fun _ _ _ _ he => coord_injective p.isSplitTorus (congrFun he))
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    obtain ⟨a,ha⟩ := hp j
    obtain ⟨b,hb⟩ := hp i
    obtain ⟨c,hc⟩ := hs j i
    have eq : adjoint G K (b * c * a⁻¹)
        (Lie.kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning (t j))) =
        Lie.kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning (t i)) := by
      change adjoint G K a (GeometricLie.extend K G (x j)).val =
        Lie.kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning (t j)) at ha
      rw [← ha, adjoint_mul_apply, adjoint_inv_apply, adjoint_mul_apply, hc]
      exact hb
    obtain ⟨w,hw⟩ := conj_coord p.toSplitPinning _ (geometric eq)
    exact ⟨w,(funext hw).symm⟩

section Local
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [LocallyOfFiniteType G.X.hom] in
private theorem transversal (A : Set (Space G))
    (hf : (orbit (rationalPoints G) '' A).Finite) : Nonempty (Orbits G A) := by
  classical
  let I := ↥(orbit (rationalPoints G) '' A)
  let : Fintype I := hf.fintype
  have h (i : I) : ∃ a ∈ A, orbit (rationalPoints G) a = i.val := i.property
  choose p hp he using h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, p ∘ e, fun i => hp (e i), ?_, ?_⟩
  · intro a ha
    let i : I := ⟨_,a,ha,rfl⟩
    refine ⟨e.symm i, orbit_eq_iff.mp ?_⟩
    rw [Function.comp_apply, e.apply_symm_apply, he]
  · intro i j hij
    have h := orbit_eq_iff.mpr hij
    rw [Function.comp_apply, Function.comp_apply, he, he] at h
    exact e.injective (Subtype.ext h.symm)

private theorem by_label (A : Set (Space G)) {I : Type*} (f : A → I)
    (hf : (Set.range f).Finite) (hr : ∀ a : A, Regular G a.val)
    (hs : ∀ a b : A, f a = f b → b.val ∈ stable G K a.val) : Nonempty (Orbits G A) := by
  classical
  let := hf.fintype
  let p : Set.range f → A := fun i => i.property.choose
  let r := fun i => Classical.choice (stableReps (K := K) G (p i).val (hr (p i)))
  apply transversal
  refine (Set.finite_iUnion (fun i => Set.finite_range
    (fun j => orbit (rationalPoints G) ((r i).point j)))).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  let i : Set.range f := ⟨_, ⟨⟨x,hx⟩,rfl⟩⟩
  obtain ⟨j,hj⟩ := (r i).reps.covers x (hs (p i) ⟨x,hx⟩ i.property.choose_spec)
  exact Set.mem_iUnion.mpr ⟨i, j, (orbit_eq_iff.mpr hj).symm⟩

end Local

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H)

private theorem tags [IsAlgClosed K] {I : Type*} {y : I → Space H} {z : I → Space S}
    (d : ∀ i, C.ImageAt (y i) (z i)) :
    ∃ (t : I → lieKernel C.pinH.toSplitPinning.torus.toGrp K)
      (u : I → lieKernel C.pinS.toSplitPinning.torus.toGrp K),
      (∀ i, OnPin C.pinH (y i) (t i)) ∧ (∀ i, OnPin C.pinS (z i) (u i)) ∧
      (∀ i j, t i = t j ↔ u i = u j) := by
  choose a t ha ht hu using fun i => (ordinaryClasses C).2 (d i)
  refine ⟨t, fun i => Lie.targetMap (CommGroupScheme.groupHom (a i).hom) K (t i), ht, hu, ?_⟩
  intro i j
  have he : (a j).hom = (a i).hom := C.pinH.isSplitTorus.hom_ext_of_cocharacters_over_field
    (fun ν => (ha j ν).trans (ha i ν).symm)
  simp only [he]
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  have := C.pinH.toSplitPinning.isSplitTorus.isAffineHom
  have := C.pinS.toSplitPinning.isSplitTorus.isAffineHom
  let e := (a i).symm
  have h' := congrArg (Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K)
    (congrArg Additive.ofMul h)
  change Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K
      (Lie.targetMapLinear (CommGroupScheme.groupHom e.inv) K (Additive.ofMul (t i))) =
    Lie.targetMapLinear (CommGroupScheme.groupHom e.hom) K
      (Lie.targetMapLinear (CommGroupScheme.groupHom e.inv) K (Additive.ofMul (t j))) at h'
  rw [TransferFactor.targetMapLinear_hom_inv, TransferFactor.targetMapLinear_hom_inv] at h'
  exact Additive.ofMul.injective h'

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [IsAlgClosure F K]

/-- A subset of any forward diagram fibre has a finite rational transversal. -/
theorem forward (y : Space H) (A : Set (Space G))
    (hd : ∀ x ∈ A, Nonempty (C.Diagram y x)) : Nonempty (Orbits G A) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let d := fun i : A => Classical.choice (hd i.val i.property)
  obtain ⟨t,u,ht,hu,he⟩ := tags C (y := fun _ : A => y) (z := fun i => (d i).z)
    (fun i => (d i).target)
  have hf := finite_coords C.pinH (fun _ : A => y) t ht (fun _ _ => reflexive y)
  refine by_label (K := K) A t hf (fun i => (d i).X.regular) ?_
  intro i j h
  apply ((ordinaryClasses C).1 (d i) (d j)).mpr
  have h' := hu i
  rw [(he i j).mp h] at h'
  exact same C.pinS h' (hu j)

/-- A subset of any reverse diagram fibre has a finite rational transversal. -/
theorem reverse (x : Space G) (A : Set (Space H))
    (hd : ∀ y ∈ A, Nonempty (C.Diagram y x)) : Nonempty (Orbits H A) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let d := fun i : A => Classical.choice (hd i.val i.property)
  obtain ⟨t,u,ht,hu,he⟩ := tags C (y := fun i : A => i.val) (z := fun i => (d i).z)
    (fun i => (d i).target)
  have hf := finite_coords C.pinS (fun i => (d i).z) u hu
    (fun i j => ((ordinaryClasses C).1 (d i) (d j)).mp (reflexive x))
  refine by_label (K := K) A u hf (fun i => (d i).target.Y.regular) ?_
  intro i j h
  have h' := ht i
  rw [(he i j).mpr h] at h'
  exact same C.pinH h' (ht j)

end OrdinaryFibres

theorem ordinaryFibres : OrdinaryFibresStatement := by
  intro F K _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C D hd
  have h := fun y => OrdinaryFibres.forward C y {x | D.image y x} fun x hx => (hd.2.1 y x).mp hx
  have h' := fun x => OrdinaryFibres.reverse C x {y | D.image y x} fun y hy => (hd.2.1 y x).mp hy
  exact ⟨h,h',fun hc => (ordinaryRegular C D hc hd).2.2.mpr
    ⟨fun y _ => h y, fun x _ => h' x⟩⟩

end Langlands.Endoscopy.Generic
