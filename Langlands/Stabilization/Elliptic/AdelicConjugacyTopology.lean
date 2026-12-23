import Langlands.Stabilization.Elliptic.ConjugacyRelation
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.AlgebraicGeometry.PointTopology.AffineGroupProofs
import Mathlib.Topology.LocallyConstant.Basic

/-! # Openness of the classes in a closed adelic orbit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.ConjugacyRelation

/-- The image of the conjugator relation on points consists precisely of conjugate pairs. -/
theorem mem_projection_iff {S : Scheme} {G : GroupScheme S} {O W : Over S}
    (i : O ⟶ G.X) (x y : W ⟶ O) :
    (∃ a : W ⟶ pullback (inclusion i) (pairs G),
      a ≫ pullback.fst _ _ = lift x y) ↔ IsConj (x ≫ i) (y ≫ i) := by
  have hxy : lift x y ≫ inclusion i = lift (x ≫ i) (y ≫ i) := by
    simp only [inclusion, comp_lift, lift_fst_assoc, lift_snd_assoc]
  constructor
  · rintro ⟨a, ha⟩
    let r := a ≫ pullback.snd (inclusion i) (pairs G)
    have he : lift (x ≫ i) (y ≫ i) = r ≫ pairs G := by
      rw [← hxy, ← ha, Category.assoc, pullback.condition]
      exact (Category.assoc _ _ _).symm
    rw [comp_pairs] at he
    have hx := congrArg (· ≫ fst _ _) he
    have hy := congrArg (· ≫ snd _ _) he
    simp only [lift_fst] at hx
    simp only [lift_snd] at hy
    exact isConj_iff.mpr ⟨r ≫ snd _ _, by rw [hx, ← hy]⟩
  · intro hc
    obtain ⟨k, hk⟩ := isConj_iff.mp hc
    have h : lift x y ≫ inclusion i = lift (x ≫ i) k ≫ pairs G := by
      rw [hxy, comp_pairs, lift_fst, lift_snd, hk]
    exact ⟨pullback.lift _ _ h, pullback.lift_fst _ _ _⟩

variable {F : Type} [Field F] [NumberField F]
  {X Y : Over (Spec (CommRingCat.of F))}

/-- Conrad's openness theorem in the affine point topology, with the spreads eliminated. -/
theorem adelic_open [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (p : X ⟶ Y)
    [Smooth p.left] [Surjective p.left] [GeometricallyConnected p.left] :
    IsOpenMap (X := RingPoint F X (Adeles F)) (Y := RingPoint F Y (Adeles F)) (fun x => x ≫ p) := by
  obtain ⟨S, X', hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ X
  obtain ⟨T, Y', hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence F ∅ Y
  let := hX
  let := hXc
  let := hY
  let := hYc
  have hopen := adelicSpreadSmoothOpen.2 F S.val T.val X' Y' X Y e e' p
  rw [numberFieldSpreadAffineTopology F S.val X' X e,
    numberFieldSpreadAffineTopology F T.val Y' Y e'] at hopen
  exact hopen

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {O : Over (Spec (CommRingCat.of F))}
  (i : O ⟶ G.X) [IsClosedImmersion i.left]

private theorem open_relation [IsAffine O.left]
    [Smooth (pullback.fst (inclusion i) (pairs G)).left]
    [Surjective (pullback.fst (inclusion i) (pairs G)).left]
    [GeometricallyConnected (pullback.fst (inclusion i) (pairs G)).left] :
    letI : IsAffine (O ⊗ O).left := tensor_isAffine F O O
    IsOpen (Set.range (α := RingPoint F (O ⊗ O) (Adeles F))
      (fun t : RingPoint F (pullback (inclusion i) (pairs G)) (Adeles F) =>
        t ≫ pullback.fst (inclusion i) (pairs G))) := by
  let P := pullback (inclusion i) (pairs G)
  let p := pullback.fst (inclusion i) (pairs G)
  have : IsAffine (O ⊗ O).left := tensor_isAffine F O O
  have : IsAffine (G.X ⊗ G.X).left := tensor_isAffine F G.X G.X
  have sq := (IsPullback.of_hasPullback (inclusion i) (pairs G)).map (Over.forget _)
  simp only [Over.forget_obj, Over.forget_map] at sq
  have : IsAffine P.left := IsAffine.of_isPullback sq
  have : LocallyOfFiniteType O.hom := by rw [← i.w]; infer_instance
  have : LocallyOfFiniteType (snd O O).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd O.hom O.hom))
  have : LocallyOfFiniteType (O ⊗ O).hom := by rw [← (snd O O).w]; infer_instance
  have : LocallyOfFiniteType P.hom := by rw [← p.w]; infer_instance
  exact (adelic_open p).isOpen_range

private theorem locallyConstant_of_open_relation {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → C) (g : A → A → B) (R : Set B) (hR : IsOpen R)
    (hc : Continuous (fun q : A × A => g q.1 q.2))
    (he : ∀ x y, g x y ∈ R ↔ f x = f y) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro y
  have h : f ⁻¹' {f y} = (fun x => g x y) ⁻¹' R := Set.ext fun x => (he x y).symm
  rw [h]
  exact hR.preimage (hc.comp (continuous_id.prodMk (continuous_const (y := y))))

/-- Smoothness, surjectivity and geometric connectedness for the projection imply
local constancy of the conjugacy class on the adelic points of the orbit. -/
theorem locallyConstant [IsAffine O.left]
    [Smooth (pullback.fst (inclusion i) (pairs G)).left]
    [Surjective (pullback.fst (inclusion i) (pairs G)).left]
    [GeometricallyConnected (pullback.fst (inclusion i) (pairs G)).left] :
    IsLocallyConstant (fun a : RingPoint F O (Adeles F) =>
      ConjClasses.mk (a ≫ i : AdelicGroupPoints F G)) := by
  have : IsAffine (O ⊗ O).left := tensor_isAffine F O O
  have : LocallyOfFiniteType O.hom := by rw [← i.w]; infer_instance
  refine locallyConstant_of_open_relation (B := RingPoint F (O ⊗ O) (Adeles F)) _
    (fun x y => lift x y) _ (open_relation i) (continuous_affineSchemePointPair F (Adeles F) O O) ?_
  intro x y
  exact (mem_projection_iff i x y).trans ConjClasses.mk_eq_mk_iff_isConj.symm

/-- The range of the closed immersion on adelic points is closed and carries a locally
constant map to conjugacy classes. -/
theorem closed_range
    [Smooth (pullback.fst (inclusion i) (pairs G)).left]
    [Surjective (pullback.fst (inclusion i) (pairs G)).left]
    [GeometricallyConnected (pullback.fst (inclusion i) (pairs G)).left] :
    let D := Set.range (fun t : RingPoint F O (Adeles F) => (t ≫ i : AdelicGroupPoints F G))
    IsClosed D ∧ IsLocallyConstant (fun x : D => ConjClasses.mk x.val) := by
  have : T2Space (Adeles F) := adeles_t2Space F
  have : IsAffine O.left := isAffine_of_isAffineHom i.left
  let f : RingPoint F O (Adeles F) → AdelicGroupPoints F G := fun t => t ≫ i
  have hf : IsClosedEmbedding f := by
    let e := G.affinePointsRingPointHomeomorph (CommAlgCat.of F (Adeles F))
    have he : f = e.symm ∘ (fun t : RingPoint F O (Adeles F) =>
        (t ≫ i : RingPoint F G.X (Adeles F))) := by
      funext t
      exact (G.affinePointsRingPointHomeomorph_symm_apply _ _).symm
    rw [he]
    exact e.symm.isClosedEmbedding.comp (isClosedEmbedding_affineSchemePointMap F (Adeles F) i)
  refine ⟨hf.isClosed_range, ?_⟩
  let e := hf.isEmbedding.toHomeomorph
  have he : (fun x : Set.range f => ConjClasses.mk x.val) =
      (fun t => ConjClasses.mk (f t)) ∘ e.symm := by
    funext x
    exact congrArg (fun y : Set.range f => ConjClasses.mk y.val) (e.apply_symm_apply x).symm
  change IsLocallyConstant (fun x : Set.range f => ConjClasses.mk x.val)
  rw [he]
  exact (locallyConstant i).comp_continuous e.symm.continuous

end Langlands.Stabilization.Elliptic.ConjugacyRelation
