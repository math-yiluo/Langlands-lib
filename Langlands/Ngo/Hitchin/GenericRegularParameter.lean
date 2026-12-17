import Langlands.Ngo.Hitchin.SplitCameralDescent
import Langlands.Ngo.Hitchin.PointEvaluationProof
import Langlands.Ngo.ToralDiscriminantProof
import Langlands.AlgebraicGeometry.ClosedRationalPoints

/-! # A generically regular parameter at a generic point -/

noncomputable section
universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.ClosedRationalPoints

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* P.Aut} {A : ToralTwist X.hom ρ act} {δ : ToralDilation k P}
  (E : A.Dilation δ) (D : LineBundle X.left)

private theorem exists_rational_frames [Smooth X.hom] [GeometricallyConnected X.hom] :
    ∃ x : Spec (.of k) ⟶ X.left, x ≫ X.hom = 𝟙 _ ∧ Nonempty (LineFrame D (Over.mk x)) ∧
      Nonempty (ρ.F.obj (op (Over.mk x))) := by
  obtain ⟨u, -⟩ := X.hom.surjective (IsLocalRing.closedPoint k)
  obtain ⟨Z, he, ⟨l⟩, ⟨s⟩, z, -⟩ := exists_split_chart X D (ρ := ρ) u
  let W := Over.mk (Z.hom ≫ X.hom)
  have : LocallyOfFiniteType W.hom := inferInstanceAs (LocallyOfFiniteType (Z.hom ≫ X.hom))
  obtain ⟨y, -⟩ := exists_rationalPoint_mem (X := W) ⊤ ⟨z, trivial⟩
  let f : Over.mk (y.left ≫ Z.hom) ⟶ Z := Over.homMk y.left rfl
  exact ⟨_, (Category.assoc _ _ _).trans (Over.w y), ⟨l.restrict f⟩, ⟨ρ.F.map f.op s⟩⟩

variable [Smooth (toralBase k P).hom]

private theorem regular_value_in_fibre (x : Spec (.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    (l : LineFrame D (Over.mk x)) (s : ρ.F.obj (op (Over.mk x)))
    (h : (toralRegular k P : Set (toralBase k P).left).Nonempty) :
    ∃ y : Over.mk x ⟶ E.twistedBase D, y.left (IsLocalRing.closedPoint k) ∈ E.twistedRegular D := by
  obtain ⟨r, hr⟩ := exists_rationalPoint_mem (X := toralBase k P) (toralRegular k P) h
  let v : Over.mk x ⟶ (Over.pullback X.hom).obj (toralBase k P) :=
    Over.homMk (pullback.lift r.left x ((Over.w r).trans hx.symm)) (pullback.lift_snd _ _ _)
  let y := (E.baseCoords l s).symm v
  refine ⟨y, ?_⟩
  change IsLocalRing.closedPoint k ∈ y.left ⁻¹ᵁ E.twistedRegular D
  rw [E.preimage_twistedRegular_coords l s, show E.baseCoords l s y = v from
    Equiv.apply_symm_apply _ _, show v.left ≫ pullback.fst _ _ = r.left from pullback.lift_fst _ _ _]
  exact hr

omit [IsAlgClosed k] in
private theorem generic_regular_of_value [Smooth X.hom] {C : Over X.left}
    {B : Over (Spec (.of k))} (a : Parameter X C B) (rs : C.left.Opens)
    (x : Spec (.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    [Surjective (pointEvaluation X x hx a)] (y : Over.mk x ⟶ C)
    (hy : y.left (IsLocalRing.closedPoint k) ∈ rs) :
    ∃ t : B.left, t ∈ genericPoints B.left ∧ t ∈ genericallyRegular X rs a := by
  let v := pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp x).symm)
  obtain ⟨t, ht⟩ := (pointEvaluation X x hx a).surjective (v (IsLocalRing.closedPoint k))
  have h := congrArg (fun p => pullback.fst C.hom x p) ht
  change (pointEvaluation X x hx a ≫ pullback.fst _ _) t =
    (v ≫ pullback.fst _ _) (IsLocalRing.closedPoint k) at h
  rw [pointEvaluation_fst, show v ≫ pullback.fst _ _ = y.left from pullback.lift_fst _ _ _] at h
  let U := genericallyRegular X rs a
  have hU : (U : Set B.left).Nonempty := by
    let w := mark X (constantMark X x hx B) t
    refine ⟨projection X B w, (mem_genericallyRegular X rs a _).mpr ⟨w, ?_, rfl⟩⟩
    change (mark X (constantMark X x hx B) ≫ a.left) t ∈ rs
    rwa [h]
  have hd : Dense (genericPoints B.left) := dense_iff_closure_eq.mpr genericPoints.closure
  obtain ⟨u, hu, hg⟩ := hd.inter_open_nonempty _ U.isOpen hU
  exact ⟨u, hg, hu⟩

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] [IsProper X.hom]
  [GeometricallyConnected X.hom]

/-- A generic point of the parameter scheme where the characteristic is
generically regular, together with smoothness of the parameter scheme. -/
theorem exists_generic_regular_parameter (b : P.Base) (hgood : GoodCharacteristic k b)
    (hD : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
    (hC : HasSplitPresentation D (E.twistedBase D))
    (B : Over (Spec (.of k)))
    (e : (schemeYoneda (Spec (.of k))).obj B ≅ base X (E.twistedBase D)) :
    ∃ t : B.left, Smooth B.hom ∧ t ∈ genericPoints B.left ∧
      t ∈ genericallyRegular X (E.twistedRegular D) (evaluation X e) := by
  obtain ⟨x, hx, ⟨l⟩, ⟨s⟩⟩ := exists_rational_frames X D (ρ := ρ)
  have hd := (toralDiscriminant k I M N P b hgood).2.2.2.1
  obtain ⟨y, hy⟩ := regular_value_in_fibre X E D x hx l s hd
  obtain ⟨hev, hsurj, -⟩ := pointEvaluation_proof k X D hD _ hC B e x hx
  obtain ⟨t, ht, hr⟩ := generic_regular_of_value X (evaluation X e) (E.twistedRegular D) x hx y hy
  refine ⟨t, ?_, ht, hr⟩
  have : Smooth (pullback.snd (E.twistedBase D).hom x) := by
    have h : (E.baseIso l s).hom.left ≫ pullback.snd (toralBase k P).hom (x ≫ X.hom) =
        pullback.snd (E.twistedBase D).hom x := Over.w _
    rw [← h]
    infer_instance
  rw [← pointEvaluation_snd X x hx (evaluation X e)]
  infer_instance

end Langlands.Ngo.Hitchin
