import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # The centralizer of a rational trace parameter at finite places -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiCartesianMonoidalCategory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

private theorem mem_ordinaryCentralizer_iff {X : Type*} [Group X] (g x : X) :
    x ∈ twistedCentralizer (MonoidHom.id X) g ↔ x * g = g * x := by
  change x⁻¹ * g * x = g ↔ _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

private theorem range_le_of_affinePoints {F : Type} [Field F]
    {G C T : GroupScheme (Spec (CommRingCat.of F))} [IsAffine C.X.left]
    (c : C ⟶ G) (t : T ⟶ G)
    (h : ∀ A : CommAlgCat (CommRingCat.of F),
      (C.affinePointsTarget c A).range ≤ (T.affinePointsTarget t A).range) :
    SubgroupFunctor.range c ≤ SubgroupFunctor.range t := by
  let e := affineSchemeOverIso F C.X
  let A := CommAlgCat.of F (AffineCoordinateRing F C.X)
  let z : G.affinePoints A := e.inv ≫ c.hom.hom
  have hm := h A (show z ∈ (C.affinePointsTarget c A).range from ⟨e.inv, rfl⟩)
  obtain ⟨a, ha⟩ := hm
  change a ≫ t.hom.hom = e.inv ≫ c.hom.hom at ha
  intro W z hz
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  apply SubgroupFunctor.mem_range.mpr
  refine ⟨b ≫ e.hom ≫ a, ?_⟩
  calc
    (b ≫ e.hom ≫ a) ≫ t.hom.hom = b ≫ e.hom ≫ (a ≫ t.hom.hom) := by
      simp only [Category.assoc]
    _ = b ≫ e.hom ≫ (e.inv ≫ c.hom.hom) :=
      congrArg (fun x : G.affinePoints A => b ≫ e.hom ≫ x) ha
    _ = b ≫ c.hom.hom := by rw [Iso.hom_inv_id_assoc]

section Rational

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  (g : RationalGroupPoints k G)

private def rationalSection : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X :=
  (ringTestSelfIso k).inv ≫ g

omit [IsAffine G.X.left] in
set_option backward.isDefEq.respectTransparency false in
private theorem localSection (v : Langlands.Global.FinitePlace k) :
    let F := FiniteCompletion k v
    let b := Spec.algebraMap k F
    (baseChangeBasePointsEquiv b G).symm (toUnit (Over.mk b) ≫ rationalSection g) =
      (ringTestSelfIso F).inv ≫ affinePointsBaseChangeMulEquiv k F F G
        (atPlace k G (.inr v) (rational k G g)) := by
  dsimp only
  let F := FiniteCompletion k v
  let b := Spec.algebraMap k F
  apply (baseChangeBasePointsEquiv b G).injective
  change (baseChangeBasePointsEquiv b G)
    ((baseChangeBasePointsEquiv b G).symm (toUnit (Over.mk b) ≫ rationalSection g)) = _
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left]
  simp only [Over.comp_left, Category.assoc]
  let p : G.affinePoints (CommAlgCat.of k F) := atPlace k G (.inr v) (rational k G g)
  have hp := affinePointsBaseChangeMulEquiv_symm_left k F F G
    (affinePointsBaseChangeMulEquiv k F F G p)
  rw [MulEquiv.symm_apply_apply] at hp
  change _ = (ringTestSelfIso F).inv.left ≫
    (affinePointsBaseChangeMulEquiv k F F G p).left ≫ pullback.fst G.X.hom b
  rw [← hp]
  change (toUnit (Over.mk b)).left ≫ ((ringTestSelfIso k).inv.left ≫ g.left) =
    (ringTestSelfIso F).inv.left ≫
      (atPlace k G (.inr v) (rational k G g)).left
  have h : atPlace k G (.inr v) (rational k G g) =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k F)) g := by
    change G.affinePointMap _ (G.affinePointMap _ g) = _
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    congr 2
  rw [h, affinePointMap_apply, Over.comp_left]
  simp [ringTestSelfIso, b, Spec.algebraMap]
  exact (congrArg (fun a => b ≫ a) (Category.id_comp g.left)).trans
    (Category.id_comp (b ≫ g.left)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointCentralizer_affine (F : Type) [Field F]
    (J : GroupScheme (Spec (CommRingCat.of F))) (x : J.affinePoints (CommAlgCat.of F F))
    (A : CommAlgCat (CommRingCat.of F)) :
    (J.pointCentralizer ((ringTestSelfIso F).inv ≫ x)).carrier (ringTest F A) =
      twistedCentralizer (MonoidHom.id _) (J.affinePointMap
        (CommAlgCat.ofHom (Algebra.ofId F A)) x) := by
  let xA := J.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x
  let q : ringTest F A ⟶ ringTest F F :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Algebra.ofId F A)).op
  have hx : toUnit (ringTest F A) ≫ (ringTestSelfIso F).inv ≫ x = xA := by
    change toUnit (ringTest F A) ≫ (ringTestSelfIso F).inv ≫ x = q ≫ x
    rw [toUnit_unique (toUnit (ringTest F A)) (q ≫ (ringTestSelfIso F).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply Subgroup.ext
  intro a
  have h := J.mem_pointCentralizer ((ringTestSelfIso F).inv ≫ x) a
  rw [hx] at h
  exact h.trans (mem_ordinaryCentralizer_iff xA a).symm

/-- A rational point whose centralizer is a torus at one finite place has a
torus as its centralizer at every finite place. -/
theorem isSimilitudeRegularAt_of_rational
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (v w : Langlands.Global.FinitePlace k)
    (h : IsSimilitudeRegularAt i v true (atPlace k G (.inr v) (rational k G g))) :
    IsSimilitudeRegularAt i w false (atPlace k G (.inr w) (rational k G g)) := by
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  obtain ⟨C, c, hc, hclosed⟩ := G.pointCentralizer_isClosedRepresentable (rationalSection g)
  have aux (u : Langlands.Global.FinitePlace k) :
      let F := FiniteCompletion k u
      let b := Spec.algebraMap k F
      let J := (GroupScheme.baseChange b).obj G
      let C' := (GroupScheme.baseChange b).obj C
      let c' := (GroupScheme.baseChange b).map c
      ∀ A : CommAlgCat (CommRingCat.of F), (C'.affinePointsTarget c' A).range =
        twistedCentralizer (MonoidHom.id _) (J.affinePointMap
          (CommAlgCat.ofHom (Algebra.ofId F A))
          (affinePointsBaseChangeMulEquiv k F F G (atPlace k G (.inr u) (rational k G g)))) := by
    dsimp only
    intro A
    have hr := (hc.baseChange (Spec.algebraMap k (FiniteCompletion k u))).2
    rw [G.pointCentralizer_baseChange, localSection g u] at hr
    exact (congrArg (fun P => SubgroupFunctor.carrier P (ringTest (FiniteCompletion k u) A))
      hr).trans (pointCentralizer_affine _ _ _ _)
  obtain ⟨_, T, t, ht, _⟩ := h
  let F := FiniteCompletion k v
  let b := Spec.algebraMap k F
  let C' := (GroupScheme.baseChange b).obj C
  let c' := (GroupScheme.baseChange b).map c
  have hc' : IsClosedSubgroup c' := hclosed.baseChange b
  let : IsAffine ((GroupScheme.baseChange b).obj G).X.left := by
    change IsAffine (pullback G.X.hom b)
    infer_instance
  let : IsAffineHom C'.X.hom := hc'.isAffineHom
  let : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
  let : IsAffine C'.X.left := isAffine_of_isAffineHom C'.X.hom
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have hRange (A : CommAlgCat (CommRingCat.of F)) :
      (C'.affinePointsTarget c' A).range = (affinePointsTarget T.toGrp t A).range :=
    (aux v A).trans (ht.2.2 A).symm
  let e := hc'.sourceIsoOfRangeEq ht.2.1
    (le_antisymm (range_le_of_affinePoints c' t fun A => (hRange A).le)
      (range_le_of_affinePoints t c' fun A => (hRange A).ge))
  have hC : IsTorus C := IsTorus.of_baseChange (K := F) (IsTorus.of_iso e ht.1)
  let b' := Spec.algebraMap k (FiniteCompletion k w)
  let C'' := (GroupScheme.baseChange b').obj C
  have hC'' : IsTorus C'' := hC.baseChange
  let T' : CommGroupScheme (Spec (CommRingCat.of (FiniteCompletion k w))) :=
    { C'' with comm := hC''.isCommMonObj }
  exact ⟨(Gm.baseChangeIso b').symm, T', (GroupScheme.baseChange b').map c,
    ⟨hC'', hclosed.baseChange b', aux w⟩, fun h => Bool.noConfusion h⟩

end Rational

/-- If the centralizer is represented by a torus, its coefficient points
commute on every affine test algebra. -/
theorem commute_of_regularCentralizer {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {g : G.affinePoints (CommAlgCat.of F F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
    (h : IsSimilitudeCentralizerTorus g t) (A : CommAlgCat (CommRingCat.of F))
    {x y : G.affinePoints A}
    (hx : x ∈ twistedCentralizer (MonoidHom.id _)
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) g))
    (hy : y ∈ twistedCentralizer (MonoidHom.id _)
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) g)) : Commute x y := by
  rw [← h.2.2 A] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let : IsCommMonObj T.toGrp.X := T.comm
  exact (Commute.all a b).map (affinePointsTarget T.toGrp t A)

end Langlands.BaseChange.Unitary
