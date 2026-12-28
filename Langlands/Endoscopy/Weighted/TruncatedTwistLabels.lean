import Langlands.Endoscopy.Weighted.DegreeFibreDecomposition
import Langlands.Endoscopy.Weighted.GlobalTwistFibres

/-! # From the untruncated quotient to based chamber tags -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open GMFamily DegreeFibre
open scoped Classical Pointwise
universe u v w x y t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

namespace HeightBlock.ChamberCells.UnitCoeffLabels
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} {A : B.ChamberCells R}
  (H : A.UnitCoeffLabels) (P : parabolics R V) (L : Submodule ℝ E) (Q : Finset E)
  (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) {S : Type*} [AddCommGroup S]
  (i : B.C → S) (ξ : ↥(V ⊓ Lᗮ))

/-- All classes, cells and compact orbit labels, before imposing the truncation. -/
abbrev Orbits := Σ c, Σ j, H.X c j

/-- The translate attached to a label satisfies the based truncation condition. -/
def Survives (z : H.Orbits) (γ : Γ) : Prop :=
  γ +ᵥ ξ ∈ (B.based P).faceBody R L Q z.1 (A.sample z.1 z.2.1)

/-- An actual point in the cell can be used for the test. -/
theorem survives_iff (z : H.Orbits) (γ : Γ) (x : B.X z.1) (hx : x ∈ A.region z.1 z.2.1) :
    H.Survives P L Q Γ ξ z γ ↔ γ +ᵥ ξ ∈ (B.based P).faceBody R L Q z.1 x := by
  have he : (B.based P).H z.1 x = (B.based P).H z.1 (A.sample z.1 z.2.1) := by
    funext U
    by_cases hu : U ∈ parabolics R V
    · simp only [HeightBlock.based, hu, ite_true]
      exact A.differences _ _ _ hx ⟨U,hu⟩ P
    · simp [HeightBlock.based, hu]
  unfold Survives faceBody
  rw [he]

/-- Test the convex hull of actual negative heights. Their common shift is the
integral height, and only the differences need to agree with a point in the cell. -/
theorem survives_hull (z : H.Orbits) (γ : Γ) (x : B.X z.1) (hx : x ∈ A.region z.1 z.2.1)
    (Y : parabolics R V → ↥(V ⊓ Lᗮ)) (hp : Y P = γ.val)
    (hy : ∀ U, Y U - Y P = (V ⊓ Lᗮ).orthogonalProjectionOnto
      (B.H z.1 x U.val - B.H z.1 x P.val).val) :
    H.Survives P L Q Γ ξ z γ ↔
      ξ ∈ convexHull ℝ (Set.range fun U : {U : parabolics R V // Q ⊆ U.val} => -Y U.val) := by
  let K := Set.range fun U : {U : parabolics R V // Q ⊆ U.val} => -Y U.val
  have he : (B.based P).faceBody R L Q z.1 x = γ.val +ᵥ convexHull ℝ K := by
    unfold faceBody
    rw [← convexHull_vadd]
    apply congrArg (convexHull ℝ)
    change _ = (γ.val + ·) '' K
    unfold K
    rw [← Set.range_comp']
    apply congrArg Set.range
    funext U
    simp only [HeightBlock.based, U.val.property, ite_true, Pi.neg_apply, Submodule.coe_neg, map_neg]
    rw [← hy, hp, neg_sub, sub_eq_add_neg]
  rw [H.survives_iff P L Q Γ ξ z γ x hx, he]
  change γ.val + ξ ∈ (γ.val + ·) '' convexHull ℝ K ↔ _
  exact ⟨fun ⟨_,ha,hb⟩ => add_left_cancel hb ▸ ha, fun h => ⟨_,h,rfl⟩⟩

/-- Reorder a surviving compact label and its height by twist, then by cell and hit. -/
def tagEquiv : {z : H.Orbits × Γ // H.Survives P L Q Γ ξ z.1 z.2} ≃
    Σ l, TwistAverage.tags H P L Q Γ i ξ l where
  toFun z := ⟨-i z.val.1.1, ⟨⟨z.val.1.1,(neg_neg _).symm⟩, z.val.1.2.1, z.val.2,z.property⟩,
    z.val.1.2.2⟩
  invFun z := ⟨(⟨z.2.1.1.val, z.2.1.2.1, z.2.2⟩,z.2.1.2.2.val),z.2.1.2.2.property⟩
  left_inv z := rfl
  right_inv := by
    rintro ⟨l, ⟨⟨c,hc⟩,j,g,hg⟩,x⟩
    have hl : l = -i c := by rw [hc, neg_neg]
    subst l
    rfl

open scoped CategoryTheory.MonObj
variable {Y M : Type*} [Group Y] [MulAction Y M] {σ : Y ≃* Y} {τ : M ≃ M}
    (ha : ∀ p m, τ (p • m) = σ p • τ m)
    (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    (idx : TwistAverage.Classes k G ≃* Multiplicative S)
    {Z : Over (Spec (.of k))} (a : SchemeAction G.toGrp Z)
    (inc : geometricPoints k G →* Y) (d : Y →* Multiplicative Γ)
    (j : RingPoint k Z (AlgebraicClosure k) → M) (t₀ : M → Γ)
    (hr : letI := geometricAction k G a
          Restriction inc d j t₀)
    (hj : ∀ x, j (pointFrobenius k Z x) = τ (j x))
    (hi : ∀ g, inc (geometricFrobeniusOnPoints k G.toGrp g) = σ (inc g))
    (ht : ∀ m, t₀ (τ m) = t₀ m)
    {D : Type y} [Category.{v} D] (e : TwistedGroupoid σ τ ha ≌ Discrete H.Orbits × D)

include hr hj hi ht in
/-- The integral height converts the original quotient to the full twist groupoid
with precisely the labels used for based point counts. -/
theorem decomposes
    (hc : ∀ z : TwistedPoint σ τ ha, z.point ∈ Set.range j ↔
      H.Survives P L Q Γ ξ (label e z) (t₀ z.point))
    (hidx : ∀ (z : TwistedPoint σ τ ha) (p : geometricPoints k G), inc p = z.twist →
      (idx (Langlands.GroupTheory.twistClass (geometricFrobeniusOnPoints k G.toGrp) p)).toAdd =
        -i (label e z).1) :
    TwistAverage.Decomposes k G idx a (TwistAverage.tags H P L Q Γ i ξ) D := by
  let := geometricAction k G a
  obtain ⟨F,hF⟩ := hr.twisted_equivalence (H.Survives P L Q Γ ξ) ha
    (geometricAction_frobenius k G a) hj hi ht e hc
  let u := H.tagEquiv P L Q Γ i ξ
  refine ⟨F.trans ((Discrete.equivalence u).prod CategoryTheory.Equivalence.refl), ?_⟩
  intro c
  let z := hr.extend ha (geometricAction_frobenius k G a) hj c.back
  have hz := hidx z c.back.twist rfl
  have hu : (u (label F c.back)).1 = -i (label e z).1 := by
    change -i (label F c.back).val.1.1 = _
    rw [hF]
  exact hz.trans hu.symm

end HeightBlock.ChamberCells.UnitCoeffLabels
end Langlands.Endoscopy.Weighted
