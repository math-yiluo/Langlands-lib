import Langlands.Endoscopy.Weighted.DegreeFibreMass
import Langlands.Endoscopy.Weighted.ChamberTwistMass
import Langlands.Endoscopy.Weighted.TruncatedTwistLabels

/-! # Chamber hit masses from the untruncated twisted quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting Langlands.Ngo.Nonstandard
open Langlands.GroupoidCardinality GMFamily DegreeFibre
open scoped Classical Pointwise
universe u w x t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,t,x} V} (A : B.ChamberCells R)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) {S : Type*} [AddCommGroup S]
  (i : B.C → S) (ξ : ↥(V ⊓ Lᗮ))

/-- A class and a cell before imposing any height condition. -/
abbrev CellIndex := Σ c, A.I c

/-- The height of an object gives a hit in its cell. -/
def HitAdmissible (z : A.CellIndex) (g : Γ) : Prop :=
  g +ᵥ ξ ∈ B.faceBody R L Q z.1 (A.sample z.1 z.2)

/-- Class, cell and height determine the twist and the complete hit. -/
def hitEquiv : {z : A.CellIndex × Γ // A.HitAdmissible L Q Γ ξ z.1 z.2} ≃
    Σ l, A.Index L Q Γ i ξ l where
  toFun z := ⟨-i z.val.1.1, ⟨z.val.1.1,(neg_neg _).symm⟩,z.val.1.2,z.val.2,z.property⟩
  invFun z := ⟨(⟨z.2.1.val,z.2.2.1⟩,z.2.2.2.val),z.2.2.2.property⟩
  left_inv z := rfl
  right_inv := by
    rintro ⟨l,⟨c,hc⟩,j,g,hg⟩
    have hl : l = -i c := by rw [hc, neg_neg]
    subst l
    rfl

/-- The test on based cells can be checked on an actual point of the cell. -/
theorem based_hit_iff (H : A.UnitCoeffLabels) (P : parabolics R V)
    (z : A.CellIndex) (g : Γ) (x : B.X z.1) (hx : x ∈ A.region z.1 z.2)
    (Y : parabolics R V → ↥(V ⊓ Lᗮ)) (hp : Y P = g.val)
    (hy : ∀ U, Y U - Y P = (V ⊓ Lᗮ).orthogonalProjectionOnto
      (B.H z.1 x U.val - B.H z.1 x P.val).val) :
    (A.based P).HitAdmissible L Q Γ ξ z g ↔
      ξ ∈ convexHull ℝ (Set.range fun U : {U : parabolics R V // Q ⊆ U.val} => -Y U.val) := by
  obtain ⟨a⟩ := H.nonempty z.1 z.2
  exact H.survives_hull P L Q Γ ξ ⟨z.1,z.2,a⟩ g x hx Y hp hy

open scoped CategoryTheory.MonObj
variable {Y M : Type*} [Group Y] [MulAction Y M] {σ : Y ≃* Y} {τ : M ≃ M}
    (ha : ∀ p m, τ (p • m) = σ p • τ m)
    (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (idx : TwistAverage.Classes k G ≃* Multiplicative S)
    {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (a : SchemeAction G.toGrp Z)
    (inc : geometricPoints k G →* Y) (d : Y →* Multiplicative Γ)
    (j : RingPoint k Z (AlgebraicClosure k) → M) (t₀ : M → Γ)
    (hr : letI := geometricAction k G a
          Restriction inc d j t₀)
    (hj : ∀ x, j (pointFrobenius k Z x) = τ (j x))
    (hi : ∀ g, inc (geometricFrobeniusOnPoints k G.toGrp g) = σ (inc g))
    (ht : ∀ m, t₀ (τ m) = t₀ m)
    (p : Weight (TwistedGroupoid σ τ ha) A.CellIndex)

/-- The invariant cell index of an untruncated twisted object. -/
abbrev cellAt (z : TwistedPoint σ τ ha) := p.val (ActionCategory.objEquiv Y _ z)

private theorem weight_ext {C I : Type*} [Category C] {f g : Weight C I}
    (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- Given the mass of each untruncated cell, restriction by degree produces
all of the hit masses, one for each admissible height in that cell. -/
def hitLabelling (b : ℂ) (q r : ℕ)
    (hc : ∀ z : TwistedPoint σ τ ha, z.point ∈ Set.range j ↔
      A.HitAdmissible L Q Γ ξ (A.cellAt ha p z) (t₀ z.point))
    (hidx : ∀ (z : TwistedPoint σ τ ha) (g : geometricPoints k G), inc g = z.twist →
      (idx (Langlands.GroupTheory.twistClass (geometricFrobeniusOnPoints k G.toGrp) g)).toAdd =
        -i (A.cellAt ha p z).1)
    (hf : ∀ z, IsFinite (PointFibres.fibre p z).FullSubcategory)
    (hm : ∀ z, (neutralOrder k G k : ℂ) * stableCard (hf z) = b * (q : ℂ)^r * A.mass z.1 z.2) :
    TwistAverage.HitLabelling k G idx a A L Q Γ i ξ b q r := by
  let := geometricAction k G a
  have h := hr.twisted ha (geometricAction_frobenius k G a) hj hi
  let R₀ := A.HitAdmissible L Q Γ ξ
  let e := A.hitEquiv L Q Γ i ξ
  have cut : ∀ z, z ∈ Set.range (hr.extend ha (geometricAction_frobenius k G a) hj) ↔
      R₀ (A.cellAt ha p z) (t₀ z.point) :=
    fun z => (hr.mem_extend ha (geometricAction_frobenius k G a) hj ht z).trans (hc z)
  refine ⟨h.levels p R₀ cut e, ?_, ?_⟩
  · apply weight_ext
    intro x
    exact (hidx (hr.extend ha (geometricAction_frobenius k G a) hj x.back) x.back.twist rfl).symm
  · suffices ∀ z : Σ l, A.Index L Q Γ i ξ l,
        TwistAverage.labelledMass k G a (h.levels p R₀ cut e) z =
          b * (q : ℂ)^r * A.mass z.2.1.val z.2.2.1 from fun l z => this ⟨l,z⟩
    intro z
    obtain ⟨u,rfl⟩ := e.surjective z
    rw [TwistAverage.labelledMass, h.level_mass p R₀ cut e u _ (hf u.val.1)]
    exact hm u.val.1

end Langlands.Endoscopy.Weighted.HeightBlock.ChamberCells
