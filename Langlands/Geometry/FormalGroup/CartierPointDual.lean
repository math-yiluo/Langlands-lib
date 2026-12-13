import Langlands.Geometry.FormalGroup.CartierPointNorms
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineEvaluation
import Langlands.Geometry.FormalGroup.PrimitiveCartierPairingStatement

/-! # The primitive covector on the Cartier dual associated to a normalized point -/

noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

universe u
namespace Langlands.DieudonneCovectors.CartierSeries

open GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

variable {p : ℕ} {k : Type u} [Field k]

local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" T "]" => Dual k A[T]
local notation "P[" T "]" => WithConv (A[T] →ₐ[k] C p k)
local notation "baseCat" => CommRingCat.of k

local instance coordFinite (T : PG) : Module.Finite k A[T] := hopfAlgebra_finite T.G.toGrp
local instance coordCocomm (T : PG) : Coalgebra.IsCocomm k A[T] := affineCoordinates_isCocomm T.G

private theorem point_killed (T : PG) (a : P[T]) : ∃ n : ℕ, a^(p^n) = 1 := by
  obtain ⟨n, hn⟩ := T.killed
  refine ⟨n, ?_⟩
  let B := CommAlgCat.of baseCat (C p k)
  let e := affinePointEquiv T.G B
  apply e.injective
  rw [map_pow, map_one]
  let L : (T.G ⟶ T.G) →+ Additive (CommGroupScheme.affineTest B ⟶ T.G.X) := {
    toFun f := Additive.ofMul (e a ≫ f.toMul.hom.hom)
    map_zero' := congrArg Additive.ofMul (MonObj.comp_one (e a))
    map_add' f g := congrArg Additive.ofMul (GroupScheme.comp_groupHom_add (e a) f g) }
  have he := map_nsmul L (p^n) (𝟙 T.G)
  rw [hn, map_zero] at he
  have h := congrArg Additive.toMul he.symm
  change (e a ≫ 𝟙 T.G.X)^(p^n) = 1 at h
  rwa [Category.comp_id] at h

private def dualCoordinates (T : PG) : CommHopfAlgCat.of baseCat D[T] ⟶ A[T.dual] :=
  (hopfSpec.fullyFaithful.preimage (hopfSpecIso T.dual.G.toGrp).hom).unop

private theorem dualCoordinates_map (T : PG) :
    (hopfSpec baseCat).map (dualCoordinates T).op = (hopfSpecIso T.dual.G.toGrp).hom :=
  hopfSpec.fullyFaithful.map_preimage _

private theorem dualCoordinates_injective (T : PG) : Function.Injective (dualCoordinates T).hom := by
  let g : A[T.dual] ⟶ CommHopfAlgCat.of baseCat D[T] :=
    (hopfSpec.fullyFaithful.preimage (hopfSpecIso T.dual.G.toGrp).inv).unop
  have hg : (hopfSpec baseCat).map g.op = (hopfSpecIso T.dual.G.toGrp).inv :=
    hopfSpec.fullyFaithful.map_preimage _
  have h : dualCoordinates T ≫ g = 𝟙 _ := by
    apply Quiver.Hom.op_inj
    apply hopfSpec.fullyFaithful.map_injective
    rw [op_comp, Functor.map_comp, hg, dualCoordinates_map, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  intro x y he
  have eq (z : D[T]) : g.hom ((dualCoordinates T).hom z) = z := by
    change (dualCoordinates T ≫ g).hom z = z
    rw [h]; rfl
  exact (eq x).symm.trans ((congrArg g.hom he).trans (eq y))

private theorem dualCoordinates_natural {T U : PG} (f : T.G ⟶ U.G) :
    CommHopfAlgCat.ofHom (dualBialgHom (pullback f.toMul).hom) ≫ dualCoordinates U =
      dualCoordinates T ≫ pullback (G := T.dual.G.toGrp) (H := U.dual.G.toGrp) (schemeDualMap f).toMul := by
  apply Quiver.Hom.op_inj
  apply hopfSpec.fullyFaithful.map_injective
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, dualCoordinates_map,
    dualCoordinates_map, pullback_map]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]
attribute [local instance] coordinateCharP charPDual

/-- The covector on the actual Cartier dual determined by a normalized point
with values in the truncated fractional series ring. -/
def dualCovector (T : PG) (a : P[T])
    (ha : ∀ x, coeff (a.ofConv x) 0 = Coalgebra.counit (R := k) x) :
    ofGroupScheme p k T.dual.G :=
  DieudonneCovectors.map p k (dualCoordinates T).hom
    (projectPoint a (projectable_pointSeries a ha (point_killed T a).choose_spec))

theorem dualCovector_mul (T : PG) (a b : P[T]) (ha hb hab) :
    dualCovector T (a*b) hab = dualCovector T a ha + dualCovector T b hb := by
  unfold dualCovector
  rw [← map_add]
  exact congrArg _ (projectPoint_mul a b _ _ _)

theorem dualCovector_one (T : PG) (h) : dualCovector T 1 h = 0 := by
  unfold dualCovector
  rw [projectPoint_one, map_zero]

theorem dualCovector_dilate (T : PG) (a b : P[T]) (ha hb)
    (he : b.ofConv = (dilate p k).comp a.ofConv) :
    dualCovector T b hb = verschiebung p k A[T.dual] (dualCovector T a ha) := by
  unfold dualCovector
  rw [← map_verschiebung]
  exact congrArg _ (projectPoint_dilate a b _ _ he)

theorem dualCovector_frobenius (T : PG) (a b : P[T]) (ha hb)
    (he : ∀ x q, coeff (b.ofConv x) q =
      (coeff (a.ofConv (coordinateVerschiebung p k A[T] x)) q)^p) :
    dualCovector T b hb = frobenius p k A[T.dual] (dualCovector T a ha) := by
  unfold dualCovector
  rw [← map_frobenius]
  exact congrArg _ (projectPoint_frobenius a b _ _ he)

theorem dualCovector_scale (T : PG) (a b : P[T]) (ha hb) (r : ℕ → k)
    (hr : ∀ i, r (i+1)^p = r i) (he : b.ofConv = (scale (Weight.ofRoots p r hr)).comp a.ofConv) :
    dualCovector T b hb = WittVector.teichmuller p (r 0) • dualCovector T a ha := by
  unfold dualCovector
  rw [← map_smul]
  exact congrArg _ (projectPoint_scale a b _ _ r hr he)

theorem eq_one_of_dualCovector_eq_zero {K : Type u} [Field K] [Algebra k K]
    [Algebra k (C p K)] [IsScalarTower k K (C p K)] (T : PG) (a : P[T]) (ha)
    (hz : dualCovector T a ha = 0) (hn : HasTrivialPointNorms a K) : a = 1 := by
  apply eq_one_of_projectPoint_eq_zero a
    (projectable_pointSeries a ha (point_killed T a).choose_spec) _ hn
  apply DieudonneCovectors.map_injective p k _ (dualCoordinates_injective T)
  rw [map_zero]
  exact hz

theorem dualCovector_comp {T U : PG} (f : T.G ⟶ U.G) (a : P[T]) (ha hb) :
    dualCovector U (toConv (a.ofConv.comp (pullback f.toMul).hom.toAlgHom)) hb =
      pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f)
        (dualCovector T a ha) := by
  unfold dualCovector pullbackCovector
  rw [projectPoint_comp a (pullback f.toMul).hom
    (projectable_pointSeries a ha (point_killed T a).choose_spec)]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← DieudonneCovectors.map_comp,
    ← DieudonneCovectors.map_comp]
  exact congrArg (fun g : CommHopfAlgCat.of baseCat D[T] ⟶ A[U.dual] =>
    DieudonneCovectors.map p k g.hom (projectPoint a
      (projectable_pointSeries a ha (point_killed T a).choose_spec)))
    (dualCoordinates_natural (T := T) (U := U) f)

end Langlands.DieudonneCovectors.CartierSeries
