import Langlands.Geometry.FormalGroup.CartierSeriesTranspose
import Langlands.Geometry.FormalGroup.CartierPairingBidual

/-! # The two projections of a pair of Cartier points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierSeries
open WittCovector Diagonal GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]

/-- The universal norm condition on a Cartier series point, using convolution. -/
def PointNormOne {A : Type u} [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A]
    (a : WithConv (A →ₐ[k] C p k)) : Prop :=
  ∀ (d : ℕ) (r : Fin d → ℕ → k) (hr : ∀ t i, (r t (i+1))^p = r t i),
    (∀ i, (∑ t, WittVector.teichmuller p (r t i)) = 0) →
    ∏ t, toConv ((scale (Weight.ofRoots p (r t) (hr t))).comp a.ofConv) = 1

theorem PointNormOne.series {A : Type u} [CommRing A] [Bialgebra k A]
    [Coalgebra.IsCocomm k A] [Module.Finite k A] {a : WithConv (A →ₐ[k] C p k)}
    (ha : PointNormOne a) (f : Dual k A →ₐ[k] C p k) :
    NormOne k (map p f.toRingHom (pointSeries a.ofConv)) := by
  intro d r hr hz
  let w (t : Fin d) := Weight.ofRoots p (r t) (hr t)
  let v (t : Fin d) := toConv ((scale (w t)).comp a.ofConv)
  have he (t : Fin d) : scale (Weight.extend k (C p k) (w t)) (map p f.toRingHom (pointSeries a.ofConv)) =
      map p f.toRingHom (pointSeriesHom (v t)) := by
    apply ext
    intro q
    have hl : coeff (pointSeriesHom (v t)) q = (w t).val q • coeff (pointSeries a.ofConv) q := by
      apply WithConv.ext
      apply LinearMap.ext
      intro x
      change coeff (pointSeries ((scale (w t)).comp a.ofConv)) q x =
        (w t).val q * coeff (pointSeries a.ofConv) q x
      rw [coeff_pointSeries, coeff_pointSeries, AlgHom.comp_apply, coeff_scale]
    rw [coeff_scale, coeff_map, coeff_map, hl]
    change algebraMap k (C p k) _ * f _ = f _
    rw [map_smul, Algebra.smul_def]
  change ∏ t, scale (Weight.extend k (C p k) (w t)) _ = _
  simp_rw [he]
  rw [← map_prod, ← map_prod, show ∏ t, v t = 1 from ha d r hr hz, map_one, map_one]

variable [CharP k p] [PerfectRing k p] [IsAlgClosed k]

private theorem transpose_coeff {x y : C p (C p k)} (hx : NormOne k x)
    (px : Projectable x) (py : Projectable y)
    (hc : ∀ q t, coeff (coeff y q) t = coeff (coeff x t) q)
    {a b : ℕ → ℕ → k} {n : ℕ} (ha : InSquare a n) (hb : InSquare b n)
    (ex : Expands p a px.project) (ey : Expands p b py.project) : b = flip a := by
  have he : x = nest p k (squareProduct p k a n) := by
    apply hx.eq_of_project_eq (squareProduct_normOne p k a n) px (squareProduct_projectable p k a n)
    rw [project_squareProduct, ex.eq_squareSum p ha]
  have he' : y = nest p k (squareProduct p k (flip a) n) := by
    rw [← nest_swap_squareProduct]
    apply ext
    intro q
    apply ext
    intro t
    rw [hc, coeff_nest_swap, he]
  apply squareSum_injective p hb (fun i j h => ha j i h.symm)
  rw [← ey.eq_squareSum p hb, ← project_squareProduct]
  exact py.project_congr _ he'

open private dualCoordinates point_killed from Langlands.Geometry.FormalGroup.CartierPointDual
open private dualCoordIso bidualCoordinates from Langlands.Geometry.FormalGroup.CartierPairingBidual
attribute [local instance] coordinateCharP coordCocomm coordFinite charPDual

local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))

variable (T : FinitePGroupScheme p k) (a : WithConv (A[T] →ₐ[k] C p k))
  (b : WithConv (A[T.dual] →ₐ[k] C p k))

private def pairLeft : Dual k A[T] →ₐ[k] C p k :=
  b.ofConv.comp (dualCoordinates T).hom.toAlgHom

private def pairRight : Dual k A[T.dual] →ₐ[k] C p k :=
  (a.ofConv.comp (bidualCoordinates p k T).toAlgHom).comp (dualCoordinates T.dual).hom.toAlgHom

omit [IsAlgClosed k] [CharP k p] [PerfectRing k p] [Fact p.Prime] in
private theorem coord_eq : dualCoordinates T = (dualCoordIso p k T).hom := by rfl

omit [Fact p.Prime] [IsAlgClosed k] [CharP k p] [PerfectRing k p] in
private theorem pair_eval (f : Dual k A[T]) (g : Dual k A[T.dual]) :
    f ((bidualCoordinates p k T) ((dualCoordinates T.dual).hom g)) = g ((dualCoordinates T).hom f) := by
  have hi : (dualCoordIso p k T.dual).inv.hom ((dualCoordinates T.dual).hom g) = g := by
    rw [coord_eq]
    change ((dualCoordIso p k T.dual).hom ≫ (dualCoordIso p k T.dual).inv).hom g = g
    rw [Iso.hom_inv_id]
    rfl
  let z := dualBialgHom (dualCoordIso p k T).hom.hom ((dualCoordIso p k T.dual).inv.hom
    ((dualCoordinates T.dual).hom g))
  change f ((bidualEquiv k A[T]).symm z) = _
  rw [← bidualEquiv_apply, BialgEquiv.apply_symm_apply]
  unfold z
  rw [hi, dualBialgHom_apply]
  rw [coord_eq]

omit [IsAlgClosed k] [CharP k p] [PerfectRing k p] in
private theorem pair_coeff (q t : ℚ) :
    coeff (coeff (map p (pairRight T a).toRingHom (pointSeries b.ofConv)) q) t =
      coeff (coeff (map p (pairLeft T b).toRingHom (pointSeries a.ofConv)) t) q := by
  rw [coeff_map, coeff_map]
  simp only [pairRight, pairLeft, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply]
  rw [← coeff_pointSeries, ← coeff_pointSeries b.ofConv]
  exact pair_eval T (coeff (pointSeries a.ofConv) t) (coeff (pointSeries b.ofConv) q)

variable (ha : ∀ x, coeff (a.ofConv x) 0 = Coalgebra.counit (R := k) x)
  (hb : ∀ x, coeff (b.ofConv x) 0 = Coalgebra.counit (R := k) x)

/-- Evaluate each projected covector at the opposite point, using primitive
biduality for the projection on the double dual. Finite expansions transpose. -/
theorem point_transpose (hn : PointNormOne a) {f g : ℕ → ℕ → k} {n : ℕ}
    (hf : InSquare f n) (hg : InSquare g n)
    (ef : Expands p f (Full.map b.ofConv (dualCovector T a ha).val))
    (eg : Expands p g (Full.map a.ofConv
      (CartierDual.primitiveBidual p k T (dualCovector T.dual b hb)).val)) : g = flip f := by
  have pa := projectable_pointSeries a ha (point_killed T a).choose_spec
  have pb := projectable_pointSeries b hb (point_killed T.dual b).choose_spec
  refine transpose_coeff (hn.series (pairLeft T b)) (pa.map (pairLeft T b).toRingHom)
    (pb.map (pairRight T a).toRingHom) (pair_coeff T a b) hf hg ?_ ?_
  · rw [pa.project_map (pairLeft T b)]
    exact ef
  · rw [pb.project_map (pairRight T a)]
    rw [pairRight, Full.map_comp, LinearMap.comp_apply, Full.map_comp, LinearMap.comp_apply]
    unfold CartierDual.primitiveBidual dualCovector at eg
    rw [DieudonneCovectors.map_val, DieudonneCovectors.map_val] at eg
    exact eg

end Langlands.DieudonneCovectors.CartierSeries
