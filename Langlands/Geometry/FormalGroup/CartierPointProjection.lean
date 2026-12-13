import Langlands.Geometry.FormalGroup.CartierPointSeries
import Langlands.Geometry.FormalGroup.CartierSeriesTorsion
import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebung

/-! # Primitive covectors from points of finite bialgebras -/

noncomputable section

open WithConv Coalgebra
open scoped TensorProduct

universe u
namespace Langlands.DieudonneCovectors.CartierSeries

open GroupScheme.Cartier.FiniteDual

variable {p : ℕ} [Fact p.Prime] {k A : Type u} [Field k] [CharP k p]
    [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "D" => Dual k A
local notation "P" => WithConv (A →ₐ[k] C p k)

local instance charPDual : CharP D p := bialgebraCharP p k _

theorem projectable_pointSeries (a : P) (ha : ∀ x, coeff (a.ofConv x) 0 = counit (R := k) x)
    {n : ℕ} (hn : a^(p^n) = 1) : Projectable (pointSeries a.ofConv) := by
  let : IsNoetherianRing D := IsNoetherianRing.of_finite k D
  apply projectable_of_pow_eq_one (n := n)
  · apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [coeff_pointSeries, ha]
    rfl
  change (pointSeriesHom a)^(p^n) = 1
  rw [← map_pow, hn, map_one]

theorem Projectable.project_congr {R : Type*} [CommRing R] [CharP R p]
    {x y : C p R} (hx : Projectable x) (hy : Projectable y) (e : x = y) :
    hx.project = hy.project := by subst y; rfl

variable [PerfectRing k p]

/-- The projection of a group-like point series is primitive. -/
def projectPoint (a : P) (ha : Projectable (pointSeries a.ofConv)) : primitives p k D := by
  refine ⟨ha.project, (mem_primitives_iff p k D).mpr ?_⟩
  let : CharP (D ⊗[k] D) p := bialgebraCharP p k (D ⊗[k] D)
  rw [← ha.project_map, ← ha.project_map, ← ha.project_map, ← Projectable.project_mul]
  exact Projectable.project_congr _ _ (pointSeries_comul a.ofConv)

theorem projectPoint_mul (a b : P) (ha hb hab) :
    projectPoint (a*b) hab = projectPoint a ha + projectPoint b hb := by
  apply Subtype.ext
  change Projectable.project hab = ha.project + hb.project
  rw [← ha.project_mul hb]
  exact Projectable.project_congr _ _ (pointSeries_mul a b)

theorem projectPoint_one (h) : projectPoint (1 : P) h = 0 := by
  apply Subtype.ext
  change Projectable.project h = 0
  rw [← Projectable.project_one p D]
  exact Projectable.project_congr _ _ pointSeries_one

theorem projectPoint_dilate (a b : P) (ha hb)
    (he : b.ofConv = (dilate p k).comp a.ofConv) :
    projectPoint b hb = verschiebung p k D (projectPoint a ha) := by
  apply Subtype.ext
  change Projectable.project hb = WittCovector.Full.verschiebung (k := k) ha.project
  rw [← ha.project_dilate k]
  apply Projectable.project_congr
  apply ext
  intro q
  rw [coeff_dilate]
  split
  · rename_i hq
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [coeff_pointSeries, he, AlgHom.comp_apply, coeff_dilate, ite_eq_left hq, coeff_pointSeries]
  · exact coeff_of_ge _ (le_of_not_gt (by assumption))

theorem projectPoint_frobenius (a b : P) (ha hb)
    (he : ∀ x q, coeff (b.ofConv x) q = (coeff (a.ofConv (coordinateVerschiebung p k A x)) q)^p) :
    projectPoint b hb = frobenius p k D (projectPoint a ha) := by
  apply Subtype.ext
  change Projectable.project hb = WittCovector.Full.frobenius (k := k) ha.project
  rw [← ha.project_frobenius k]
  apply Projectable.project_congr
  apply ext
  intro q
  rw [coeff_map, frobenius_def]
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  rw [coeff_pointSeries, he, ← coeff_pointSeries, coordinateVerschiebung_pairing]
  exact (frobeniusEquiv k p).apply_symm_apply _

theorem projectPoint_scale (a b : P) (ha hb) (r : ℕ → k) (hr : ∀ i, r (i+1)^p = r i)
    (he : b.ofConv = (scale (Weight.ofRoots p r hr)).comp a.ofConv) :
    projectPoint b hb = WittVector.teichmuller p (r 0) • projectPoint a ha := by
  apply Subtype.ext
  change Projectable.project hb = WittVector.teichmuller p (r 0) • ha.project
  rw [← ha.project_scale_roots r hr]
  apply Projectable.project_congr
  apply ext
  intro q
  rw [coeff_scale, he]
  by_cases h : Allowed p q
  · obtain ⟨hq, n, m, hm⟩ := h
    rw [Projectable.rootWeight, Weight.ofRoots_val _ _ hq hm, ← map_pow, ← Algebra.smul_def]
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [coeff_pointSeries, AlgHom.comp_apply, coeff_scale, Weight.ofRoots_val _ _ hq hm]
    change _ = r n ^ m * coeff (pointSeries a.ofConv) q x
    rw [coeff_pointSeries]
  · rw [not_ne_iff.mp (mt (allowed_of_ne (x := pointSeries a.ofConv)) h), mul_zero]
    exact not_ne_iff.mp (mt allowed_of_ne h)

variable {B : Type u} [CommRing B] [Bialgebra k B] [Coalgebra.IsCocomm k B] [Module.Finite k B]

theorem projectPoint_comp (a : WithConv (B →ₐ[k] C p k)) (f : A →ₐc[k] B) (ha hb) :
    projectPoint (toConv (a.ofConv.comp f.toAlgHom)) hb =
      DieudonneCovectors.map p k (dualBialgHom f) (projectPoint a ha) := by
  apply Subtype.ext
  change Projectable.project hb = WittCovector.Full.map (dualBialgHom f).toAlgHom ha.project
  rw [← ha.project_map]
  exact Projectable.project_congr _ _ (pointSeries_comp _ _)

end Langlands.DieudonneCovectors.CartierSeries
