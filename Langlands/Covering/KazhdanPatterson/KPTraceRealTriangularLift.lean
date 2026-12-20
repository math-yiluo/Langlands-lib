import Langlands.Global.RankinSelberg.RealLocalIwasawaHaar
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! # Positive triangular coordinates in a real cover -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Topology

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
local notation "GL" => Langlands.GeneralLinear m ℝ
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "P" => ((A) × N)

/-- A lift of the positive triangular subgroup, parametrized in diagonal-first order. -/
structure RealTriangularLift (m : ℕ) (G : Type*) [Group G] [TopologicalSpace G] where
  proj : G →* Langlands.GeneralLinear m ℝ
  continuous_proj : Continuous proj
  lift : ((Fin m → ℝ) × upperUnipotent m ℝ) → G
  continuous_lift : Continuous lift
  lift_one : lift (0, 1) = 1
  proj_lift : ∀ x, proj (lift x) = torus x.1 * x.2.val
  lift_mul : ∀ x y, lift x * lift y = lift (x.1 + y.1, conjTorus (-y.1) x.2 * y.2)

namespace RealTriangularLift

/-- Left translation on the diagonal and upper coordinates. -/
def shift (x y : P) : P := (x.1 + y.1, conjTorus (-y.1) x.2 * y.2)

theorem continuous_shift (x : P) : Continuous (shift x) := by
  refine (continuous_const.add continuous_fst).prodMk ((?_ : Continuous
    (fun y : P => conjTorus (-y.1) x.2)).mul continuous_snd)
  exact (continuous_conjTorus x.2).comp continuous_fst.neg

private theorem shift_one (x : P) : shift x (0,1) = x := by
  apply Prod.ext
  · exact add_zero _
  · apply Subtype.ext
    change torus (-0) * x.2.val * torus (- -0) * 1 = x.2.val
    simp only [neg_zero, torus_zero, one_mul, mul_one]

private theorem shift_proj (x y : P) :
    (torus x.1 * x.2.val) * (torus y.1 * y.2.val) =
      torus (shift x y).1 * (shift x y).2.val := by
  change _ = torus (x.1 + y.1) * (torus (-y.1) * x.2.val * torus (- -y.1) * y.2.val)
  rw [torus_add, neg_neg, torus_neg]
  group

/-- The triangular coordinates admit a multiplicative lift through a covering homomorphism. -/
theorem exists_of_covering [IsTopologicalGroup G] (π : G →* GL) (hp : IsCoveringMap π) :
    ∃ D : RealTriangularLift m G, D.proj = π := by
  let e := (Homeomorph.refl (Fin m → ℝ)).prodCongr (upperEntryCoordinates m (K := ℝ))
  let f : C(P, GL) := ⟨fun x => torus x.1 * x.2.val,
    (continuous_torus.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)⟩
  have he : π 1 = (f.comp ⟨e.symm, e.symm.continuous⟩) (e (0, 1)) := by
    change π 1 = f (e.symm (e (0, 1)))
    rw [e.symm_apply_apply, map_one]
    change 1 = torus (0 : A) * 1
    rw [torus_zero, mul_one]
  obtain ⟨g, ⟨hg, hπ⟩, _⟩ := hp.existsUnique_continuousMap_lifts _ _ _ he
  let l := g ∘ e
  have hl : Continuous l := g.continuous.comp e.continuous
  have h1 : l (0, 1) = 1 := hg
  have hproj (x : P) : π (l x) = torus x.1 * x.2.val := by
    change π (g (e x)) = f x
    exact (congrFun hπ (e x)).trans (congrArg f (e.symm_apply_apply x))
  refine ⟨⟨π, hp.continuous, l, hl, h1, hproj, ?_⟩, rfl⟩
  intro x y
  let : ContractibleSpace P := e.contractibleSpace
  have h := hp.eq_of_comp_eq (continuous_const.mul hl : Continuous (fun z => l x * l z))
    (hl.comp (continuous_shift x)) (by
      funext z
      change π (l x * l z) = π (l (shift x z))
      rw [map_mul, hproj, hproj, hproj, shift_proj]) (0, 1) (by
        change l x * l (0, 1) = l (shift x (0, 1))
        rw [h1, mul_one, shift_one])
  exact congrFun h y

/-- The triangular coordinates on the base, ignoring the right orthogonal factor. -/
def coordinates (g : GL) : P := (alpha g, conjTorus (-alpha g) (npart g))

theorem continuous_coordinates : Continuous (coordinates (m := m)) := by
  refine continuous_alpha.prodMk (Continuous.subtype_mk ?_ _)
  change Continuous (fun g : GL => torus (-alpha g) * (npart g).val * torus (- -alpha g))
  exact ((continuous_torus.comp continuous_alpha.neg).mul
    (continuous_subtype_val.comp continuous_npart)).mul (continuous_torus.comp continuous_alpha.neg.neg)

theorem coordinates_apply (x : P) (k : unitaryCompact ℝ m) :
    coordinates (torus x.1 * x.2.val * k.val) = x := by
  have he : torus x.1 * x.2.val = (conjTorus x.1 x.2).val * torus x.1 := by
    change _ = torus x.1 * x.2.val * torus (-x.1) * torus x.1
    rw [torus_neg, inv_mul_cancel_right]
  rw [he, coordinates, alpha_iwasawa, npart_iwasawa]
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change torus (-x.1) * (torus x.1 * x.2.val * torus (-x.1)) * torus (- -x.1) = x.2.val
  rw [neg_neg, torus_neg]
  group

variable (D : RealTriangularLift m G)

theorem lift_kpart (g : G) :
    D.proj (D.lift (coordinates (D.proj g))) * (kpart (D.proj g)).val = D.proj g := by
  rw [D.proj_lift]
  generalize D.proj g = x
  change torus (alpha x) * (torus (-alpha x) * (npart x).val * torus (- -alpha x)) * _ = x
  rw [neg_neg, torus_neg, ← mul_assoc, mul_inv_cancel_left, npart_mul_torus_mul_kpart]

theorem coordinates_lift (x : P) : coordinates (D.proj (D.lift x)) = x := by
  rw [D.proj_lift]
  simpa only [OneMemClass.coe_one, mul_one] using coordinates_apply x 1

theorem isClosedEmbedding_lift [T2Space G] : IsClosedEmbedding D.lift :=
  Function.LeftInverse.isClosedEmbedding (f := coordinates ∘ D.proj) D.coordinates_lift
    (continuous_coordinates.comp D.continuous_proj) D.continuous_lift

theorem inv_mul_lift (t s : A) (u v : N) :
    (D.lift (s, v))⁻¹ * D.lift (t, u) = D.lift (t-s, (conjTorus (-(t-s)) v)⁻¹ * u) := by
  rw [inv_mul_eq_iff_eq_mul, D.lift_mul]
  simp only [add_sub_cancel, mul_inv_cancel_left]

end RealTriangularLift
end Langlands.KazhdanPatterson
