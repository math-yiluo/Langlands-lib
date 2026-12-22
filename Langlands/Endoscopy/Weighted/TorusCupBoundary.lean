import Langlands.Endoscopy.Principal.TorusComplex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Evaluation cup on a two-term torus complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal groupCohomology

variable {Γ U V M : Type*} [Group Γ] [CommGroup U] [CommGroup V] [CommGroup M]
  [MulDistribMulAction Γ M] {X : TorusComplex Γ U V}

/-- A total degree two cocycle on the character complex, evaluated on
points. The arguments to the two characters are transported by `g` and
`g * h`, respectively, before evaluation. -/
structure TorusCupBoundary (X : TorusComplex Γ U V) (M : Type*) [CommGroup M]
    [MulDistribMulAction Γ M] where
  b : Γ → U →* M
  c : Γ → Γ → V →* M
  first : ∀ g h u, b (g * h) u = b g (X.act₀ h u) * g • b h u * c g h (X.d u)
  second : ∀ g h k v, c (g * h) k v * c g h (X.act₁ k v) = g • c h k v * c g (h * k) v

namespace TorusCupBoundary
variable (D : TorusCupBoundary X M) {x : (Γ → U) × V}

/-- The integral dual is on the left of both cup products. -/
def cup (x : (Γ → U) × V) (t : Γ × Γ) : M := D.b t.1 (x.1 t.2) * D.c t.1 t.2 x.2

theorem cup_mul (x y : (Γ → U) × V) : D.cup (x * y) = D.cup x * D.cup y := by
  funext t
  simp only [cup, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem cup_cycle (hx : X.IsCycle x) : IsMulCocycle₂ (D.cup x) := by
  intro g h k
  have he : D.c g h (X.d (x.1 k)) * D.c g h x.2 = D.c g h (X.act₁ k x.2) := by
    rw [hx.2.2, ← map_mul, inv_mul_cancel_comm]
  simp only [cup, D.first g h (x.1 k), hx.2.1 h k, smul_mul', map_mul (D.b g)]
  calc
    _ = (g • D.b h (x.1 k) * D.b g (x.1 h) * D.b g (X.act₀ h (x.1 k))) *
        (D.c (g * h) k x.2 * (D.c g h (X.d (x.1 k)) * D.c g h x.2)) := by ac_rfl
    _ = _ := by rw [he, D.second]; ac_rfl

theorem cup_boundary (a : U) : IsMulCoboundary₂ (D.cup (X.boundary a)) := by
  refine ⟨fun g => (D.b g a)⁻¹, fun g h => ?_⟩
  change g • (D.b h a)⁻¹ / (D.b (g * h) a)⁻¹ * (D.b g a)⁻¹ =
    D.b g (a⁻¹ * X.act₀ h a) * D.c g h (X.d a)
  rw [D.first, smul_inv', div_inv_eq_mul, map_mul, map_inv]
  rw [mul_right_comm (D.b g (X.act₀ h a)), mul_comm _ (g • D.b h a),
    inv_mul_cancel_left]
  ac_rfl

/-- Changing logarithmic lifts by integral characters `m` and `l`.
As for `b`, the argument of `l g` is transported by `g`. -/
structure Change (D' : TorusCupBoundary X M) where
  m : U →* M
  l : Γ → V →* M
  first : ∀ g u, D'.b g u / D.b g u = g • m u / m (X.act₀ g u) / l g (X.d u)
  second : ∀ g h v, D'.c g h v / D.c g h v = g • l h v / l (g * h) v * l g (X.act₁ h v)

variable {D} {D' : TorusCupBoundary X M}

theorem Change.cup_div (e : D.Change D') (hx : X.IsCycle x) :
    IsMulCoboundary₂ (D'.cup x / D.cup x) := by
  refine ⟨fun g => e.m (x.1 g) * e.l g x.2, fun g h => ?_⟩
  rw [Pi.div_apply, cup, cup, mul_div_mul_comm, e.first, e.second]
  simp only [hx.2.2, hx.2.1, map_mul, map_inv, smul_mul', div_eq_mul_inv, mul_inv, inv_inv]
  calc
    _ = (e.m (x.1 g))⁻¹ * e.m (x.1 g) * (g • e.m (x.1 h) * (e.m (X.act₀ g (x.1 h)))⁻¹ *
        (g • e.l h x.2 * (e.l (g * h) x.2)⁻¹) * e.l g x.2) := by ac_rfl
    _ = (e.l g (X.act₁ h x.2))⁻¹ * e.l g (X.act₁ h x.2) * (g • e.m (x.1 h) *
        (e.m (X.act₀ g (x.1 h)))⁻¹ * (g • e.l h x.2 * (e.l (g * h) x.2)⁻¹) * e.l g x.2) := by
      rw [inv_mul_cancel, inv_mul_cancel]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

section Class
variable {G N : Type} [Group G] [CommGroup N] [MulDistribMulAction G N]
  {C : TorusComplex G U V} (B : TorusCupBoundary C N) {y : (G → U) × V}

/-- The class of the evaluated two-cocycle. -/
def value (hy : C.IsCycle y) : H2 (Rep.ofMulDistribMulAction G N) :=
  H2π _ (cocyclesOfIsMulCocycle₂ (B.cup_cycle hy))

theorem value_eq {B' : TorusCupBoundary C N} {y' : (G → U) × V}
    (hy : C.IsCycle y) (hy' : C.IsCycle y') (h : IsMulCoboundary₂ (B.cup y / B'.cup y')) :
    B.value hy = B'.value hy' := by
  exact (H2π_eq_iff _ _).mpr (coboundariesOfIsMulCoboundary₂ h).property

theorem value_change (hy : C.IsCycle y) (a : U) (hy' : C.IsCycle (y * C.boundary a)) :
    B.value hy' = B.value hy := by
  apply B.value_eq hy' hy
  rw [cup_mul, mul_div_cancel_left]
  exact B.cup_boundary a

theorem Change.value_eq {B B' : TorusCupBoundary C N} (e : B.Change B') (hy : C.IsCycle y) :
    B'.value hy = B.value hy := B'.value_eq hy hy (e.cup_div hy)

end Class
end TorusCupBoundary
end Langlands.Endoscopy.Weighted
