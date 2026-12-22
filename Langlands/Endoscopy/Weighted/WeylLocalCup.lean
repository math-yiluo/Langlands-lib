import Langlands.Endoscopy.Weighted.WeylReflectionLift

/-! # The local reflection lift from norms of geometric points -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open groupCohomology Principal

variable {H U V M : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] {X : TorusComplex H U V} {s : H}

theorem LocalLift.change {f f' : H × H → M} {a : M} (h : LocalLift f' s a)
    (hs : s * s = 1) (hm : ∀ t : M, s • t = t) (he : IsMulCoboundary₂ (f' / f)) :
    ∃ b, LocalLift f s b := by
  obtain ⟨u, hu⟩ := he
  have F (g k : H) : f' (g, k) = g • u k / u (g * k) * u g * f (g, k) :=
    (div_eq_iff_eq_mul.mp (hu g k).symm)
  refine ⟨a * u s, ?_, ?_⟩
  · have e := h.1
    rw [F, F 1 1, one_smul, one_mul, div_self', one_mul, hm, hs] at e
    calc
      _ = (a * a * (u s / u 1 * u s * f (s, s))) * u 1 := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div]
        abel
      _ = _ := by rw [e, mul_inv, inv_mul_cancel_comm]
  · intro g hg
    have e := h.2 g hg
    rw [F, F s g, hg, hm] at e
    rw [smul_mul']
    apply mul_right_cancel (b := u g / u (s * g))
    calc
      _ = g • a * (g • u s / u (s * g) * u g * f (g, s)) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := by rw [e]; ac_rfl

/-- Pointwise norm data on the centralizer. No compatibility between the
lifts of two different elements `g` is required. -/
structure ReflectionNorm (X : TorusComplex H U V) (s : H) (x : (H → U) × V) where
  v : V
  point : x.2 = v * X.act₁ s v
  at_s : x.1 s = 1
  lift : ∀ g, g * s = s * g → ∃ u, x.1 g = u * X.act₀ s u ∧ X.d u = X.act₁ g v / v

namespace ReflectionNorm
variable (B : TorusCupBoundary X M)

/-- The unnormalized period on the square of a reflection. -/
def period (s : H) : V →* M := B.c s s * B.c 1 1

private theorem c_one_right (g : H) (v : V) : B.c g 1 v = g • B.c 1 1 v := by
  have h := B.second g 1 1 v
  rw [mul_one, one_mul, map_one, MulAut.one_apply] at h
  exact mul_right_cancel h

private theorem c_one_left (g : H) (v : V) : B.c 1 g v = B.c 1 1 (X.act₁ g v) := by
  have h := B.second 1 1 g v
  rw [one_mul, one_mul, one_smul] at h
  exact (mul_left_cancel h).symm

variable (hs : s * s = 1) (hm : ∀ t : M, s • t = t)
include hs hm

theorem period_fixed (v : V) : period B s (X.act₁ s v) = period B s v := by
  have h := B.second s s s v
  rw [hs, c_one_left, c_one_right B s, hm, hm, mul_comm] at h
  exact h

theorem period_d (u : U) : B.b s (u * X.act₀ s u) = (period B s (X.d u))⁻¹ := by
  have h := B.first s s u
  have h' := B.first 1 1 u
  rw [hs, hm, mul_comm (B.b s _), ← map_mul] at h
  rw [one_mul, map_one, MulAut.one_apply, one_smul, mul_assoc] at h'
  have he : B.b 1 u * B.c 1 1 (X.d u) = 1 := by
    exact mul_left_cancel (h'.symm.trans (mul_one _).symm)
  rw [h, mul_assoc] at he
  exact eq_inv_of_mul_eq_one_left he

theorem quotient (g : H) (hg : g * s = s * g) (v : V) :
    B.c g s (v * X.act₁ s v) / B.c s g (v * X.act₁ s v) =
      g • period B s v / period B s (X.act₁ g v) := by
  have h₁ := B.second g s s v
  have h₂ := B.second s g s v
  have h₃ := B.second s s g v
  rw [hg, hs, c_one_right] at h₁
  rw [hg, hm] at h₂
  rw [hs, c_one_left, hm, mul_comm] at h₃
  rw [map_mul, map_mul, div_eq_div_iff_mul_eq_mul]
  change _ * (B.c s s (X.act₁ g v) * B.c 1 1 (X.act₁ g v)) =
    g • (B.c s s v * B.c 1 1 v) * _
  rw [h₃, smul_mul', ← h₁]
  calc
    _ = B.c g s (X.act₁ s v) * B.c s g v * (B.c g s v * B.c s (s * g) v) := by
      simp only [mul_left_comm, mul_comm]
    _ = _ := by rw [← h₂]; simp only [mul_left_comm, mul_comm]

variable {x : (H → U) × V} (N : ReflectionNorm X s x)
include N in
theorem localLift (hx : X.IsCycle x) : LocalLift (B.cup x) s (period B s N.v)⁻¹ := by
  constructor
  · have hx₁ : x.1 1 = 1 := by
      have h := hx.2.1 1 1
      rw [one_mul, map_one, MulAut.one_apply] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have he : B.cup x (s, s) * B.cup x (1, 1) = period B s N.v * period B s N.v := by
      simp only [TorusCupBoundary.cup, hx₁, N.at_s, map_one, one_mul]
      change period B s x.2 = _
      rw [N.point, map_mul, period_fixed B hs hm]
    rw [← mul_inv, ← he, mul_inv, inv_mul_cancel_comm]
  · intro g hg
    obtain ⟨u, hu, hd⟩ := N.lift g hg
    simp only [TorusCupBoundary.cup, N.at_s, map_one, one_mul, hu, period_d B hs hm,
      hd, map_div, N.point, smul_inv']
    rw [div_eq_iff_eq_mul.mp (quotient B hs hm g hg N.v)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel

end ReflectionNorm

theorem localLift_of_norm (B : TorusCupBoundary X M) (hs : s * s = 1)
    (hm : ∀ t : M, s • t = t) {x : (H → U) × V} (u : U)
    (hx : X.IsCycle (x * X.boundary u)) (N : ReflectionNorm X s (x * X.boundary u)) :
    ∃ a, LocalLift (B.cup x) s a := by
  apply (N.localLift B hs hm hx).change hs hm
  rw [B.cup_mul, mul_div_cancel_left]
  exact B.cup_boundary u

theorem norm_coboundary {K G I : Type*} [Group K] [Group G] [MulDistribMulAction G M]
    {ρ : K →* H} {j i : G →* H} {α : G →* MulAut K} {m : CoxeterMatrix I}
    (cs : CoxeterSystem m K) (T : Twist ρ j i α)
    (hm : ∀ k (a : M), ρ k • a = a) (hj : ∀ g (a : M), j g • a = g • a)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (B : TorusCupBoundary X M) {x : (H → U) × V} (hx : X.IsCycle x)
    (hn : ∀ b, ∃ u, X.IsCycle (x * X.boundary u) ∧
      Nonempty (ReflectionNorm X (ρ (cs.simple b)) (x * X.boundary u))) :
    IsMulCoboundary₂ ((fun t : G × G => B.cup x (j t.1, j t.2)) /
      (fun t : G × G => B.cup x (i t.1, i t.2))) := by
  have hl (b) : ∃ a, LocalLift (B.cup x) (ρ (cs.simple b)) a := by
    obtain ⟨u, h, ⟨N⟩⟩ := hn b
    exact localLift_of_norm B (by rw [← map_mul, cs.simple_mul_simple_self, map_one]) (hm _) u h N
  obtain ⟨S⟩ := exists_splitting (B.cup_cycle hx) cs hm hp hl
  exact S.coboundary T hm hj

end Langlands.Endoscopy.Weighted.WeylCup
