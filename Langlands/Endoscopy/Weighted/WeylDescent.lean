import Langlands.Endoscopy.Weighted.WeylPeriod
import Langlands.Endoscopy.Weighted.WeylCube

/-! # Comparing restrictions using different tests at the simple reflections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm groupCohomology

variable {H M U V A B R S : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S} {s : H}

/-- At a reflection, one may use the ordinary local criteria, test
geometric norms on a single period, or lift the cube of the dual cycle. -/
inductive DescentTest (E : TorusLogCup X p M) (s : H) (x : (H → U) × V) (z : (H → R) × S) : Prop
  | ordinary (P : LocalCriterion E s x z)
  | period (l : A) (hl : p.f₀ l = z.1 s) (k : p.f₀.ker) (hk : k.val = l * L.act₀ s l)
      (N : PeriodNorm X s x (E.right k))
  | cube (hc : Y.IsCycle (z ^ 3)) (P : LocalSupport E s x (z ^ 3))

def ReflectionTest (E : TorusLogCup X p M) (s : H) (x : (H → U) × V) (z : (H → R) × S) : Prop :=
  ∃ u a, X.IsCycle (x * X.boundary u) ∧ Y.IsCycle (z * Y.boundary a) ∧
    DescentTest E s (x * X.boundary u) (z * Y.boundary a)

variable {E : TorusLogCup X p M}

theorem ReflectionTest.of_local (h : LocalCriterionUpToBoundary E s x z) :
    ReflectionTest E s x z := by
  obtain ⟨u, a, hx, hz, P⟩ := h
  exact ⟨u, a, hx, hz, .ordinary P⟩

theorem ReflectionTest.of_period (h : PeriodCriterion E s x z) : ReflectionTest E s x z := by
  obtain ⟨u, a, hx, hz, l, k, hl, hk, ⟨N⟩⟩ := h
  exact ⟨u, a, hx, hz, .period l hl k hk N⟩

theorem DescentTest.of_kernel (hx : X.IsCycle x) (P : NormKernel X s)
    (l : A) (hl : p.f₀ l = z.1 s) (k : p.f₀.ker) (hk : k.val = l * L.act₀ s l)
    (h : ∀ v ∈ P.point, E.right k v = 1) (hr : x.1 s = 1) (hp : x.2 ∈ P.point)
    (hg : ∀ g, g * s = s * g → x.1 g ∈ P.cochain) : DescentTest E s x z := by
  obtain ⟨N⟩ := P.exists_periodNorm hx _ h hr hp hg
  exact .period l hl k hk N

theorem DescentTest.of_fixed (hz : Y.IsCycle z) (hreg : Y.regular (z ^ 3).1)
    (P : LogSupport L s) (hr : z.1 s = 1) (hk : P.kills₀ E (x.1 s))
    (h₀ : ∀ g, g * s = s * g → Y.act₀ s (z.1 g) = z.1 g →
      ∃ a ∈ P.cochain, L.act₀ s a = a ∧ p.f₀ a = z.1 g ^ 3)
    (h₁ : Y.act₁ s z.2 = z.2 → ∃ b ∈ P.point, L.act₁ s b = b ∧ p.f₁ b = z.2 ^ 3) :
    DescentTest E s x z := by
  have hc : Y.IsCycle (z ^ 3) := by
    refine ⟨hreg, fun g h => ?_, fun g => ?_⟩
    · change z.1 (g * h) ^ 3 = z.1 g ^ 3 * Y.act₀ g (z.1 h ^ 3)
      rw [hz.2.1, mul_pow, map_pow]
    · change Y.d (z.1 g ^ 3) = (z.2 ^ 3)⁻¹ * Y.act₁ g (z.2 ^ 3)
      rw [map_pow, hz.2.2, mul_pow, inv_pow, map_pow]
  have hv := hz.2.2 s
  rw [hr, map_one, eq_inv_mul_iff_mul_eq, mul_one] at hv
  refine .cube hc (P.cubeSupport E hr hk (fun g hg => h₀ g hg ?_) (h₁ hv.symm))
  have e := hz.2.1 s g
  rw [← hg, hz.2.1 g s, hr, map_one, mul_one, one_mul] at e
  exact e.symm

theorem ReflectionTest.localLift (P : ReflectionTest E s x z)
    (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (hz : Y.IsCycle z) (hs : s * s = 1) (hm : ∀ a : M, s • a = a)
    (t : TorusLogarithm p z) : ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨u, a, hx', hz', P⟩ := P
  cases P with
  | ordinary Q =>
    exact LocalCriterionUpToBoundary.localLift ⟨u, a, hx', hz', Q⟩ h₀ h₁ hz hs hm t
  | period l hl k hk N =>
    exact PeriodCriterion.localLift hs hm hz E t h₀ ⟨u, a, hx', hz', l, k, hl, hk, ⟨N⟩⟩
  | cube hc Q =>
    obtain ⟨b, rfl⟩ := h₀ a
    obtain ⟨c, he⟩ := Q.of_cube hs hm E (t.shift b) hx' hz' hc h₀
    rw [E.cup_shift t hz b hz'] at he
    apply he.change hs hm
    rw [TorusCupBoundary.cup_mul, mul_div_cancel_left]
    exact TorusCupBoundary.cup_boundary _ _

theorem descent {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction H N]
    [MulDistribMulAction Γ N] (E : TorusLogCup X p N) (h₀ : Function.Surjective p.f₀)
    (h₁ : Function.Surjective p.f₁) (ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ)
    {j i : Γ →* H} (hj : ∀ g (a : N), j g • a = g • a)
    {K I : Type*} [Group K] {ρ : K →* H} {α : Γ →* MulAut K} {m : CoxeterMatrix I}
    (T : Twist ρ j i α) (hm : ∀ k (a : N), ρ k • a = a) (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (h : ∀ b, ReflectionTest E (ρ (cs.simple b)) x z) :
    value E h₀ h₁ ι j hj x z = value E h₀ h₁ ι i (twist_action hj T hm) x z := by
  let t : TorusLogarithm p z := ⟨fun g => (h₀ (z.1 g)).choose, (h₁ z.2).choose,
    fun g => (h₀ (z.1 g)).choose_spec, (h₁ z.2).choose_spec⟩
  have hl (b) := (h b).localLift h₀ h₁ hz
    (by rw [← map_mul, cs.simple_mul_simple_self, map_one]) (hm _) t
  obtain ⟨S⟩ := exists_splitting ((E.boundary t hz).cup_cycle hx) cs hm hp hl
  exact value_eq E h₀ h₁ ι hj _ t hx hz (S.coboundary T hm hj)

end Langlands.Endoscopy.Weighted.WeylCup
