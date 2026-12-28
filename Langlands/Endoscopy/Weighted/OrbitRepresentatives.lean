import Langlands.Endoscopy.Weighted.OrbitConcentration

/-! # One normalized integral per rational orbit for point detection -/

noncomputable section
open MeasureTheory MulAction Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted.OrbitalGerm
universe u v s r

variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {O : OrbitalSpace B q}

namespace OrbitMeasure
variable {x : O.X} (L : OrbitMeasure O x) (g : O.G)

/-- Change the point representative while retaining the quotient measure.
The inverse character factor keeps the functional unchanged. -/
def atTranslate : OrbitMeasure O (g • x) where
  M := L.M
  e := L.e.trans (MulAut.conj g)
  cont := (continuous_const.mul L.cont).mul continuous_const
  Z := L.Z
  fixes := by
    intro z
    change (g * L.e z.val * g⁻¹) • (g • x) = g • x
    rw [← mul_smul, inv_mul_cancel_right, mul_smul, L.fixes]
  ν := L.ν
  positive := L.positive
  scale := (O.ω g : ℂ)⁻¹ * L.scale
  nonzero := mul_ne_zero (inv_ne_zero (Units.ne_zero _)) L.nonzero

theorem integrand_atTranslate (f : SchwartzBruhat O.X) :
    (L.atTranslate g).integrand f =
      L.integrand (Hecke.TestFunction.pullback (Homeomorph.smul g) f) := by
  funext z
  have h : O.ω (g * L.e z.out * g⁻¹) = O.ω (L.e z.out) := by
    rw [map_mul, map_mul, map_inv, mul_comm (O.ω g), mul_inv_cancel_right]
  change f ((g * L.e z.out * g⁻¹)⁻¹ • (g • x)) * (O.ω (g * L.e z.out * g⁻¹) : ℂ) =
    f (g • ((L.e z.out)⁻¹ • x)) * (O.ω (L.e z.out) : ℂ)
  rw [h, mul_inv_rev, inv_inv, mul_inv_rev, ← mul_smul, mul_assoc, inv_mul_cancel_right,
    mul_smul]

theorem represents_atTranslate {τ : Dist B} (h : L.Represents τ) :
    (L.atTranslate g).Represents τ := by
  intro f
  rw [value, L.integrand_atTranslate]
  change _ = (O.ω g : ℂ)⁻¹ * L.scale * _
  rw [mul_assoc]
  change _ = (O.ω g : ℂ)⁻¹ * L.value _
  rw [← h, O.transforms, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _)]

theorem descends_atTranslate (h : L.Descends) : (L.atTranslate g).Descends := by
  obtain ⟨τ, ht, _⟩ := L.existsUnique_represents h
  intro f
  constructor
  · rw [L.integrand_atTranslate]
    exact (h _).1
  · intro hf
    rw [← L.represents_atTranslate g ht, hf, map_zero]

theorem concentrated_orbit {τ : Dist B} (hd : L.Descends) (ht : L.Represents τ) :
    O.Concentrated.{u,v,s,u} τ (orbit O.G x) := by
  refine ⟨_, _, L.ν, fun z => (L.e z.out)⁻¹ • x,
    fun z => (O.ω (L.e z.out) : ℂ) * L.scale, ae_of_all _ (fun z =>
      mem_orbit_iff.mpr ⟨_, rfl⟩), fun f => ?_⟩
  simp only [← mul_assoc]
  refine ⟨(hd f).1.mul_const _, ?_⟩
  rw [ht, value, integral_mul_const, mul_comm L.scale]
  rfl

end OrbitMeasure

namespace OrbitalSpace.PointMeasures
variable (M : O.PointMeasures)

/-- Selection for a whole fiber can also be tested on representatives.
The selected set need not be closed under scalar multiplication. -/
theorem hasValues_of_representatives {y : Y} {U : Set (Dist B)}
    (sel : ∀ i : O.Relevant, O.π i.val = y → ∃ j : O.Relevant,
      i.val ∈ orbit O.G j.val ∧ M.value j ∈ U) : O.HasValues y U := by
  intro z hz hω
  obtain ⟨j, hij, hj⟩ := sel ⟨z, hω⟩ hz
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp hij
  change g • j.val = z at hg
  subst z
  have hd := (M.measure j).descends_atTranslate g (M.descends j)
  refine ⟨_, hd, fun τ ht => ?_⟩
  have he := ((M.measure j).atTranslate g).existsUnique_represents hd
  rwa [he.unique ht ((M.measure j).represents_atTranslate g (M.represents j))]

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- For concentration on `V`, one chosen representative of each
relevant orbit in `V` suffices. -/
theorem span_of_representatives (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {τ : Dist B} {y : Y} (hg : τ ∈ geometricAt B (classFilter q y))
    {V : Set O.X} (sub : V ⊆ O.π ⁻¹' {y}) (inv : ∀ (g : O.G) z, g • z ∈ V ↔ z ∈ V)
    (h : O.Concentrated.{u,v,s,r} τ V) {U : Set (Dist B)}
    (sel : ∀ i : O.Relevant, i.val ∈ V → ∃ j : O.Relevant,
      i.val ∈ orbit O.G j.val ∧ M.value j ∈ U) :
    τ ∈ Submodule.span ℂ (M.selected y U) := by
  have ex (i : O.Relevant) : ∃ L : OrbitMeasure O i.val, L.Descends ∧
      (i.val ∈ V → ∀ η, L.Represents η → η ∈ M.selected y U) := by
    by_cases hi : i.val ∈ V
    · obtain ⟨j, hij, hj⟩ := sel i hi
      obtain ⟨g, he⟩ := mem_orbit_iff.mp hij
      have hy : O.π j.val = y := (O.invariant g j.val).symm.trans (by rw [he]; exact sub hi)
      suffices ∃ L : OrbitMeasure O (g • j.val), L.Descends ∧ L.Represents (M.value j) by
        rw [he] at this
        obtain ⟨L, hd, ht⟩ := this
        exact ⟨L, hd, fun _ η hη => ⟨j, ⟨hy, hj⟩, (L.existsUnique_represents hd).unique ht hη⟩⟩
      exact ⟨_, (M.measure j).descends_atTranslate g (M.descends j),
        (M.measure j).represents_atTranslate g (M.represents j)⟩
    · exact ⟨M.measure i, M.descends i, fun h' => (hi h').elim⟩
  choose L hd hr using ex
  let D : O.PointMeasures := ⟨L, hd⟩
  have ht := D.span_of_concentrated hu hg sub inv h
    (fun i hi => hr i hi _ (D.represents i))
  apply Submodule.span_mono _ ht
  rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
  exact hi

/-- Independent normalizations on a single relevant orbit give the same
line in the local geometric dual. -/
theorem proportional (N : O.PointMeasures) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (i j : O.Relevant) (hij : i.val ∈ orbit O.G j.val) :
    ∃ c : ℂˣ, M.value i = (c : ℂ) • N.value j := by
  have hsub : orbit O.G i.val ⊆ O.π ⁻¹' {O.π i.val} := by
    intro z hz
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
    exact O.invariant g _
  have hinv (g : O.G) (z : O.X) : g • z ∈ orbit O.G i.val ↔ z ∈ orbit O.G i.val := by
    rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]
  have hc := (M.measure i).concentrated_orbit (M.descends i) (M.represents i)
  have hm := N.span_of_representatives hu (M.localize i) hsub hinv hc (U := {N.value j})
    (fun k hk => ⟨j, (orbit_eq_iff.mpr hij) ▸ hk, rfl⟩)
  have hs : N.selected (O.π i.val) {N.value j} ⊆ {N.value j} := by
    rintro _ ⟨k, ⟨_, hk⟩, rfl⟩
    exact hk
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp (Submodule.span_mono hs hm)
  have hn : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at he
    have hi := ((M.measure i).support_represents i.property (M.descends i) (M.represents i)).2
    rw [← he, LinearMap.zero_comp, Distribution.support_zero] at hi
    exact hi
  exact ⟨Units.mk0 c hn, he.symm⟩

theorem value_zero_iff (N : O.PointMeasures) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (i j : O.Relevant) (hij : i.val ∈ orbit O.G j.val) (f : SchwartzBruhat O.X) :
    (M.measure i).value f = 0 ↔ (N.measure j).value f = 0 := by
  obtain ⟨c, he⟩ := M.proportional N hu i j hij
  rw [← M.represents i, ← N.represents j, he, LinearMap.smul_apply, smul_eq_mul]
  exact mul_eq_zero.trans (or_iff_right (Units.ne_zero c))

end OrbitalSpace.PointMeasures
end Langlands.Endoscopy.Weighted.OrbitalGerm
