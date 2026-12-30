import Langlands.Endoscopy.GenericIntertwining.ChamberCell
import Langlands.Endoscopy.GenericIntertwining.CompactAdjointValue

/-! # Specialization and comparison on two compact Jacquet sections -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining
open Whittaker SameLeviFamily
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K U : Subgroup G} {χ : U →* ℂˣ}

namespace LeviParabolic.ChamberCell
variable {M : Subgroup G} {Q R : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    (a : Q.ChamberCell K π U χ) (b : R.ChamberCell K π U χ)

/-- Multiplicity one identifies the scalar on the chamber form by the window alone. -/
theorem on_line (Λ : functionals U χ (Q.toParabolic.ind (π 0)))
    (f : Q.toParabolic.sections (π 0)) : Λ.val f = Λ.val (a.test 0) * a.form 0 f := by
  have hu : (a.Ω 0).val (a.test 0) = 1 := a.one a.continues.zero
  have hn : a.Ω 0 ≠ 0 := fun h => zero_ne_one (by rw [h] at hu; exact hu)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (a.Ω 0) hn).mp a.dimension Λ
  rw [← hr]
  change r * (a.Ω 0).val f = r * (a.Ω 0).val (a.test 0) * (a.Ω 0).val f
  rw [hu, mul_one]

/-- It suffices to specialize the coefficient relation on the compact source
section. Neither of the two scalar factors has to be regular at zero. -/
theorem specialize {S : Set (LeviParabolic M)} {J : ∀ z, SameLeviFamily M (π z)}
    {L : SameLeviFamily M (π 0)} {r : ℂ → LeviParabolic M → LeviParabolic M → ℂ}
    {c α κ : ℂ → ℂ} (hQ : Q ∈ S) (hR : R ∈ S)
    (hc : Q.UpToUnit R π (fun z => J z Q R) a.form b.form c)
    (hp : Tendsto (c * α) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hL : IsNormalizedValue K S π J r 0 L) (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), α z * (κ z * (r z Q R)⁻¹) = 1) :
    κ 0 * b.form 0 (L Q R (a.test 0)) = 1 := by
  obtain ⟨u, hu, hu₀, he⟩ := hc
  obtain ⟨T, hT, ht, O, ho, A, ha, _, hd, hn⟩ := hL
  have hl : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 1) := hu₀ ▸ hu.continuousAt.continuousWithinAt
  have hE : Q.HolomorphicEntryAt R K π (fun z => T z Q R) 0 := hT Q hQ R hR
  have hv := hκ.mul (hE.analytic_test (b.analytic b.continues.zero) a.flat)
  have hs := a.analytic a.continues.zero _ a.flat
  have hx : 1 * (1 * (κ 0 * b.form 0 (T 0 Q R (a.test 0)))) = a.form 0 (a.test 0) := by
    refine tendsto_nhds_unique_of_frequently_eq
      (hl.mul (hp.mul hv.continuousAt.continuousWithinAt)) hs.continuousAt.continuousWithinAt ?_
    refine ((RationalWeyl.frequent_open ho ha hd).and_eventually (he.and hr)).mono ?_
    rintro z ⟨hz, hz', hscale⟩
    change u z * (c z * α z * (κ z * b.form z (T z Q R (a.test z)))) = _
    rw [hn z hz _ hQ _ hR]
    change u z * (c z * α z * (κ z * b.form z ((r z Q R)⁻¹ • J z Q R (a.test z)))) = _
    rw [map_smul, smul_eq_mul, mul_assoc (c z), ← mul_assoc (κ z), ← mul_assoc (α z),
      hscale, one_mul]
    exact hz' (a.test z)
  rwa [one_mul, one_mul, ht _ hQ _ hR, a.one a.continues.zero] at hx

end LeviParabolic.ChamberCell

namespace Lift
variable {D P : Parabolic G} (w : Lift D P) {π : ℂ → Representation ℂ D.M V}
    (a : D.toLevi.ChamberCell K π U χ) (b : w.pullback.ChamberCell K π U χ)

/-- The target window in the actual Weyl model, without a scalar correction. -/
def translatedTest : P.sections (w.act (π 0)) :=
  w.transports_pullback.conjugator.left (π 0) (b.test 0)

/-- At zero it suffices to match the two window values. This applies also to
functionals supplied only on the central fibers and to vanishing functionals. -/
theorem whittaker_iff_windows {L : SameLeviFamily D.M (π 0)} {κ : ℂ}
    (h : κ * b.form 0 (L D.toLevi w.pullback (a.test 0)) = 1)
    (Ω : functionals U χ (D.ind (π 0))) (Ωw : functionals U χ (P.ind (w.act (π 0)))) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) L κ) Ω Ωw ↔
      Ωw.val (w.translatedTest b) = Ω.val (a.test 0) := by
  let T := w.normalizedOperator (π 0) L κ
  let Λ := functionalsComap T Ωw
  let Ψ := functionalsComap (w.transports_pullback.conjugator.left (π 0)).toIntertwiningMap Ωw
  have hv : Λ.val (a.test 0) = Ωw.val (w.translatedTest b) := by
    let g : P.sections (w.act (π 0)) := w.transports_pullback.conjugator.left (π 0)
      (L D.toLevi w.pullback (a.test 0))
    change Ωw.val (κ • g) = _
    rw [map_smul, smul_eq_mul]
    change κ * Ψ.val (L D.toLevi w.pullback (a.test 0)) = Ψ.val (b.test 0)
    rw [b.on_line Ψ, mul_left_comm, h, mul_one]
  change Λ.val = Ω.val ↔ _
  rw [← hv]
  refine ⟨fun he => DFunLike.congr_fun he _, fun he => LinearMap.ext fun f => ?_⟩
  rw [a.on_line Λ f, a.on_line Ω f, he]

theorem exceptional_iff_windows {P' : Parabolic G} (w : Lift D D) (ε : Conjugator D P')
    (b : w.pullback.ChamberCell K π U χ) {L : SameLeviFamily D.M (π 0)} {κ : ℂ}
    (h : κ * b.form 0 (L D.toLevi w.pullback (a.test 0)) = 1)
    (Ωε : functionals U χ (P'.ind (ε.toLift.act (π 0))))
    (Ωw : functionals U χ (D.ind (w.act (π 0)))) :
    w.ExceptionalEquation ε (π 0) (w.normalizedOperator (π 0) L κ) Ωε Ωw ↔
      Ωw.val (w.translatedTest b) = Ωε.val (ε.left (π 0) (a.test 0)) :=
  w.whittaker_iff_windows a b h (functionalsComap (ε.left (π 0)).toIntertwiningMap Ωε) Ωw

end Lift
end Langlands.Endoscopy.GenericIntertwining
