import Langlands.Endoscopy.CoTempered.FlagSource
import Langlands.Endoscopy.CoTempered.FlagNormalized

/-! # Quotient measures and initial integrals along a flag path -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology MeasureTheory
open scoped ENNReal
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E F : Parabolic G}

namespace FlagLiftProducts
variable (a : Lift D E) (c : Lift E F)

omit [LocallyCompactSpace G] in
theorem stepTarget : a.Transports (join a c).pullback c.pullback :=
  (literal (a := a) (b := c) (w := join a c) rfl).transports_pullback

/-- Change coordinates by the preceding lift on the pair of unipotent radicals. -/
def stepChart :
    WeylQuotient a.pullback.N (join a c).pullback.N 1 ≃ₜ WeylQuotient E.N c.pullback.N 1 :=
  Plancherel.StandardIntertwining.ambientEquivQuotient
    (Continuous.innerConjugationEquiv a.rep) (by
      intro x
      change (1 : G)⁻¹ * x * (1 : G)⁻¹⁻¹ ∈ a.pullback.N ↔
        (1 : G)⁻¹ * (a.rep * x * a.rep⁻¹) * (1 : G)⁻¹⁻¹ ∈ E.N
      simpa only [inv_one, one_mul, mul_one] using a.transports_pullback.radical x)
    (stepTarget a c).radical

/-- From the original Levi coordinates directly to the domain of the next Weyl integral. -/
def stepWeyl : WeylQuotient a.pullback.N (join a c).pullback.N 1 ≃ₜ c.domain :=
  (stepChart a c).trans c.transports_pullback.quotient

omit [LocallyCompactSpace G] in
theorem stepWeyl_mk (y : (join a c).pullback.N) :
    stepWeyl a c (Quotient.mk _ y) =
      Quotient.mk _ (⟨(join a c).rep * y * (join a c).rep⁻¹,
        ((join a c).transports_pullback.radical _).mp y.property⟩ : F.N) := by
  change (Quotient.mk _ (⟨c.rep * (a.rep * (y : G) * a.rep⁻¹) * c.rep⁻¹,
    (c.transports_pullback.radical _).mp (((stepTarget a c).radical _).mp y.property)⟩ :
      F.N) : c.domain) = _
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change c.rep * (a.rep * (y : G) * a.rep⁻¹) * c.rep⁻¹ =
    c.rep * a.rep * (y : G) * (c.rep * a.rep)⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

variable {Λ : Type*} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {π : Λ → Representation ℂ D.M V} {σ : Λ → Representation ℂ E.M V}
  (ha : ∀ p, σ p = a.act (π p)) (J : ∀ p, SameLeviFamily D.M (π p))
  (R : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ) (p : Λ)

/-- The transported raw value realizes the integral for the pushed measure. -/
theorem realizesAlong
    [MeasurableSpace (WeylQuotient a.pullback.N (join a c).pullback.N 1)]
    [BorelSpace (WeylQuotient a.pullback.N (join a c).pullback.N 1)]
    [MeasurableSpace (WeylQuotient E.N c.pullback.N 1)]
    [BorelSpace (WeylQuotient E.N c.pullback.N 1)]
    {μ : Measure (WeylQuotient a.pullback.N (join a c).pullback.N 1)}
    (h : a.pullback.Realizes (join a c).pullback (π p) μ
      (J p a.pullback (join a c).pullback)) :
    E.toLevi.Realizes c.pullback (σ p) (μ.map (stepChart a c))
      (along a ha J p E.toLevi c.pullback) := by
  have e : σ = fun q => a.act (π q) := funext ha
  subst σ
  refine LeviParabolic.Realizes.conj a.transports_pullback (stepTarget a c) ?_ h
    (a.left_comp_eq_conjFamily_comp J p a.transports_pullback (stepTarget a c))
  intro Φ Ψ eq
  change (∫⁻ z, Φ z ∂μ) = ∫⁻ z, Ψ z ∂(μ.map (stepChart a c).toMeasurableEquiv)
  rw [lintegral_map_equiv]
  apply lintegral_congr
  intro z
  induction z using Quotient.inductionOn with
  | h y => exact eq y ⟨_, ((stepTarget a c).radical _).mp y.property⟩ rfl

/-- The scalar at a transported pair is the reciprocal at the two successive
pullbacks of the original flag. -/
theorem normalizeAlong :
    along a ha (fun q => (J q).normalize (R q)) p E.toLevi c.pullback =
      (R p a.pullback (join a c).pullback)⁻¹ • along a ha J p E.toLevi c.pullback := by
  have e : σ = fun q => a.act (π q) := funext ha
  subst σ
  change a.conjFamily (fun q => (J q).normalize (R q)) p E.toLevi c.pullback =
    (R p a.pullback (join a c).pullback)⁻¹ • a.conjFamily J p E.toLevi c.pullback
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  simp only [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.smul_apply]
  rw [a.conjFamily_apply _ p a.transports_pullback (stepTarget a c),
    a.conjFamily_apply J p a.transports_pullback (stepTarget a c)]
  simp only [SameLeviFamily.normalize, Representation.IntertwiningMap.smul_apply, map_smul]

end FlagLiftProducts

namespace Series.IntegralData
open FlagLiftProducts
variable [T2Space G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K} (I : A.IntegralData B)
  [MeasurableSpace I.change.w.domain] [BorelSpace I.change.w.domain]
local notation "w₀" => I.change.w
local notation "Λ" => Parameters b k

/-- At the first arrow the Weyl measure is obtained by translating the target radical. -/
def entryAtSource (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
    (R : Λ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ) (κ : Λ → ℂ)
    [MeasurableSpace (WeylQuotient A.D.N (w₀).pullback.N 1)]
    [BorelSpace (WeylQuotient A.D.N (w₀).pullback.N 1)]
    (μ : Measure (WeylQuotient A.D.N (w₀).pullback.N 1))
    (raw : ∀ᶠ p in 𝓝 I.x, A.D.toLevi.Realizes (w₀).pullback (A.mixedRep p) μ
      (J p A.D.toLevi (w₀).pullback))
    (agrees : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
      (I.J ⟨_,h⟩).measure = μ.map (w₀).transports_pullback.quotient ∧
      I.scalar ⟨_,h⟩ = κ p * (R p A.D.toLevi (w₀).pullback)⁻¹) :
    I.Entry (fun p => (J p).normalize (R p)) κ where
  c := fun p => (R p A.D.toLevi (w₀).pullback)⁻¹
  closed := A.closedLevi
  μ := μ
  integral := by
    filter_upwards [raw, agrees] with p hp hm
    intro h
    exact ⟨((I.J ⟨_,h⟩).leviMeasure_eq_iff μ).mpr (hm h).1, (hm h).2, _, hp, rfl⟩

/-- Later arrows use one translation by the entire partial product on representatives. -/
def entryAtStep (a : Lift D A.D) {π : Λ → Representation ℂ D.M A.A}
    (ha : ∀ p, A.mixedRep p = a.act (π p))
    (J : ∀ p, SameLeviFamily D.M (π p))
    (R : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ) (κ : Λ → ℂ)
    [MeasurableSpace (WeylQuotient a.pullback.N (FlagLiftProducts.join a (w₀)).pullback.N 1)]
    [BorelSpace (WeylQuotient a.pullback.N (FlagLiftProducts.join a (w₀)).pullback.N 1)]
    (μ : Measure (WeylQuotient a.pullback.N (FlagLiftProducts.join a (w₀)).pullback.N 1))
    (raw : ∀ᶠ p in 𝓝 I.x, a.pullback.Realizes (FlagLiftProducts.join a (w₀)).pullback (π p) μ
      (J p a.pullback (FlagLiftProducts.join a (w₀)).pullback))
    (agrees : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
      (I.J ⟨_,h⟩).measure = μ.map (stepWeyl a (w₀)) ∧
      I.scalar ⟨_,h⟩ = κ p * (R p a.pullback (FlagLiftProducts.join a (w₀)).pullback)⁻¹) :
    I.Entry (FlagLiftProducts.along a ha (fun p => (J p).normalize (R p))) κ := by
  letI : MeasurableSpace (WeylQuotient A.D.N (w₀).pullback.N 1) := borel _
  letI : BorelSpace (WeylQuotient A.D.N (w₀).pullback.N 1) := ⟨rfl⟩
  refine { c := fun p => (R p a.pullback (FlagLiftProducts.join a (w₀)).pullback)⁻¹
           closed := A.closedLevi
           μ := μ.map (stepChart a (w₀))
           integral := ?_ }
  filter_upwards [raw, agrees] with p hp hm
  intro h
  refine ⟨?_, (hm h).2, _, realizesAlong a (w₀) ha J p hp, normalizeAlong a (w₀) ha J R p⟩
  apply ((I.J ⟨_,h⟩).leviMeasure_eq_iff _).mpr
  rw [Measure.map_map (w₀).transports_pullback.quotient.measurable
    (stepChart a (w₀)).measurable]
  exact (hm h).1

end Series.IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram
