import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Comparison of Jacquet functionals at zero on a single section

AGIKMS §1.8 defines the Jacquet functional on normalized induction from a
Whittaker functional on the inducing representation, by an integral and its
holomorphic continuation along a family of unramified twists. Two such
continuations along different lines can meet in the same induced
representation at parameter zero, possibly after an equivalence `e` of
inducing representations there. When the Whittaker functionals on that
induced representation form a line, the two functionals at zero agree as soon
as they agree, with a nonzero value, on one section. This file states the
comparison with that section given by flat families on both lines whose
Jacquet integrals continue to analytic functions with equal nonzero values at
zero.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v v'

/-- Let `π` and `π'` be lines of inducing representations on carriers `V` and
`V'`, with Jacquet families `Ω` and `Ω'` that continue on `S` and `S'` and
converge on `A` and `A'`, for the Levi functionals `ω` and `ω'`. Let
`e : π' 0 ≃ π 0` be an equivalence at parameter zero, and assume that the
`(U, χ)`-functionals on the induced representation of `π' 0` form a line. Let
`f` and `f'` be flat families of sections along the two lines with
`f 0 = D.map e (f' 0)`, whose Jacquet integrals are given on `A` and `A'` by
functions `b` and `b'` analytic on `S` and `S'`, with `b 0 = b' 0 ≠ 0`. Then
`Ω 0` composed with the induced map of `e` equals `Ω' 0`. -/
def JacquetComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {V' : Type v'} [AddCommGroup V'] [Module ℂ V']
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ) (D : Parabolic G)
    (K K' : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (π' : ℂ → Representation ℂ D.M V')
    (ω : Module.Dual ℂ V) (ω' : Module.Dual ℂ V')
    (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z)))
    (Ω' : ∀ z, Whittaker.functionals U χ (D.ind (π' z)))
    (S A S' A' : Set ℂ) (e : (π' 0).Equiv (π 0))
    (f : ∀ z, D.sections (π z)) (f' : ∀ z, D.sections (π' z)) (b b' : ℂ → ℂ),
    c.Continues χ D K π ω Ω S A → c.Continues χ D K' π' ω' Ω' S' A' →
    Module.finrank ℂ (Whittaker.functionals U χ (D.ind (π' 0))) = 1 →
    Flat D K π f → Flat D K' π' f' → f 0 = D.map e (f' 0) →
    AnalyticOnNhd ℂ b S → AnalyticOnNhd ℂ b' S' →
    (∀ z ∈ A, c.HasIntegral χ D (π z) ω (f z) (b z)) →
    (∀ z ∈ A', c.HasIntegral χ D (π' z) ω' (f' z) (b' z)) →
    b 0 = b' 0 → b' 0 ≠ 0 →
    (Ω 0).val.comp (D.map e).toLinearMap = (Ω' 0).val

end Langlands.Endoscopy.GenericIntertwining
