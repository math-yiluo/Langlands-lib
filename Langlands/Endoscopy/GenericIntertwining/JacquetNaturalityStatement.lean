import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Naturality of the Jacquet functional under a Levi equivalence

AGIKMS §1.8 defines the Jacquet functional on normalized induction from a
Whittaker functional `ω` on the inducing representation, by an integral and
its holomorphic continuation. Applying a Levi equivalence `e` pointwise to
sections changes the integrand by `ω ∘ e`. So if `ω ∘ e = ω'`, the Jacquet
functional for `ω` composed with the induced map is the Jacquet functional for
`ω'`. This file states that comparison at parameter zero for two continuation
families along lines of inducing representations, with `e` constant along the
line.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v v'

/-- Let `π` and `π'` be lines of inducing representations on carriers `V` and
`V'`, with Jacquet families `Ω` and `Ω'` that continue on `S ⊆ S'` and
converge on `A ⊆ A'`, for the Levi functionals `ω` and `ω'`. Let `e z` be
equivalences from `π' z` to `π z` with one underlying map, and let
`ω ∘ e 0 = ω'`. Then `Ω 0` composed with the induced map of `e 0` equals
`Ω' 0`. -/
def JacquetNaturalityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {V' : Type v'} [AddCommGroup V'] [Module ℂ V']
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ) (D : Parabolic G) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (π' : ℂ → Representation ℂ D.M V')
    (ω : Module.Dual ℂ V) (ω' : Module.Dual ℂ V')
    (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z)))
    (Ω' : ∀ z, Whittaker.functionals U χ (D.ind (π' z)))
    (S A S' A' : Set ℂ) (e : ∀ z, (π' z).Equiv (π z)),
    c.Continues χ D K π ω Ω S A → c.Continues χ D K π' ω' Ω' S' A' →
    S ⊆ S' → A ⊆ A' → (∀ z, ⇑(e z) = ⇑(e 0)) → ω.comp (e 0).toLinearMap = ω' →
    (Ω 0).val.comp (D.map (e 0)).toLinearMap = (Ω' 0).val

end Langlands.Endoscopy.GenericIntertwining
