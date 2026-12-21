import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Meromorphic families of same-Levi operators and their normalized values

A family of representations `π_s` of `M` on one space, indexed by a complex normed
space of parameters, and same-Levi families `J_s` for them. Holomorphy and
meromorphy are meant in the compact picture: on flat families of sections, the
values are finite combinations of flat families with analytic coefficients, after
multiplication by a nonzero analytic function in the meromorphic case. The family
is given by the same-Levi integrals when it agrees with them on an open set of
parameters. The value at `s₀` of the normalized family `r_s⁻¹ J_s` is
defined through the analytic continuation of these values, and an identity of
meromorphic families is an identity on a dense open set of parameters.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

/-- A family `f s` of sections of `I_Q(π_s)` is flat for `K` if its restriction to
`K` does not depend on `s`. -/
def LeviParabolic.Flat {M : Subgroup G} (Q : LeviParabolic M) (K : Subgroup G)
    (π : Λ → Representation ℂ M V) (f : ∀ s, Q.toParabolic.sections (π s)) : Prop :=
  ∀ (s s' : Λ) (k : G), k ∈ K →
    Q.toParabolic.eval (π s) (f s) k = Q.toParabolic.eval (π s') (f s') k

/-- Every section of `I_Q(π_{s₀})`, at every parameter `s₀`, is the value at `s₀` of a
family of sections that is flat for `K`. -/
def LeviParabolic.HasFlatExtensions {M : Subgroup G} (Q : LeviParabolic M) (K : Subgroup G)
    (π : Λ → Representation ℂ M V) : Prop :=
  ∀ (s₀ : Λ) (f : Q.toParabolic.sections (π s₀)),
    ∃ F : ∀ s, Q.toParabolic.sections (π s), Q.Flat K π F ∧ F s₀ = f

/-- The families `R_s` are holomorphic at `s₀` on `S` in the compact picture: for `Q, Q'`
in `S` and every flat family `f_s` of sections of `I_Q(π_s)`, near `s₀` the sections
`(R_s)_{Q'|Q} f_s` are a finite combination, with coefficients analytic at `s₀`, of
flat families of sections of `I_{Q'}(π_s)`. -/
def SameLeviFamily.HolomorphicAt {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (R : ∀ s, SameLeviFamily M (π s)) (s₀ : Λ) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∀ f : ∀ s, Q.toParabolic.sections (π s), Q.Flat K π f →
    ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (h : Fin n → ∀ s, Q'.toParabolic.sections (π s)),
      (∀ i, AnalyticAt ℂ (a i) s₀) ∧ (∀ i, Q'.Flat K π (h i)) ∧
      ∀ᶠ s in 𝓝 s₀, R s Q Q' (f s) = ∑ i, a i s • h i s

/-- The families `J_s` are meromorphic on `S` in the compact picture: for `Q, Q'` in `S`
there is an analytic function `D` on `Λ`, not identically zero, such that for every
flat family `f_s` of sections of `I_Q(π_s)` the sections `D(s) (J_s)_{Q'|Q} f_s` are,
wherever `D(s) ≠ 0`, a finite combination, with coefficients analytic on all of `Λ`,
of flat families of sections of `I_{Q'}(π_s)`. -/
def SameLeviFamily.MeromorphicOn {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s)) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∃ D : Λ → ℂ, AnalyticOnNhd ℂ D Set.univ ∧ (∃ s, D s ≠ 0) ∧
    ∀ f : ∀ s, Q.toParabolic.sections (π s), Q.Flat K π f →
      ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (h : Fin n → ∀ s, Q'.toParabolic.sections (π s)),
        (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, Q'.Flat K π (h i)) ∧
        ∀ s, D s ≠ 0 → D s • J s Q Q' (f s) = ∑ i, a i s • h i s

/-- For `Q, Q'` in `S` there is a nonempty open set of parameters `s` on which
`(J_s)_{Q'|Q}` is given by the same-Levi integral over `(N_Q ∩ N_{Q'}) \ N_{Q'}` for
the measure `μ Q Q'`, on all sections and at every point
(`LeviParabolic.Realizes`). -/
def SameLeviFamily.RealizesOn {M : Subgroup G} (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V)
    [∀ Q Q' : LeviParabolic M, MeasurableSpace (WeylQuotient Q.N Q'.N 1)]
    (μ : ∀ Q Q' : LeviParabolic M, Measure (WeylQuotient Q.N Q'.N 1))
    (J : ∀ s, SameLeviFamily M (π s)) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∃ C : Set Λ, IsOpen C ∧ C.Nonempty ∧
    ∀ s ∈ C, Q.Realizes Q' (π s) (μ Q Q') (J s Q Q')

/-- `R` is the value at `s₀` of the normalized family `r_s⁻¹ J_s` on `S`, with
`r s Q Q' = r_{Q'|Q}(s)`: there are families `R'_s`, holomorphic at `s₀` on `S`, with
`R'_{s₀} = R` on `S`, and a neighbourhood `U` of `s₀` containing an open set `O` dense
in `U` such that `(R'_s)_{Q'|Q} = r_{Q'|Q}(s)⁻¹ (J_s)_{Q'|Q}` for `s ∈ O` and `Q, Q'` in
`S`. -/
def SameLeviFamily.IsNormalizedValue {M : Subgroup G} (K : Subgroup G)
    (S : Set (LeviParabolic M)) (π : Λ → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s)) (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (s₀ : Λ) (R : SameLeviFamily M (π s₀)) : Prop :=
  ∃ R' : ∀ s, SameLeviFamily M (π s), SameLeviFamily.HolomorphicAt K S π R' s₀ ∧
    (∀ Q ∈ S, ∀ Q' ∈ S, R' s₀ Q Q' = R Q Q') ∧
    ∃ U ∈ 𝓝 s₀, ∃ O : Set Λ, IsOpen O ∧ O ⊆ U ∧ U ⊆ closure O ∧
      ∀ s ∈ O, ∀ Q ∈ S, ∀ Q' ∈ S, R' s Q Q' = (r s Q Q')⁻¹ • J s Q Q'

/-- The Plancherel comparison on `S`, as an identity of meromorphic families: for `Q, Q'`
in `S`, on a dense open set of parameters,
`(J_s)_{Q|Q'} ∘ (J_s)_{Q'|Q} = r_{Q|Q'}(s) r_{Q'|Q}(s) · id` on `I_Q(π_s)`. -/
def SameLeviFamily.PlancherelOn {M : Subgroup G} (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    (r : Λ → LeviParabolic M → LeviParabolic M → ℂ) : Prop :=
  ∀ Q ∈ S, ∀ Q' ∈ S, ∃ O : Set Λ, IsOpen O ∧ Dense O ∧
    ∀ s ∈ O, ∀ f : Q.toParabolic.sections (π s),
      J s Q' Q (J s Q Q' f) = (r s Q' Q * r s Q Q') • f

end Langlands.Endoscopy.GenericIntertwining
