import Langlands.Stabilization.Ordinary.Spectral.RecursiveSeparation

/-! Transport of multiplier actions prior to proving auxiliary stability. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) {Λ : Type v}

/-- A family of pairs of tests stable under passage to matching lifts of
transfers. Only ordinary scalar laws enter its definition. -/
structure Transport (b : Λ → ℂ) where
  pairs : ∀ i, (P.Ω i → Λ) → ℝ → (A.site i).Test → (A.site i).Test → Prop
  realizes : ∀ i p t x y, 0 ≤ t → pairs i p t x y →
    Realizes t (fun π => b (label (fun j => p ∘ P.coord i j) π)) x y
  step : ∀ i p t x y, 0 ≤ t → pairs i p t x y → ∀ c,
    ∃ f g : (A.site (A.next i c)).Test,
      (A.link i c).levels.kernel.mkQ f = (A.link i c).valid.transferMap x ∧
      (A.link i c).levels.kernel.mkQ g = (A.link i c).valid.transferMap y ∧
      pairs (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) f g

/-- At rank at most `n`, grouped auxiliary slices kill the transfer kernel.
This concerns the auxiliary groups of such sites, all of strictly smaller rank. -/
def NullThrough (n : ℕ) : Prop :=
  ∀ i, A.rank i ≤ n → ∀ t, 0 ≤ t → ∀ {K : Type v} (p : P.Ω i → K) ω, P.SliceNull i p ω t

namespace Transport

variable {P} {b : Λ → ℂ}

/-- Construct the relation from commuting operators. It suffices to check
commutation modulo the kernel at each single step. -/
def of_operators (allowed : ∀ i, (P.Ω i → Λ) → Prop)
    (op : ∀ i, (P.Ω i → Λ) → Operators (A.site i).data)
    (hpush : ∀ i p, allowed i p → ∀ c, allowed (A.next i c) (p ∘ P.push i c))
    (hs : ∀ i p, allowed i p → ∀ s, 0 ≤ s → ScalarLaw (op i p) s
      (fun π => b (label (fun d => p ∘ P.coord i d) π)))
    (hc : ∀ i p, allowed i p → ∀ c (x : (A.site i).Test),
      (A.link i c).levels.kernel.mkQ (action (op (A.next i c) (p ∘ P.push i c))
        ((A.link i c).valid.representative x)) =
      (A.link i c).valid.transferMap (action (op i p) x)) : P.Transport b where
  pairs i p _ x y := allowed i p ∧ y = action (op i p) x
  realizes := by
    rintro i p t x _ ht ⟨hp, rfl⟩
    exact realizes_action _ (hs i p hp t ht) x
  step := by
    rintro i p t x _ _ ⟨hp, rfl⟩ c
    exact ⟨_, _, (A.link i c).valid.project_representative x, hc i p hp c x,
      hpush i p hp c, rfl⟩

theorem lifted (D : P.Transport b) {n : ℕ} (hn : P.NullThrough n)
    (i : ι) (hi : A.rank i ≤ n) (p : P.Ω i → Λ) (t : ℝ) (ht : 0 ≤ t)
    (x y : (A.site i).Test) (h : D.pairs i p t x y) : P.Lifted b i p t x y := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    choose f g hf hg hfg using D.step i p t x y ht h
    refine .mk (D.realizes i p t x y ht h) (hn i hi t ht p) f g hf hg ?_
    intro c
    exact ih (A.next i c) (A.decrease i c) (le_trans (A.decrease i c).le hi) _ _
      (add_nonneg ht (A.link i c).shift.coe_nonneg) (f c) (g c) (hfg c)

end Transport

variable {P} {i : ι} {L : (A.site i).data.Level}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Scalar realizations and their transport for the finite-level action.
The test and its transform are fixed before comparing all radii. -/
def Transports (Z : Representatives ρ (P.Ω i)) (L : (A.site i).data.Level)
    (f : L.Tests) (u : (V → ℂ) → L.Tests) : Prop :=
  ∀ t, 0 ≤ t → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∃ D : P.Transport (fun κ => laplace g (Z.z κ)), D.pairs i id t (extend L f) (extend L (u g))

theorem Transports.actsOn {Z : Representatives ρ (P.Ω i)} {f : L.Tests} {u : (V → ℂ) → L.Tests}
    (h : Transports Z L f u) (hn : P.NullThrough (A.rank i)) : ActsOn Z L f u := by
  intro t ht N hN g hg
  obtain ⟨D, hD⟩ := h t ht N hN g hg
  exact D.lifted hn i le_rfl id t ht _ _ hD

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
