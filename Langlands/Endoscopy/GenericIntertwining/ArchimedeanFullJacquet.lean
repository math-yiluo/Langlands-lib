import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterJacquet

/-! # Uniqueness of Jacquet continuation on both orthogonal charts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P : ParabolicPair R} {c : Component H G} {U : Subgroup H} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}

/-- With independent charts there is no constraint. When there is a reflection,
its graph must make sense in each fiber and preserve compact restrictions. -/
def Reflects (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (D : Option (σ.Space →L[ℂ] σ.Space)) : Prop :=
  ∀ A ∈ D, (∀ k ∈ R.maximalCompact, c.τ k ∈ R.maximalCompact) ∧
    ∀ y : P.ComplexDual, c.Reflection (P.normalizedInductionSmooth σ y) A

theorem reflects_none (c : Component H G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) :
    c.Reflects σ none := by
  intro _ ha
  cases ha

theorem Outer.reflects [IsTopologicalGroup G] (e : c.Outer P P)
    (A : σ.Space →L[ℂ] σ.Space) (hi : Function.Involutive A)
    (hA : ∀ m v, A (σ.action (e.levi m) v) = σ.action m (A v))
    (hp : ∀ y, e.parameter y = y) : c.Reflects σ (some A) := by
  intro B hB
  have he : A = B := Option.some.inj hB
  subst B
  exact ⟨e.compact, fun y => e.reflection σ y A hi hA (hp y)⟩

theorem Reflects.compatible (h : c.Reflects σ D) (x y : P.ComplexDual) :
    c.Compatible D D (flatTransport σ x y).toLinearMap := by
  intro F b g A hA
  obtain ⟨hk, hr⟩ := h A hA
  let L := fun i => flatTransport σ x y (c.res _ D i F)
  let T : P.normalizedInductionSmooth σ y := ⟨_, (hr y).preserves (L b)⟩
  have he : L (!b) = T := by
    apply ext_compact
    intro k
    change (flatTransport σ x y (c.res _ D (!b) F)).val k =
      A ((flatTransport σ x y (c.res _ D b F)).val (c.τ k))
    rw [flatTransport_compact, flatTransport_compact σ x y _ ⟨c.τ k, hk k k.property⟩]
    have he := (c.restriction _ D F).property b (c.τ k) A hA
    rw [twist_twice] at he
    exact he
  change (L (!b)).val (c.τ g) = A ((L b).val g)
  rw [he]
  change A ((L b).val (c.τ (c.τ g))) = _
  rw [twist_twice]

theorem Reflects.flat_lift (h : c.Reflects σ D) (p : ℂ → P.ComplexDual)
    (F : c.induced P σ (p 0) D) :
    ∃ f : ∀ z, c.induced P σ (p z) D, f 0 = F ∧
      ∀ b, Flat σ p (fun z => c.res _ D b (f z)) := by
  let f := fun z => c.diagonal D D _ (h.compatible (p 0) (p z)) F
  have hf (z : ℂ) (b : Bool) : c.res _ D b (f z) =
      flatTransport σ (p 0) (p z) (c.res _ D b F) := c.res_diagonal _ _ _ _ _ _
  refine ⟨f, c.ext _ D (fun b => (hf 0 b).trans (flatTransport_self σ _ _)), ?_⟩
  intro b
  simp only [hf]
  exact flatTransport_flat p _

variable [MeasurableSpace H] {a : JacquetCell U} {ω : Module.Dual ℂ σ.Space}

/-- The full-group integral in connected Haar coordinates, with flatness
required simultaneously on the two charts. -/
structure FullJacquet (c : Component H G) (a : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
    (D : Option (σ.Space →L[ℂ] σ.Space))
    (Ψ : ∀ x, Whittaker.functionals (U.map c.inc) (c.imageCharacter χ) (c.induction P σ x D)) : Prop where
  chamber : ∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t, ∀ F : c.induced P σ x D,
    let K := fun n : a.domain => ω (F.val ((c.inc n.val)⁻¹ * c.inc a.long)) *
      (χ (Subgroup.inclusion a.le n) : ℂ)⁻¹
    Integrable K a.μ ∧ (∫ n, K n ∂a.μ) = (Ψ x).val F
  analytic : ∀ p : ℂ → P.ComplexDual, ParameterLine p → ∀ f : ∀ z, c.induced P σ (p z) D,
    (∀ b, Flat σ p (fun z => c.res _ D b (f z))) →
      AnalyticOnNhd ℂ (fun z => (Ψ (p z)).val (f z)) Set.univ

variable {Ψ Ψ' : ∀ x, Whittaker.functionals (U.map c.inc) (c.imageCharacter χ) (c.induction P σ x D)}
  {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)}

theorem fullJacquet_pull (c : Component H G) (D : Option (σ.Space →L[ℂ] σ.Space))
    (h : EntireJacquet a χ σ ω Φ) : c.FullJacquet a χ σ ω D (fun x => c.pull D (Φ x)) := by
  obtain ⟨t, ht⟩ := h.restrict
  refine ⟨⟨t, ?_⟩, fun p hp f hf => h.analytic p hp _ (hf false)⟩
  intro x hx F
  have hp : ParameterLine (fun _ => x) := ⟨x, 0, by funext z; rw [smul_zero, add_zero]⟩
  exact c.pull_integral D (ht _ hp ⟨0, hx⟩) (z := 0) hx F

theorem FullJacquet.unique (h : c.FullJacquet a χ σ ω D Ψ) (h' : c.FullJacquet a χ σ ω D Ψ')
    (hr : c.Reflects σ D) : Ψ = Ψ' := by
  obtain ⟨t, ht⟩ := h.chamber
  obtain ⟨u, hu⟩ := h'.chamber
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate (max t u)
  funext x
  let p := fun z : ℂ => x + z • (y - x)
  have hp : ParameterLine p := ⟨x, y - x, rfl⟩
  have h0 : p 0 = x := by unfold p; rw [zero_smul, add_zero]
  have h1 : p 1 ∈ P.positiveConeTranslate (max t u) := by
    simpa only [p, one_smul, add_sub_cancel] using hy
  rw [← h0]
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  obtain ⟨f, hf, hflat⟩ := hr.flat_lift p F
  have he : (Ψ (p 0)).val (f 0) = (Ψ' (p 0)).val (f 0) := by
    apply (h.analytic p hp f hflat).eqOn_of_preconnected_of_eventuallyEq
      (h'.analytic p hp f hflat) isPreconnected_univ (Set.mem_univ 1) _ (Set.mem_univ 0)
    filter_upwards [((P.isOpen_positiveConeTranslate _).preimage hp.continuous).mem_nhds
      (show (1 : ℂ) ∈ p ⁻¹' P.positiveConeTranslate (max t u) from h1)] with z hz
    have hm : p z ∈ P.positiveConeTranslate (max t u) := hz
    exact (ht _ (fun α ha H hH => lt_of_le_of_lt (le_max_left t u) (hm α ha H hH)) (f z)).2.symm.trans
      (hu _ (fun α ha H hH => lt_of_le_of_lt (le_max_right t u) (hm α ha H hH)) (f z)).2
  rwa [hf] at he

theorem FullJacquet.eq_pull (h : c.FullJacquet a χ σ ω D Ψ) (hr : c.Reflects σ D)
    (ho : EntireJacquet a χ σ ω Φ) : Ψ = fun x => c.pull D (Φ x) :=
  h.unique (c.fullJacquet_pull D ho) hr

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
