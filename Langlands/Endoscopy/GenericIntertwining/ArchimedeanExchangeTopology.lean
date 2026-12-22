import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviExchange
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTopology

/-! Smooth families in the induction model of two exchanged summands. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive
open scoped _root_.InnerProductSpace _root_.Topology

universe u v w d
variable {T : Type*} [TopologicalSpace T]
section Family
variable {L : Type*} [Group L] [TopologicalSpace L] {ι : Type*}
  {δ : ι → Multiplicative ℝ →* L} {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] {f g : T → L → E}

theorem SmoothFamily.post (hf : SmoothFamily δ f) (hs : ∀ t, IsSmoothAlong δ (f t))
    (A : E →L[ℂ] U) : SmoothFamily δ (fun t => A ∘ f t) := by
  intro w
  have he (t : T) : iteratedRightDerivative δ w (A ∘ f t) = A ∘ iteratedRightDerivative δ w (f t) := by
    obtain ⟨D,h₀,_,hd⟩ := hs t
    rw [iteratedRightDerivative_eq_witness δ D h₀ hd]
    exact iteratedRightDerivative_eq_witness δ (fun l => A ∘ D l) (by simp only [h₀])
      (fun i l x => (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd i l x)) w
  simp only [he]
  exact A.continuous.comp (hf w)

theorem SmoothFamily.sum (hf : SmoothFamily δ f) (hg : SmoothFamily δ g)
    (hs : ∀ t, IsSmoothAlong δ (f t)) (ht : ∀ t, IsSmoothAlong δ (g t)) :
    SmoothFamily δ (fun t => f t + g t) := by
  intro w
  have he (t : T) : iteratedRightDerivative δ w (f t + g t) =
      iteratedRightDerivative δ w (f t) + iteratedRightDerivative δ w (g t) := by
    obtain ⟨D,h₀,_,hd⟩ := hs t
    obtain ⟨D',h₀',_,hd'⟩ := ht t
    rw [iteratedRightDerivative_eq_witness δ D h₀ hd, iteratedRightDerivative_eq_witness δ D' h₀' hd']
    exact iteratedRightDerivative_eq_witness δ (fun l => D l + D' l) (by simp only [h₀,h₀'])
      (fun i l x => (hd i l x).add (hd' i l x)) w
  simp only [he, Pi.add_apply]
  exact (hf w).add (hg w)
end Family

namespace Realized
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {c : Component H G}
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (π : HilbertRepresentation.{w,d} (r.fullLevi P hp))
  {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (ν : P.ComplexDual) (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
  (hν : (r.selfOuter P hp).parameter ν = ν) {ξ : P.ComplexDual}
  (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)
local notation "D" => HilbertRepresentation.action π (Component.ε (leviCharts r P hp))
local notation "σ" => onZero (part (leviCharts r P hp) π hV)
local notation "J" => exchange r P hp π hV ν hex hν hξ
local notation "γ" => S.coverOneParameter (MonoidHom.id H)

theorem family_exchange (F : T → r.fullSections P hp π ν) :
    SmoothFamily (c.curves γ) (fun t => (F t).val) ↔
      SmoothFamily (c.curves γ) (fun t => ((J) (F t)).val) := by
  rw [c.family_iff, c.family_iff]
  constructor
  · intro h a
    exact (h a).post (fun t => ((F t).property.1 a).1) (r.project P hp π hV)
  · intro h a
    let f (b : Bool) (t : T) (x : H) : V := ((J) (F t)).val (c.chart b x)
    have hf (b) : SmoothFamily γ (f b) := h b
    have hs (b t) : IsSmoothAlong γ (f b t) := (((J) (F t)).property.1 b).1
    let B := (D).comp V.subtypeL
    have he : (fun t => (F t).val ∘ c.chart a) =
        fun t => (V.subtypeL ∘ f a t) + (fun x => B (f (!a) t (c.τ x))) := by
      funext t x
      have hi := congrArg (fun y => y.val (c.chart a x)) ((J).symm_apply_apply (F t))
      dsimp only at hi
      rw [r.exchange_inverse P hp π hV hex ν hν hξ, c.chart_ε] at hi
      exact hi.symm
    rw [he]
    refine ((hf a).post (hs a) V.subtypeL).sum
      ((r.selfOuter P hp).family_pull B (hs (!a)) (hf (!a))) ?_
      (fun t => ((r.selfOuter P hp).smooth_pull B (hs (!a) t)).1)
    intro t
    obtain ⟨D',h₀,hc,hd⟩ := hs a t
    exact ⟨fun l => V.subtypeL ∘ D' l, by simp only [h₀],
      fun l => V.subtypeL.continuous.comp (hc l),
      fun i l x => (V.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd i l x)⟩

/-- The topology from either chosen coordinate is tested by joint continuity
of the actual full section derivatives. -/
theorem continuous_exchange_iff (hu : (σ).IsUnitary) (F : T → r.fullSections P hp π ν) :
    Continuous[inferInstance, c.topology (σ) (ν + ξ) none] ((J) ∘ F) ↔
      SmoothFamily (c.curves γ) (fun t => (F t).val) := by
  rw [continuous_iff_joint hu]
  exact (r.family_exchange P hp π hV ν hex hν hξ F).symm

/-- Transport the topology of the two independent charts. -/
@[instance_reducible] def exchangeTopology (hex : V.map (D).toLinearMap = Vᗮ)
    (hν : (r.selfOuter P hp).parameter ν = ν) (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ) :
    TopologicalSpace (r.fullSections P hp π ν) :=
  TopologicalSpace.induced (r.exchange P hp π hV ν hex hν hξ) (c.topology (σ) (ν + ξ) none)

theorem exchangeTopology_iff (hu : (σ).IsUnitary) (F : T → r.fullSections P hp π ν) :
    Continuous[inferInstance, r.exchangeTopology P hp π hV ν hex hν hξ] F ↔
      SmoothFamily (c.curves γ) (fun t => (F t).val) := by
  let : TopologicalSpace ↥(c.induced P (σ) (ν + ξ) none) := c.topology (σ) (ν + ξ) none
  exact continuous_induced_rng.trans (r.continuous_exchange_iff P hp π hV ν hex hν hξ hu F)

end Realized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
