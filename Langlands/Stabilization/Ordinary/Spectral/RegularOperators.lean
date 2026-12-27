import Langlands.Stabilization.Ordinary.Spectral.CompoundDescent

/-! A sufficient operator criterion for the weighted limits in compound descent. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 180000

open Filter Finset MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v w k r i a b c d e y n p q t x m l

/-- The intertwining weight and the action of one test, varying on a common space. -/
structure RegularOperators (Z : Type p) (H : Type l)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  weight : Z → H →L[ℂ] H
  action : Z → H →L[ℂ] H

namespace RegularOperators

variable {Z : Type p} {H : Type l} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : RegularOperators Z H)

def trace (z : Z) : ℂ := operatorTrace (T.weight z ∘L T.action z)

def Approaches (F : Filter Z) (W S : H →L[ℂ] H) : Prop :=
  Tendsto T.weight F (𝓝 W) ∧ ∃ ε : Z → ℝ, Tendsto ε F (𝓝 0) ∧
    ∀ᶠ z in F, HasTracePairingBound (T.action z - S) (ε z)

theorem trace_limit {F : Filter Z} {W S : H →L[ℂ] H}
    (h : T.Approaches F W S) (hs : IsTraceClass S) :
    Tendsto T.trace F (𝓝 (operatorTrace (W ∘L S))) := by
  obtain ⟨hw, ε, he, hb⟩ := h
  obtain ⟨C, hc⟩ := hs.exists_tracePairingBound
  have hlim : Tendsto (fun z => ‖T.weight z‖ * ε z + ‖T.weight z - W‖ * C) F (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (hw.norm.mul he).add ((tendsto_iff_norm_sub_tendsto_zero.mp hw).mul_const C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with z hz
  have h₁ := isTraceClass_postcomp _ (T.weight z) hz.1
  have h₂ := isTraceClass_postcomp _ (T.weight z - W) hs
  have h₃ := isTraceClass_postcomp _ W hs
  have hid : T.trace z - operatorTrace (W ∘L S) =
      operatorTrace (T.weight z ∘L (T.action z - S)) +
        operatorTrace ((T.weight z - W) ∘L S) := by
    rw [sub_eq_iff_eq_add, ← operatorTrace_add _ _ h₁ h₂,
      ← operatorTrace_add _ _ (isTraceClass_add _ _ h₁ h₂) h₃]
    simp only [trace, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      sub_add_sub_cancel, sub_add_cancel]
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add (hz.2.2 _) (hc.2.2 _))

section Contour

variable {Ω : Type u} [MeasurableSpace Ω] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Conditions for integration over the twist variable. The bound is uniform
near the limit, whereas convergence is required almost everywhere. -/
structure Contour (F : Filter Z) (μ : Measure Ω) (R : Ω → WeightedOperators.{l} V) (f : V) where
  op : ∀ ξ, RegularOperators Z (R ξ).space
  limit : ∀ᵐ ξ ∂μ, (op ξ).Approaches F (R ξ).weight ((R ξ).action f)
  meas : ∀ᶠ z in F, AEStronglyMeasurable (fun ξ => (op ξ).trace z) μ
  majorant : Ω → ℝ
  integrable : Integrable majorant μ
  dominates : ∀ᶠ z in F, ∀ᵐ ξ ∂μ, ∃ c, HasTracePairingBound ((op ξ).action z) c ∧
    ‖(op ξ).weight z‖ * c ≤ majorant ξ

variable {F : Filter Z} {μ : Measure Ω} {R : Ω → WeightedOperators.{l} V} {f : V}
    (C : Contour F μ R f)

def Contour.value (z : Z) : ℂ := ∫ ξ, (C.op ξ).trace z ∂μ

theorem Contour.tendsto [F.IsCountablyGenerated] :
    Tendsto C.value F (𝓝 (∫ ξ, (R ξ).trace f ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun z ξ => (C.op ξ).trace z) C.majorant C.meas ?_ C.integrable ?_
  · filter_upwards [C.dominates] with z hz
    filter_upwards [hz] with ξ hξ
    obtain ⟨c,hc,hm⟩ := hξ
    exact (hc.2.2 ((C.op ξ).weight z)).trans hm
  · filter_upwards [C.limit] with ξ hξ
    exact (C.op ξ).trace_limit hξ ((R ξ).traceClass f)

end Contour

variable {K : Type} [Field K] [NumberField K] {S : LeviSystem K} {B : LeviInputs S}
    {L : B.Level} (D : L.CharacterData.{m,l})

def diagonalTest {M N : S.Levi} (e : M = N) (f : L.Tests N) : L.Tests M := by
  subst N
  exact f

/-- Present a scalar family before passage to the regular limit. -/
def Presents (N M : S.Levi) (π : L.Rep M) (f : L.Tests N) (F : Filter Z) (j : Z → ℂ) : Prop :=
  (∀ h : M < N, ∃ C : Contour F (D.dξ M) (D.op N M h π) f, j =ᶠ[F] C.value) ∧
  (∀ e : M = N, ∃ T : RegularOperators Z π.val.model.P.space,
    T.Approaches F (ContinuousLinearMap.id ℂ _)
      (CentralDatum.Level.action (D.measures M) π (diagonalTest e f)) ∧ j =ᶠ[F] T.trace)

theorem Presents.tendsto {N M : S.Levi} {π : L.Rep M} {f : L.Tests N}
    {F : Filter Z} [F.IsCountablyGenerated] {j : Z → ℂ}
    (h : Presents D N M π f F j) (hMN : M ≤ N) :
    Tendsto j F (𝓝 (D.weighted N M hMN π f)) := by
  rcases hMN.eq_or_lt with e | hlt
  · subst N
    obtain ⟨T,ha,he⟩ := h.2 rfl
    have ht := T.trace_limit ha (D.traceable M π f)
    rw [ContinuousLinearMap.id_comp] at ht
    rw [LeviInputs.Level.SpectralOperators.weighted_self,
      LeviInputs.Level.SpectralOperators.ordinary, CentralDatum.Level.ordinaryTrace_apply]
    exact ht.congr' he.symm
  · obtain ⟨C,he⟩ := h.1 hlt
    rw [LeviInputs.Level.SpectralOperators.weighted_proper _ _ _ hlt,
      LeviInputs.Level.SpectralOperators.proper_apply]
    exact C.tendsto.congr' he.symm

end RegularOperators

namespace CompoundDescent

variable {K : Type} [Field K] [NumberField K] {S : LeviSystem K} {B : LeviInputs S}
    {L : B.Level} (D : L.CharacterData.{m,l}) (M : S.Levi)
    {σ : Type p} [Fintype σ] {A : Tests.{u,v}} {R : Set (σ → ℂ)}
    (Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A R)

/-- Build the regular limit comparison from individual operator presentations
on the support of the ordinary transfer row. -/
def ofOperators (index : Q.Γ ↪o S.Levi)
    (above : ∀ g, M ≤ index g) (covers : ∀ N, M ≤ N → N ∈ Set.range index)
    (ambient : index Q.g = S.ambient)
    (test : ∀ g, L.Tests (index g) →ₗ[ℂ] (Q.B g).Test)
    (lower : ∀ g h (hg : h < g) f, Q.C.cφ h g (test g f) =
      (Q.B h).classOf (test h (D.lift (index g) (index h) (index.lt_iff_lt.mpr hg) f)))
    (δ : L.Rep.{m} M →₀ ℂ)
    (hj : ∀ g f, ∃ j : L.Rep M → (σ → ℂ) → ℂ,
      (∀ π ∈ δ.support, RegularOperators.Presents D (index g) M π f (𝓝[R] 0) (j π)) ∧
      ∀ᶠ z in 𝓝[R] 0, Q.J₀ z g (test g f) = ∑ π ∈ δ.support, δ π * j π z) :
    CompoundDescent D M Q where
  index := index
  above := above
  covers := covers
  ambient := ambient
  test := test
  lower := lower
  delta := δ
  weighted g f := by
    obtain ⟨j,hj,he⟩ := hj g f
    have ht : Tendsto (fun z => ∑ π ∈ δ.support, δ π * j π z) (𝓝[R] 0)
        (𝓝 (∑ π ∈ δ.support, δ π * D.weighted (index g) M (above g) π f)) :=
      tendsto_finsetSum _ fun π hπ =>
        (RegularOperators.Presents.tendsto D (hj π hπ) (above g)).const_mul _
    exact ht.congr' (he.mono fun _ hz => hz.symm)

end CompoundDescent

end Langlands.Stabilization.Ordinary.Spectral
