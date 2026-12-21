import Langlands.Analysis.HilbertDensityCriteria
import Langlands.Covering.KazhdanPatterson.KPCoverBlockTwist
import Langlands.Covering.KazhdanPatterson.KPLinearBlockTwist

/-! # Generation of Hilbert models from their fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Langlands.KazhdanPatterson
open Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section General
variable {G : Type*} [Group G] {π : Representation ℂ G H} {σ : Representation ℂ G F}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- An injective intertwiner to the pointwise action on square-integrable
functions. Null sets in the intertwining condition may depend on both inputs. -/
def IsKPPointwiseModel (ν : Measure X) (π : Representation ℂ G H) (σ : Representation ℂ G F) : Prop :=
  ∃ I : H →L[ℂ] Lp F 2 ν, Function.Injective I ∧
    ∀ g w, I (π g w) =ᵐ[ν] fun x => σ g (I w x)

omit [CompleteSpace H] in
private theorem inner_shift (hπ : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ) (g : G) (x y : H) :
    ⟪π g x,y⟫_ℂ = ⟪x,π g⁻¹ y⟫_ℂ := by
  have e : π g (π g⁻¹ y) = y := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  simpa only [e] using hπ g x (π g⁻¹ y)

/-- Generation passes from a unitary fibre to any unitary representation
admitting a pointwise model, independently of its multiplicity. -/
theorem IsKPGeneratedBy.pointwise (h : IsKPGeneratedBy σ ρ) (hI : IsKPPointwiseModel ν π σ)
    (hπ : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hσ : ∀ g x y, ⟪σ g x,σ g y⟫_ℂ = ⟪x,y⟫_ℂ) : IsKPGeneratedBy π ρ := by
  obtain ⟨I,hi,he⟩ := hI
  intro Q hQ hmem
  have hind (s : Set X) (hs : MeasurableSet s) (hν : ν s ≠ ∞) (y : F) :
      I.adjoint (indicatorConstLp 2 hs hν y) ∈ Q := by
    let T : F →L[ℂ] H := I.adjoint.comp (indicatorConstLpCLM hs hν (by norm_num) (by norm_num))
    have ht (g : G) (v : F) : T (σ g v) = π g (T v) := by
      apply ext_inner_right ℂ
      intro w
      rw [inner_shift hπ]
      simp only [T, ContinuousLinearMap.comp_apply, indicatorConstLpCLM_apply,
        ContinuousLinearMap.adjoint_inner_left, L2.inner_indicatorConstLp_eq_setIntegral_inner]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (he g⁻¹ w)] with x hx
      rw [hx,inner_shift hσ]
    have hc : IsClosed (Q.comap T.toLinearMap : Set F) := hQ.preimage T.continuous
    have hall := h _ hc (fun J z => by
      let L : ρ.IntertwiningMap π := LinearMap.intertwiningMap_of_isIntertwiningMap ρ π
        (T.toLinearMap.comp J.toLinearMap) fun g x => by
          change T (J (ρ g x)) = π g (T (J x))
          rw [J.isIntertwining, ht]
      exact hmem L z)
    exact hall.ge (Submodule.mem_top (x := y))
  have hAdj (z : Lp F 2 ν) : I.adjoint z ∈ Q := by
    refine Lp.induction (by norm_num) (motive := fun y => I.adjoint y ∈ Q) ?_ ?_ ?_ z
    · intro y s hs hν
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact hind s hs hν.ne y
    · intro f g hf hg _ h1 h2
      rw [map_add]
      exact Q.add_mem h1 h2
    · exact hQ.preimage I.adjoint.continuous
  let : CompleteSpace Q := hQ.completeSpace_coe
  apply (Submodule.orthogonal_eq_bot_iff).mp
  apply bot_unique
  intro w hw
  change w = 0
  have heq := Submodule.inner_left_of_mem_orthogonal (hAdj (I w)) hw
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at heq
  exact hi (heq.trans (map_zero I).symm)

end General

section Linear
open Langlands.BaseChange
variable {p : ℕ} [Fact p.Prime] {L : PadicField.{0} p} {r : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : KPLinearBlockTwist L r E}

theorem KPLinearBlockTwist.Generates.pointwise {t : E}
    {π : Representation ℂ (GeneralLinear (r+1) L.Carrier) H}
    {σ : Representation ℂ (GeneralLinear (r+1) L.Carrier) F}
    (h : D.Generates t σ) (hI : IsKPPointwiseModel ν π σ)
    (hπ : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hσ : ∀ g x y, ⟪σ g x,σ g y⟫_ℂ = ⟪x,y⟫_ℂ) : D.Generates t π := by
  obtain ⟨V,a,b,ρ,hs,hq,hg⟩ := h
  exact ⟨V,a,b,ρ,hs,hq,hg.pointwise hI hπ hσ⟩

end Linear

namespace KPTraceCoverData.CoverBlockTwist
open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (IsUniformizingElement)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} {C : KPTraceCoverData hζ (r + 1) c}
  {v : HeightOneSpectrum (𝓞 K)}
  {hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
  {hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : C.CoverBlockTwist v hv E ϖ}
set_option quotPrecheck false
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

theorem Generates.pointwise {t : E} {π : Representation ℂ G H} {σ : Representation ℂ G F}
    (h : T.Generates hϖ t σ) (hI : IsKPPointwiseModel ν π σ)
    (hπ : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hσ : ∀ g x y, ⟪σ g x,σ g y⟫_ℂ = ⟪x,y⟫_ℂ) : T.Generates hϖ t π := by
  obtain ⟨V,a,b,τ,ha,hd,x,χ,hε,m,ω,Y,J,hJ,hχ,hg,hm⟩ := h
  exact ⟨V,a,b,τ,ha,hd,x,χ,hε,m,ω,Y,J,hJ,hχ,hg.pointwise hI hπ hσ,hm⟩

end KPTraceCoverData.CoverBlockTwist
end Langlands.KazhdanPatterson
