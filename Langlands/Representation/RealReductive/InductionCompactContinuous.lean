import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InducedRepresentation
import Mathlib.MeasureTheory.Measure.Prod

/-! # Continuous compact representatives of finite vectors -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Langlands.FiniteVectors

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "K" => R.maximalCompact
local notation "μK" => R.maximalCompactHaar
local notation "V" => P.normalizedInductionSpace σ ν
local notation "LpK" => Lp σ.Space 2 μK

/-- In the compact picture, restriction to the maximal compact acts by
left translation of the almost-everywhere representatives. -/
theorem ae_normalizedInductionRep_compact (k : K) (f : V) :
    ((P.normalizedInductionRep σ ν k f : V) : LpK) =ᵐ[μK]
      fun x : K => (f : LpK) (k⁻¹ * x) := by
  have hk := measurePreserving_mul_left μK k⁻¹
  let T := (Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (k⁻¹ * ·) hk).toContinuousLinearMap
  let j := (V).subtypeL
  have heq : j.comp (P.normalizedInductionRep σ ν k) = T.comp j := by
    apply ContinuousLinearMap.ext
    apply congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
      (j.comp (P.normalizedInductionRep σ ν k)).continuous (T.comp j).continuous _)
    funext F
    change (P.normalizedInductionRep σ ν k (P.normalizedInductionEmbed σ ν F) : LpK) =
      T (P.normalizedInductionEmbed σ ν F : LpK)
    rw [P.normalizedInductionRep_embed, P.coe_normalizedInductionEmbed, P.coe_normalizedInductionEmbed]
    apply Lp.ext
    filter_upwards [P.coeFn_normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν k F),
      Lp.coeFn_compMeasurePreserving (P.normalizedInductionRestrict σ ν F) hk,
      hk.quasiMeasurePreserving.ae (P.coeFn_normalizedInductionRestrict σ ν F)] with x h₁ h₂ h₃
    change _ = Lp.compMeasurePreserving (k⁻¹ * ·) hk (P.normalizedInductionRestrict σ ν F) x
    exact h₁.trans (h₃.symm.trans h₂.symm)
  have he := DFunLike.congr_fun heq f
  change (P.normalizedInductionRep σ ν k f : LpK) = T (f : LpK) at he
  rw [he]
  exact Lp.coeFn_compMeasurePreserving (f : LpK) hk

/-- An induced vector with a continuous representative satisfies its compact
covariance pointwise. -/
theorem isCompactCovariant_of_toLp_eq (f : V) (ψ : C(K, σ.Space))
    (hψ : ContinuousMap.toLp 2 μK ℂ ψ = (f : LpK)) :
    P.IsCompactCovariant σ ψ := by
  intro k m hmK hmM
  let mK : K := ⟨m, hmK⟩
  have hψae := ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) ψ
  rw [hψ] at hψae
  have hcov := (mem_normalizedInductionCompact_iff (f : LpK)).mp
    (P.normalizedInductionSpace_le_compact σ ν f.property) mK hmM
  have he : (fun x : K => ψ (x * mK)) =ᵐ[μK]
      fun x => σ.action ⟨m, hmM⟩⁻¹ (ψ x) := by
    filter_upwards [(R.measurePreserving_mul_right_maximalCompactHaar mK).quasiMeasurePreserving.ae
      hψae, hψae, hcov]
      with x h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans (congrArg (σ.action ⟨m, hmM⟩⁻¹) h₂))
  exact congrFun (Measure.eq_of_ae_eq he (ψ.continuous.comp (continuous_id.mul continuous_const))
    ((σ.action ⟨m, hmM⟩⁻¹).continuous.comp ψ.continuous)) k

set_option maxHeartbeats 600000 in
/-- A finite vector in the compact \(L^2\) realization has a continuous
covariant representative. Fubini gives a point at which the basis expansion
of its translates determines the representative. -/
theorem exists_continuousMap_toLp_of_compactFinite (f : V)
    (hf : IsFiniteVector
      ((Langlands.Archimedean.linearRepresentation (P.normalizedInductionRep σ ν)).comp
        R.maximalCompact.subtype) f) :
    ∃ ψ : C(K, σ.Space), ContinuousMap.toLp 2 μK ℂ ψ = (f : LpK) ∧
      P.IsCompactCovariant σ ψ := by
  classical
  let ρ : Representation ℂ K V :=
    (Langlands.Archimedean.linearRepresentation (P.normalizedInductionRep σ ν)).comp
      R.maximalCompact.subtype
  let S := orbitSpan ρ f
  have : FiniteDimensional ℂ S := hf
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let B := Module.finBasis ℂ S
  let incl : S →ₗ[ℂ] LpK := (V).subtype.comp S.subtype
  let fB (i : Fin (Module.finrank ℂ S)) : LpK := incl (B i)
  let act (q : G × V) : V := P.normalizedInductionRep σ ν q.1 q.2
  let arg (k : K) : G × V := (↑(k⁻¹), f)
  have hact : Continuous act := P.isContinuousRepresentation_normalizedInductionRep σ ν
  have harg : Continuous arg :=
    (continuous_subtype_val.comp continuous_inv).prodMk continuous_const
  have hcomp : Continuous (act ∘ arg) := hact.comp harg
  let orbit (k : K) : S :=
    ⟨(act ∘ arg) k, action_mem_orbitSpan ρ k⁻¹ f⟩
  have horbit : Continuous orbit := hcomp.subtype_mk _
  let c (i : Fin (Module.finrank ℂ S)) : K → ℂ := B.coord i ∘ orbit
  have hc (i : Fin (Module.finrank ℂ S)) : Continuous (c i) := by
    have hcoord : Continuous (B.coord i) :=
      LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ) (E := S) (F' := ℂ) (B.coord i)
    exact hcoord.comp horbit
  let b (k y : K) := ∑ i, c i k • fB i y
  have hb (k : K) : b k =ᵐ[μK] fun y => (f : LpK) (k * y) := by
    have hsum : ∑ i, c i k • fB i = incl (orbit k) := by
      simpa only [map_sum, map_smul, c, Function.comp_apply, Module.Basis.coord_apply, fB] using
        congrArg incl (B.sum_repr (orbit k))
    have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i k • fB i)
    rw [hsum] at he
    have hsmul : ∀ᵐ y ∂μK, ∀ i, (c i k • fB i : LpK) y = c i k • fB i y :=
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i k) (fB i))
    have htrans : incl (orbit k) =ᵐ[μK] fun y => (f : LpK) (k * y) := by
      simpa only [incl, orbit, act, arg, LinearMap.comp_apply, Submodule.subtype_apply,
        Function.comp_apply, inv_inv] using P.ae_normalizedInductionRep_compact σ ν k⁻¹ f
    filter_upwards [he, hsmul, htrans] with y hy hsmul htrans
    calc
      b k y = ∑ i, (c i k • fB i : LpK) y :=
        Finset.sum_congr rfl fun i _ => (hsmul i).symm
      _ = incl (orbit k) y := hy.symm
      _ = (f : LpK) (k * y) := htrans
  have hmb : StronglyMeasurable fun q : K × K => b q.1 q.2 := by
    have hterm (i : Fin (Module.finrank ℂ S)) :
        StronglyMeasurable fun q : K × K => c i q.1 • fB i q.2 :=
      ((hc i).stronglyMeasurable.comp_measurable measurable_fst).smul
        ((Lp.stronglyMeasurable (fB i)).comp_measurable measurable_snd)
    convert Finset.stronglyMeasurable_sum Finset.univ (fun i _ => hterm i) using 1
    funext q
    simp only [b, Finset.sum_apply]
  have hmf : StronglyMeasurable fun q : K × K => (f : LpK) (q.1 * q.2) :=
    (Lp.stronglyMeasurable (f : LpK)).comp_measurable (measurable_fst.mul measurable_snd)
  obtain ⟨y, hy⟩ := ((Measure.ae_ae_comm (μ := μK) (ν := μK) (hmb.measurableSet_eq_fun hmf)).mp
    (Filter.Eventually.of_forall hb)).exists
  let ψ : C(K, σ.Space) := ⟨fun x => b (x * y⁻¹) y,
    continuous_finsetSum _ fun i _ =>
      ((hc i).comp (continuous_id.mul continuous_const)).smul continuous_const⟩
  have he : ContinuousMap.toLp 2 μK ℂ ψ = (f : LpK) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ) ψ,
      (R.measurePreserving_mul_right_maximalCompactHaar y⁻¹).quasiMeasurePreserving.ae hy]
      with x h₁ h₂
    rw [h₁]
    simpa only [ψ, ContinuousMap.coe_mk, inv_mul_cancel_right] using h₂
  exact ⟨ψ, he, P.isCompactCovariant_of_toLp_eq σ ν f ψ he⟩

end Langlands.RealReductive.ParabolicPair
