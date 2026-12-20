import Langlands.Endoscopy.GenericIntertwining.BlockJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.CellSection
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Multiplicity
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Convergence

/-!
# Holomorphic Jacquet families for tempered GL blocks

Assembly of `BlockModels.JacquetExistence`: at each parameter choose a Whittaker functional
extending the Jacquet integral; the cell test section normalizes it, multiplicity one and the
compact-model analyticity criterion make it analytic on flat families, and ordinary
convergence identifies it with the integral on a half-space along every decreasing line.
See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker MeasureTheory
open Jacquet.Localization BlockLine Filter

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local notation "T₀" => F.canonicalTopologicalData

variable {N : ℕ} (B : BlockShape N) (π : Blocks.{u, v} F.canonicalTopologicalData B)

section Flat

/-- Transport between parameters in the compact picture is transitive. -/
theorem extendParameterEquiv_comp_apply (a b c : Fin B.length → ℂ) (f : induced T₀ B π a) :
    extendParameterEquiv π b c (extendParameterEquiv π a b f) = extendParameterEquiv π a c f := by
  apply compactRestriction_injective (π := π) c
  simp only [compactRestriction_extendParameterEquiv]

variable {r : ℂ → Fin B.length → ℂ}

/-- A flat family of standard sections has constant compact restriction in the induced
model. -/
theorem compactRestriction_source_symm_of_flat
    {f : ∀ z, (standard F B).sections (leviAction F B π (r z))}
    (hf : Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z)) f)
    (z : ℂ) :
    compactRestriction ((source F B π (r z)).symm (f z)) =
      compactRestriction ((source F B π (r 0)).symm (f 0)) := by
  have he (t : ℂ) (k : maximalCompact T₀ N) :
      compactRestriction ((source F B π (r t)).symm (f t)) k =
        (standard F B).eval (leviAction F B π (r t)) (f t) k := by
    change inducedEval ((source F B π (r t)).symm (f t)) k = _
    rw [← source_eval, Representation.Equiv.apply_symm_apply]
  funext k
  rw [he, he]
  exact hf z k k.property

/-- Transport from parameter zero followed by the source equivalence is flat. -/
theorem flat_source_extendParameterEquiv (r : ℂ → Fin B.length → ℂ) (v : induced T₀ B π 0) :
    Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z))
      (fun z => source F B π (r z) (extendParameterEquiv π 0 (r z) v)) := by
  intro z k hk
  have he (t : ℂ) : inducedEval (extendParameterEquiv π 0 (r t) v) k = inducedEval v k :=
    congrFun (compactRestriction_extendParameterEquiv 0 (r t) v) ⟨k, hk⟩
  exact (source_eval F B π _ _ k).trans ((he z).trans
    ((he 0).symm.trans (source_eval F B π _ _ k).symm))

/-- Every flat family is the transport of one compact-picture section. -/
theorem eq_source_extendParameterEquiv_of_flat
    {f : ∀ z, (standard F B).sections (leviAction F B π (r z))}
    (hf : Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z)) f)
    (z : ℂ) :
    f z = source F B π (r z) (extendParameterEquiv π 0 (r z)
      (extendParameterEquiv π (r 0) 0 ((source F B π (r 0)).symm (f 0)))) := by
  have h : (source F B π (r z)).symm (f z) = extendParameterEquiv π 0 (r z)
      (extendParameterEquiv π (r 0) 0 ((source F B π (r 0)).symm (f 0))) := by
    apply compactRestriction_injective (π := π) (r z)
    rw [compactRestriction_source_symm_of_flat F B π hf z, compactRestriction_extendParameterEquiv,
      compactRestriction_extendParameterEquiv]
  rw [← h, Representation.Equiv.apply_symm_apply]

/-- Every section at the base point of a line extends to a flat family. -/
theorem exists_flat_lift (r : ℂ → Fin B.length → ℂ)
    (f₀ : (standard F B).sections (leviAction F B π (r 0))) :
    ∃ f : ∀ z, (standard F B).sections (leviAction F B π (r z)),
      Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z)) f ∧
        f 0 = f₀ := by
  let b := extendParameterEquiv π (r 0) 0 ((source F B π (r 0)).symm f₀)
  refine ⟨fun z => source F B π (r z) (extendParameterEquiv π 0 (r z) b),
    flat_source_extendParameterEquiv F B π r b, ?_⟩
  have h : extendParameterEquiv π 0 (r 0) b = (source F B π (r 0)).symm f₀ := by
    rw [extendParameterEquiv_comp_apply]
    apply compactRestriction_injective (π := π) (r 0)
    rw [compactRestriction_extendParameterEquiv]
  change source F B π (r 0) (extendParameterEquiv π 0 (r 0) b) = f₀
  rw [h, Representation.Equiv.apply_symm_apply]

end Flat

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- A family of Whittaker functionals extending the Jacquet integral at every parameter is a
holomorphic Jacquet family. -/
theorem jacquetFamily_of_extends
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) (hω0 : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s)))
    (hΩ : ∀ s (f : (standard F B).sections (leviAction F B π s)),
      Integrable (cellIntegrand F B π μ ψ ω s f) (jacquetCell F B μ).μ →
        (Ω s).val f = ∫ n, cellIntegrand F B π μ ψ ω s f n ∂(jacquetCell F B μ).μ) :
    JacquetFamily F B π ψ μ ω Ω := by
  obtain ⟨b, hb⟩ := exists_normalizedCellSection F B ψ π μ hω0
  have hnorm (t : Fin B.length → ℂ) :
      (Ω t).val (source F B π t (extendParameterEquiv π 0 t b)) = 1 :=
    (hΩ t _ (hb t).1).trans (hb t).2
  have hanalytic (r : ℂ → Fin B.length → ℂ) (hr : ∀ z, AnalyticAt ℂ r z)
      (f : ∀ z, (standard F B).sections (leviAction F B π (r z)))
      (hf : Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z)) f) :
      AnalyticOnNhd ℂ (fun z => (Ω (r z)).val (f z)) Set.univ := by
    intro z _
    let L : ∀ z, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
        (induced T₀ B π (r z)).representation :=
      fun z => functionalsComap (source F B π (r z)).toIntertwiningMap (Ω (r z))
    have hLb (z : ℂ) : (L z).val (extendParameterEquiv π 0 (r z) b) = 1 := hnorm (r z)
    have hL (z : ℂ) : LinearMap.ker (L z).val ≤ relations (induced T₀ B π (r z)).representation
        (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N) := by
      refine ker_le_relations F B π ψ hπ ω hω0 hω (r z) (L z) ?_
      intro h
      have h1 := hLb z
      rw [h, LinearMap.zero_apply] at h1
      exact zero_ne_one h1
    have ha := analyticAt_flatWhittaker π (isOpen_ker_entrywiseCharacter F ψ N)
      (RankinSelberg.TwoBlockDeformation.unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.isCompact_unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.monotone_unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.exists_mem_unipotentExhaustion F N) r hr L hL b hLb
      (extendParameterEquiv π (r 0) 0 ((source F B π (r 0)).symm (f 0))) z
    convert ha using 1
    funext y
    exact congrArg (Ω (r y)).val (eq_source_extendParameterEquiv_of_flat F B π hf y)
  have hline (s d : Fin B.length → ℂ) (z : ℂ) :
      AnalyticAt ℂ (fun z => s + parameter d z) z :=
    analyticAt_const.add (analyticAt_pi_iff.mpr fun _ => analyticAt_const.mul analyticAt_id)
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    have h1 := hnorm s
    rw [h, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  · intro s d f hf
    exact hanalytic (fun z => s + parameter d z) (hline s d) f hf
  · intro s d hd
    obtain ⟨c, hc⟩ := exists_integrable_jacquet F B π ψ μ ω hπ hω
    let A : Set ℂ := {z | ∀ i j, i < j → c < ((s + parameter d z) i - (s + parameter d z) j).re}
    have hre (i j : Fin B.length) (z : ℂ) :
        ((s + parameter d z) i - (s + parameter d z) j).re =
          (s i - s j).re + ((d i - d j) * z).re := by
      simp only [Pi.add_apply, parameter, Complex.sub_re, Complex.add_re, sub_mul]
      ring
    have hA : ∀ᶠ t : ℝ in atTop, (t : ℂ) ∈ A := by
      simp only [A, Set.mem_ofPred_eq]
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i < j
      · have hpos : 0 < (d i).re - (d j).re := sub_pos.mpr (hd hij)
        filter_upwards [Filter.eventually_gt_atTop ((c - (s i - s j).re) / ((d i).re - (d j).re))]
          with t ht _
        rw [hre]
        have hm : ((d i - d j) * (t : ℂ)).re = ((d i).re - (d j).re) * t := by
          simp [Complex.mul_re]
        rw [hm]
        have := (div_lt_iff₀ hpos).mp ht
        linarith
      · exact Filter.Eventually.of_forall fun t h => absurd h hij
    have hopen : IsOpen A := by
      have he : A = ⋂ i, ⋂ j, ⋂ (_ : i < j),
          {z : ℂ | c < ((s + parameter d z) i - (s + parameter d z) j).re} := by
        ext z
        simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [he]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      refine isOpen_lt continuous_const ?_
      have hfun : (fun z : ℂ => ((s + parameter d z) i - (s + parameter d z) j).re) =
          fun z => (s i - s j).re + ((d i - d j) * z).re := funext (hre i j)
      rw [hfun]
      fun_prop
    obtain ⟨t, ht⟩ := hA.exists
    refine ⟨A, ⟨isCompact_maximalCompact T₀, isOpen_maximalCompact' F, ?_,
      exists_flat_lift F B π (fun z => s + parameter d z), Set.mem_univ 0, isPreconnected_univ,
      isOpen_univ, Set.subset_univ A, hopen, ⟨t, ht⟩, ?_, ?_⟩, hA⟩
    · intro g
      obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T₀ B g
      exact ⟨⟨q, hq⟩, ⟨k, hk⟩, rfl⟩
    · intro z hz f
      have hi := hc (s + parameter d z) hz f
      exact ⟨hi, (hΩ _ f hi).symm⟩
    · intro f hf
      exact hanalytic (fun z => s + parameter d z) (hline s d) f hf

/-- **Holomorphic Jacquet families for tempered GL blocks.** -/
theorem jacquetExistence : JacquetExistence.{u, v} := by
  intro p _ F N B _ _ _ _ π ψ μ _ ω hπ hω0 hω
  choose Ω hΩ using fun s => exists_jacquetFunctional F B π μ ψ s hω
  exact ⟨Ω, jacquetFamily_of_extends F B π ψ μ hπ ω hω0 hω Ω hΩ⟩

end Langlands.Endoscopy.GenericIntertwining.BlockModels
