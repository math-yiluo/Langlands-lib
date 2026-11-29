import Langlands.Global.RankinSelberg.RealSmoothWhittakerEvaluation
import Langlands.Representation.Archimedean.SmoothBanachRestriction
import Langlands.Representation.Archimedean.SmoothHilbertTransposePairingReduction

/-! # Closed smooth inclusions of real standard function models -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Topology
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open DerivativeSmoothVectors

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

variable {r : ℕ}

local notation "N" => r + 1
local notation "I" => matrixModel ℝ N
local notation "G" => Langlands.GeneralLinear N ℝ
local notation:max "V" ds:max => Automorphic.realStandardKFinite N ds
local notation:max "R" ds:max => RealStandardCompactBanach.representation (n := N) ds
local notation:max "D" ds:max => DerivativeSmoothVectors I (R ds)

/-- The inclusion of compact-finite vectors into the genuine smooth carrier. -/
abbrev ofCompactFinite (ds : List RealBlock) : V ds →ₗ[ℂ] D ds :=
  (smoothKFinite ℝ N (R ds)).subtype.comp (compactFiniteEquiv ds).toLinearMap

private theorem denseRange_compactEmbed (ds : List RealBlock) :
    DenseRange (fun f : V ds => embed ds ⟨f.val, f.property.1⟩) := by
  let a := derivativeCLM I (R ds) []
  have hA : DenseRange a := by
    apply (denseRange_embed ds).mono
    rintro _ ⟨f, rfl⟩
    exact ⟨derivativeEquiv ds f, toSmooth_derivativeEquiv ds f⟩
  have hd := hA.comp (denseRange_compactFiniteEquiv (r := r) ds) a.continuous
  convert hd using 1
  funext f
  rw [Function.comp_apply, compactFiniteEquiv_val]
  exact (toSmooth_derivativeEquiv ds ⟨f.val, f.property.1⟩).symm

variable (r) in
/-- An inclusion of compact-finite standard functions extends to a closed
embedding of the corresponding genuine smooth carriers. -/
def RealStandardSmoothInclusionStatement : Prop :=
  ∀ (ds es : List RealBlock) (h : V ds ≤ V es),
    ∃ J : D ds →L[ℂ] D es, IsClosedEmbedding J ∧
      (∀ g : G, ∀ v, J (DerivativeSmoothVectors.representation I (R ds) g v) =
        DerivativeSmoothVectors.representation I (R es) g (J v)) ∧
      ∀ f : V ds, J (ofCompactFinite ds f) = ofCompactFinite es (Submodule.inclusion h f)

set_option maxHeartbeats 550000 in
theorem realStandardSmoothInclusion : RealStandardSmoothInclusionStatement r := by
  intro ds es h
  have hW : closureSubmodule (n := N) ds ≤ closureSubmodule (n := N) es := by
    intro v hv
    let S := (Subtype.val : Carrier N ds → C(Matrix.unitaryGroup (Fin N) ℝ, ℂ)) ⁻¹'
      (closureSubmodule (n := N) es : Set C(Matrix.unitaryGroup (Fin N) ℝ, ℂ))
    have hS : IsClosed S := (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
    have hsub : Set.range (fun f : V ds => embed ds ⟨f.val, f.property.1⟩) ⊆ S := by
      rintro _ ⟨f, rfl⟩
      exact (embed es ⟨f.val, (h f.property).1⟩).property
    exact closure_minimal hsub hS (denseRange_compactEmbed ds ⟨v, hv⟩)
  let j : Carrier N ds →L[ℂ] Carrier N es :=
    ⟨Submodule.inclusion hW, continuous_subtype_val.subtype_mk _⟩
  have hj (g : G) (v : Carrier N ds) : j ((R ds) g v) = (R es) g (j v) := by
    have he := (denseRange_compactEmbed ds).equalizer (j.continuous.comp ((R ds) g).continuous)
      (((R es) g).continuous.comp j.continuous) (funext fun (f : V ds) => by
        let f₀ : realStandardModule N ds := ⟨f.val, f.property.1⟩
        let f₁ : realStandardModule N es := ⟨f.val, (h f.property).1⟩
        change j ((R ds) g (embed ds f₀)) = (R es) g (j (embed ds f₀))
        rw [show j (embed ds f₀) = embed es f₁ from rfl, representation_embed, representation_embed]
        apply Subtype.ext
        ext k
        rfl)
    exact congrFun he v
  let J := SmoothIntertwiner.derivativeMap I (R ds) (R es) j hj
  have hα : IsClosedEmbedding (derivativeCoordinates I (R ds)) :=
    ⟨isEmbedding_derivativeCoordinates I (R ds),
      isClosed_range_derivativeCoordinates_units (R ds) (isContinuousRepresentation ds)⟩
  have hjc : IsClosedEmbedding j :=
    (show Isometry j from fun _ _ => rfl).isUniformEmbedding.isClosedEmbedding
  have he : derivativeCoordinates I (R es) ∘ J =
      (fun f : List (Matrix (Fin N) (Fin N) ℝ) → Carrier N ds => fun Xs => j (f Xs)) ∘
        derivativeCoordinates I (R ds) := by
    funext v Xs
    exact SmoothIntertwiner.derivativeCoordinates_derivativeMapLinear I (R ds) (R es) j hj v Xs
  have hJ : IsClosedEmbedding J := IsClosedEmbedding.of_comp
    (isEmbedding_derivativeCoordinates I (R es)) (he.symm ▸ (IsClosedEmbedding.piMap fun _ => hjc).comp hα)
  refine ⟨J, hJ, ?_, ?_⟩
  · intro g v
    apply (toSmooth I (R es)).injective
    exact SmoothIntertwiner.map_smoothRepresentation I (R ds) (R es) j hj g (toSmooth I (R ds) v)
  · intro f
    apply (derivativeCLM_nil_injective ℝ N (R es))
    have hε := SmoothIntertwiner.derivativeCoordinates_derivativeMapLinear I (R ds) (R es) j hj
      (ofCompactFinite ds f) []
    change derivativeCLM I (R es) [] (J (ofCompactFinite ds f)) =
      j (derivativeCLM I (R ds) [] (ofCompactFinite ds f)) at hε
    rw [hε]
    simp only [ofCompactFinite, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      compactFiniteEquiv_val, derivativeCLM_apply, iteratedLieDerivative_nil, toSmooth_derivativeEquiv]
    rfl

/-- A continuous map whose compact-finite restriction factors through a
closed smooth inclusion admits a continuous factorization through it. -/
theorem exists_smoothFactor_of_compactFinite {as ds es : List RealBlock}
    (A : D as →L[ℂ] D es) (J : D ds →L[ℂ] D es) (hJ : IsClosedEmbedding J)
    (A₀ : V as →ₗ[ℂ] V ds)
    (h : ∀ f, A (ofCompactFinite as f) = J (ofCompactFinite ds (A₀ f))) :
    ∃ T : D as →L[ℂ] D ds,
      (∀ x, J (T x) = A x) ∧ ∀ f, T (ofCompactFinite as f) = ofCompactFinite ds (A₀ f) := by
  have hm : ∀ x, A x ∈ J.toLinearMap.range := by
    have hc : IsClosed (A ⁻¹' Set.range J) := hJ.isClosed_range.preimage A.continuous
    have hd : Set.range (ofCompactFinite (r := r) as) ⊆ A ⁻¹' Set.range J := by
      rintro _ ⟨f, rfl⟩
      exact ⟨_, (h f).symm⟩
    exact fun x => closure_minimal hd hc ((denseRange_compactFiniteEquiv (r := r) as) x)
  let e := LinearEquiv.ofInjective J.toLinearMap hJ.injective
  let L := e.symm.toLinearMap.comp (A.toLinearMap.codRestrict J.toLinearMap.range hm)
  have hL (x : D as) : J (L x) = A x :=
    congrArg Subtype.val (e.apply_symm_apply (A.toLinearMap.codRestrict J.toLinearMap.range hm x))
  have hc : Continuous L := hJ.isEmbedding.continuous_iff.mpr (by simpa only [Function.comp_def, hL] using A.continuous)
  exact ⟨⟨L, hc⟩, hL, fun f => hJ.injective ((hL _).trans (h f))⟩

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
