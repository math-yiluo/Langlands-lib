import Langlands.Covering.KazhdanPatterson.KPArchimedeanSliceCompactFinite
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.KPSelectedSliceSpan

/-! # Compact finiteness of selected archimedean slices -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean Langlands.GeneralLinear
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [DecidableEq (KTheory.NumberFieldPlace K)]
  {F : Type} [RCLike F]
  {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (P : ArchimedeanPlaceModel K F)

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => D.cocycle.Extension
local notation "E₀" q:max => (D.localCocycle q).Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "v" => (Sum.inr P.place : V)

/-- In split archimedean coordinates, the selected slice span of a compact-finite
function pulls back to compact-finite functions of the local general linear group. -/
def KPArchimedeanSelectedSlicesStatement : Prop :=
  ∀ (s : GeneralLinear r F →* E₀ v),
    (∀ a, p (D.localEmbedding v (s a)) = P.inclusion r a) →
    ∀ (S : Finset V) (hv : v ∈ S) (f : E → ℂ) (φ : (∀ q : S, E₀ q.val) → ℂ)
      (Φ : ∀ q, E₀ q → ℂ),
      IsInfiniteCompactFinite p f → (∀ q ∉ S, Φ q 1 = 1) →
      (∀ z : D.RestrictedLocalCovers,
        f (D.coverMap z) =
          φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
      ∀ ψ ∈ kpSelectedPlaceSliceSpan φ ⟨v, hv⟩,
        (fun a => ψ (s a)) ∈
          kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r F)) (unitaryCompact F r)

omit [DecidableEq V] in
private theorem component_coverMap_eq_one (z : D.RestrictedLocalCovers) (hz : z v = 1) :
    P.component (p (D.coverMap z)) = 1 := by
  have he (g : AdelicGL K r) :
      kpAdelicGLEval r v g = ArchimedeanPlaceModel.completionComponent P.place g :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  rw [ArchimedeanPlaceModel.component, MonoidHom.comp_apply, ← he,
    kpAdelicGLEval_projection_coverMap, hz]
  exact map_one _

set_option maxHeartbeats 260000 in
theorem kpArchimedeanSelectedSlices : KPArchimedeanSelectedSlicesStatement D P := by
  intro s hs S hv f φ Φ hf hΦ hfactor ψ hψ
  let q : S := ⟨v, hv⟩
  let L : (E₀ q.val → ℂ) →ₗ[ℂ] (GeneralLinear r F → ℂ) :=
    { toFun := fun g a => g (s a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := (kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r F))
    (unitaryCompact F r)).comap L
  let d₀ : DecidableEq V := inferInstance
  let d₁ : DecidableEq V := Classical.decEq V
  let span (d : DecidableEq V) := letI := d; kpSelectedPlaceSliceSpan φ q
  let embed (d : DecidableEq V) := letI := d; D.localEmbedding v
  have hspan : span d₁ ≤ W := by
    refine kpSelectedSliceSpan_le D S q f φ Φ hΦ hfactor _ ?_
    intro z hz
    change (fun x => f (embed d₁ x * D.coverMap z)) ∈ W
    rw [congrArg embed (Subsingleton.elim d₁ d₀)]
    apply Submodule.mem_comap.mpr
    let s' := (embed d₀).comp s
    change (fun a => f (s' a * D.coverMap z)) ∈
      kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r F)) (unitaryCompact F r)
    have hc : P.component (p (D.coverMap z)) ∈ unitaryCompact F r := by
      rw [component_coverMap_eq_one D P z hz]
      exact (unitaryCompact F r).one_mem
    exact kpArchimedeanSliceCompactFinite p P s' (D.coverMap z) f hs hc hf
  have hspan' : span d₀ ≤ W :=
    (congrArg span (Subsingleton.elim d₁ d₀)) ▸ hspan
  exact hspan' hψ

end Langlands.KazhdanPatterson
