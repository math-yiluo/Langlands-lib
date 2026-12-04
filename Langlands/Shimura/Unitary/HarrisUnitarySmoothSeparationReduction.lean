import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessStatement
import Langlands.Representation.Archimedean.RelativeCoboundaryClosure
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients
import Langlands.Representation.Archimedean.GKHilbertIrreducibility

/-! # Separation of coboundaries from the completeness of the smooth functions

Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups*, 2nd ed., Lemma VII.3.3, for a discrete cocompact subgroup `Δ` of the norm-one group:
`HarrisUnitarySmoothCompletenessStatement` implies `HarrisUnitarySmoothSeparationStatement`.

The smooth functions `S∞` are given the topology of the square means of all derivatives
(`HarrisUnitarySmoothWordSpace`): the coarsest topology making every map
`f ↦ ι(π(b u₀) ⋯ π(b u_{m-1}) f)` continuous, for the words `u` in a basis `b` of `𝔤¹`. With
the completeness statement this is a Fréchet space on which right translation and the Lie action
act continuously; `V = S∞ ⊗ W` is then a Fréchet space with the coordinate topology along a
basis of `W`. For a cocycle `c` whose projections `(p j ⊗ 1) ∘ c` are coboundaries, the finite
partial sums `s F = ((∑_{j ∈ F} p j) ⊗ 1) ∘ c` are cocycles and coboundaries, and they converge
pointwise to `c` because the finite partial sums of the orthogonal projections of `L²` converge
strongly to the identity and commute with all derivatives. The coboundaries of degree `q + 1`
being closed when `H^{q+1}` is finite-dimensional
(`HarishChandraPair.exists_cochain_of_tendsto`), `c` is a coboundary. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration
open Langlands.Archimedean.HarishChandraPair (CoefficientTensor coefficientIntertwiners
  mem_coefficientIntertwiners)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisUnitaryStabilizerPair n I d
local notation "𝔟" => Module.finBasis ℂ (HarrisUnitaryLieAlgebra n I)
local notation "N" => Module.finrank ℂ (HarrisUnitaryLieAlgebra n I)

local instance smoothSeparationReductionAddCommGroup (Δ : Subgroup (HarrisUnitaryGroup n I d)) :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R" => harrisUnitarySmoothRightAction n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ

/-! ## Words in the Lie action -/

section Words

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆
  Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-- An operator commuting with every `π(X)` commutes with every word `π(X₁) ⋯ π(X_m)`. -/
theorem harrisUnitaryWord_comm {T : Module.End ℂ S∞} (hT : ∀ X f, π X (T f) = T (π X f))
    (w : List 𝔤¹) (f : S∞) :
    ((w.map π).prod : Module.End ℂ S∞) (T f) = T (((w.map π).prod : Module.End ℂ S∞) f) := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
  | cons X w ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, hT]

/-- Right translation moves past a word, conjugating its letters by the adjoint action:
`π(X₁) ⋯ π(X_m) R(g) = R(g) π(Ad(g⁻¹) X₁) ⋯ π(Ad(g⁻¹) X_m)`. -/
theorem harrisUnitaryWord_rightAction (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (g : G¹) (w : List 𝔤¹)
    (f : S∞) :
    ((w.map π).prod : Module.End ℂ S∞) (R g f) =
      R g ((((w.map (HarrisUnitaryGroup.adjoint n I d g⁻¹)).map π).prod : Module.End ℂ S∞) f) := by
  have hAd (X : 𝔤¹) :
      HarrisUnitaryGroup.adjoint n I d g (HarrisUnitaryGroup.adjoint n I d g⁻¹ X) = X := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
  | cons X w ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    rw [smoothRightAction_lie hn hπ g, hAd]

end Words

/-! ## The smooth functions with the square means of all derivatives -/

/-- The smooth functions on `Δ \ G¹` (a type synonym of `harrisUnitarySmoothQuotient`), to be
given the topology of the square means of all derivatives: the topology induced by the
coordinates `f ↦ (u ↦ ι(π(b u₀) ⋯ π(b u_{m-1}) f))`, `u` running over the words in the basis
`b = Module.finBasis ℂ 𝔤¹`. -/
def HarrisUnitarySmoothWordSpace (_π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞)
    (_L : HarrisUnitaryQuotientL2 n I d Δ) : Type :=
  S∞

namespace HarrisUnitarySmoothWordSpace

variable (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆
  Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)) (L : HarrisUnitaryQuotientL2 n I d Δ)

instance : AddCommGroup (HarrisUnitarySmoothWordSpace π L) :=
  inferInstanceAs (AddCommGroup S∞)

instance : Module ℂ (HarrisUnitarySmoothWordSpace π L) :=
  inferInstanceAs (Module ℂ S∞)

/-- The identification of `S∞` with the synonym. -/
def equiv : S∞ ≃ₗ[ℂ] HarrisUnitarySmoothWordSpace π L :=
  LinearEquiv.refl ℂ _

/-- An operator on `S∞`, as an operator on the synonym. -/
def lift (A : Module.End ℂ S∞) : Module.End ℂ (HarrisUnitarySmoothWordSpace π L) :=
  A

theorem lift_apply (A : Module.End ℂ S∞) (f : HarrisUnitarySmoothWordSpace π L) :
    lift π L A f = equiv π L (A ((equiv π L).symm f)) :=
  rfl

/-- The coordinates `f ↦ (u ↦ ι(π(b u₀) ⋯ π(b u_{m-1}) f))`. -/
def coordinates :
    HarrisUnitarySmoothWordSpace π L →ₗ[ℂ] (List (Fin N) → Lp ℂ 2 L.measure) :=
  LinearMap.pi fun u : List (Fin N) => L.smoothEmbedding ∘ₗ
    (((u.map 𝔟).map π).prod : Module.End ℂ S∞) ∘ₗ (equiv π L).symm.toLinearMap

theorem coordinates_apply (f : HarrisUnitarySmoothWordSpace π L) (u : List (Fin N)) :
    coordinates π L f u =
      L.smoothEmbedding ((((u.map 𝔟).map π).prod : Module.End ℂ S∞) ((equiv π L).symm f)) :=
  rfl

theorem coordinates_injective : Function.Injective (coordinates π L) := by
  intro f g h
  have h0 := congrFun h []
  simp only [coordinates_apply, List.map_nil, List.prod_nil, Module.End.one_apply] at h0
  exact (equiv π L).symm.injective (L.smoothEmbedding_injective h0)

instance instUniformSpace : UniformSpace (HarrisUnitarySmoothWordSpace π L) :=
  UniformSpace.comap (coordinates π L) inferInstance

theorem isUniformInducing_coordinates : IsUniformInducing (coordinates π L) :=
  isUniformInducing_iff_uniformSpace.mpr rfl

theorem isInducing_coordinates : IsInducing (coordinates π L) :=
  (isUniformInducing_coordinates π L).isInducing

instance : IsUniformAddGroup (HarrisUnitarySmoothWordSpace π L) :=
  IsUniformAddGroup.comap (coordinates π L)

instance : T2Space (HarrisUnitarySmoothWordSpace π L) :=
  (IsEmbedding.mk (isInducing_coordinates π L) (coordinates_injective π L)).t2Space

instance : ContinuousSMul ℂ (HarrisUnitarySmoothWordSpace π L) :=
  continuousSMul_induced (coordinates π L)

instance : LocallyConvexSpace ℝ (HarrisUnitarySmoothWordSpace π L) :=
  LocallyConvexSpace.induced ((coordinates π L).restrictScalars ℝ)

instance : FirstCountableTopology (HarrisUnitarySmoothWordSpace π L) :=
  (isInducing_coordinates π L).firstCountableTopology

/-- Every word, followed by `ι`, is continuous: expanding the first letter along the basis
`b`, `ι(π(b u) π(X) g) = ∑ i, Xᵢ ι(π(b u) π(b i) g)`. -/
theorem continuous_word (w : List 𝔤¹) (u : List (Fin N)) :
    Continuous fun f : HarrisUnitarySmoothWordSpace π L =>
      L.smoothEmbedding ((((u.map 𝔟).map π).prod : Module.End ℂ S∞)
        (((w.map π).prod : Module.End ℂ S∞) ((equiv π L).symm f))) := by
  induction w generalizing u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
    exact (continuous_apply u).comp (isInducing_coordinates π L).continuous
  | cons X w ih =>
    have key : ∀ g : S∞,
        L.smoothEmbedding ((((u.map 𝔟).map π).prod : Module.End ℂ S∞) (π X g)) =
          ∑ i, (𝔟).repr X i • L.smoothEmbedding
            (((((u ++ [i]).map 𝔟).map π).prod : Module.End ℂ S∞) g) := by
      intro g
      conv_lhs => rw [← (𝔟).sum_repr X]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, List.map_append,
        List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        Module.End.mul_apply]
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, key]
    exact continuous_finsetSum _ fun i _ => (ih (u ++ [i])).fun_const_smul _

/-- `f ↦ ι(π(X₁) ⋯ π(X_m) f)` is continuous for every word. -/
theorem continuous_wordEmbedding (w : List 𝔤¹) :
    Continuous fun f : HarrisUnitarySmoothWordSpace π L =>
      L.smoothEmbedding (((w.map π).prod : Module.End ℂ S∞) ((equiv π L).symm f)) := by
  simpa only [List.map_nil, List.prod_nil, Module.End.one_apply] using continuous_word π L w []

/-- The Lie action is continuous. -/
theorem continuous_lift_lie (X : 𝔤¹) : Continuous (lift π L (π X)) := by
  refine (isInducing_coordinates π L).continuous_iff.mpr (continuous_pi fun u => ?_)
  change Continuous fun f => coordinates π L (lift π L (π X) f) u
  simp only [coordinates_apply, lift_apply, LinearEquiv.symm_apply_apply]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    continuous_word π L [X] u

/-- Right translation is continuous. -/
theorem continuous_lift_rightAction (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (g : G¹) :
    Continuous (lift π L (R g)) := by
  refine (isInducing_coordinates π L).continuous_iff.mpr (continuous_pi fun u => ?_)
  change Continuous fun f => coordinates π L (lift π L (R g) f) u
  simp only [coordinates_apply, lift_apply, LinearEquiv.symm_apply_apply,
    harrisUnitaryWord_rightAction hn hπ g, L.smoothEmbedding_equivariant]
  exact (L.rightAction g).continuous.comp (continuous_wordEmbedding π L _)

/-- Completeness of the synonym, from the sequential completeness of the smooth functions in
the square means of all derivatives. -/
theorem completeSpace_of_completeness
    (hcomp : ∀ f : ℕ → S∞,
      (∀ w : List 𝔤¹, CauchySeq fun k =>
        L.smoothEmbedding (((w.map π).prod : Module.End ℂ S∞) (f k))) →
      ∃ g : S∞, ∀ w : List 𝔤¹,
        Tendsto (fun k => L.smoothEmbedding (((w.map π).prod : Module.End ℂ S∞) (f k))) atTop
          (𝓝 (L.smoothEmbedding (((w.map π).prod : Module.End ℂ S∞) g)))) :
    CompleteSpace (HarrisUnitarySmoothWordSpace π L) := by
  have : (uniformity (HarrisUnitarySmoothWordSpace π L)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  refine UniformSpace.complete_of_cauchySeq_tendsto fun f hf => ?_
  have hC : ∀ w : List 𝔤¹, CauchySeq fun k =>
      L.smoothEmbedding (((w.map π).prod : Module.End ℂ S∞) ((equiv π L).symm (f k))) := by
    intro w
    let φ : HarrisUnitarySmoothWordSpace π L →+ Lp ℂ 2 L.measure :=
      (L.smoothEmbedding ∘ₗ ((w.map π).prod : Module.End ℂ S∞) ∘ₗ
        (equiv π L).symm.toLinearMap).toAddMonoidHom
    exact (uniformContinuous_addMonoidHom_of_continuous (f := φ)
      (continuous_wordEmbedding π L w)).comp_cauchySeq hf
  obtain ⟨g, hg⟩ := hcomp (fun k => (equiv π L).symm (f k)) hC
  refine ⟨equiv π L g, (isInducing_coordinates π L).tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr fun u => ?_)⟩
  exact hg (u.map 𝔟)

end HarrisUnitarySmoothWordSpace

/-! ## The reduction -/

open HarrisUnitarySmoothWordSpace in
/-- **Borel–Wallach, Lemma VII.3.3**, for a discrete cocompact subgroup of the norm-one group:
the completeness of the smooth functions in the square means of all derivatives implies the
separation of coboundaries. -/
theorem harrisUnitarySmoothSeparation_of_completeness
    (hcomp : HarrisUnitarySmoothCompletenessStatement n I d) :
    HarrisUnitarySmoothSeparationStatement n I d := by
  classical
  intro hn Δ hΔ hQ π hπ L J H hHc hHi hsum p hp W _ _ _ σ ξ _ q hfin c hc hb
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have : ∀ j, CompleteSpace (H j) := fun j => (hHc j).completeSpace_coe
  -- the orthogonal projections commute with right translation
  have hPR : ∀ j g x, (H j).starProjection (L.rightAction g x) =
      L.rightAction g ((H j).starProjection x) := by
    exact fun j => Langlands.Archimedean.starProjection_commutes_of_invariant
      L.rightAction (H j) (hHc j) (hHi j) L.inner_preserving
  -- the smooth projections are the orthogonal projections, and commute with both actions
  have hpP : ∀ j f, L.smoothEmbedding (p j f) = (H j).starProjection (L.smoothEmbedding f) :=
    fun j f => (Submodule.eq_starProjection_of_mem_orthogonal (hp j f).1 (hp j f).2).symm
  have hpπ : ∀ j X f, π X (p j f) = p j (π X f) := fun j X f =>
    lie_apply_comm_of_smoothEmbedding hn0 hπ L (H j).starProjection (hPR j) (p j) (hpP j) X f
  have hpR : ∀ j (g : G¹) f,
      harrisUnitarySmoothRightAction n I d Δ g (p j f) =
        p j (harrisUnitarySmoothRightAction n I d Δ g f) := by
    intro j g f
    apply L.smoothEmbedding_injective
    rw [L.smoothEmbedding_equivariant, hpP, hpP, L.smoothEmbedding_equivariant, hPR]
  -- finite partial sums of the projections
  let A : Finset J → Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ) :=
    fun F => ∑ j ∈ F, p j
  have hAπ : ∀ F X f, π X (A F f) = A F (π X f) := by
    intro F X f
    simp only [A, LinearMap.sum_apply, map_sum, hpπ]
  have hAR : ∀ F (g : G¹) f,
      A F (harrisUnitarySmoothRightAction n I d Δ g f) =
        harrisUnitarySmoothRightAction n I d Δ g (A F f) := by
    intro F g f
    simp only [A, LinearMap.sum_apply, map_sum, hpR]
  have hAmem : ∀ F, A F ∈ coefficientIntertwiners (harrisUnitarySmoothCompactAction n I d Δ) π
      (harrisUnitarySmoothCompactAction n I d Δ) π := fun F =>
    mem_coefficientIntertwiners.mpr ⟨fun k v => hAR F k.1 v, fun X v => (hAπ F X v).symm⟩
  let T : Finset J → coefficientIntertwiners
      ((harrisUnitarySmoothCompactAction n I d Δ).tprod (σ.comp (Kc).subtype))
      (lieTensorRepresentation π ξ)
      ((harrisUnitarySmoothCompactAction n I d Δ).tprod (σ.comp (Kc).subtype))
      (lieTensorRepresentation π ξ) := fun F =>
    HarishChandraPair.tensorCoefficientIntertwiners (σ.comp (Kc).subtype) ξ ⟨A F, hAmem F⟩
  let s : Finset J → 𝔤¹ [⋀^Fin (q + 1)]→ₗ[ℂ] (harrisUnitarySmoothQuotient n I d Δ ⊗[ℂ] W) :=
    fun F => (T F).1.compAlternatingMap c
  -- the partial sums are cocycles
  have hsZ : ∀ F, s F ∈ (P).cocycles
      ((harrisUnitarySmoothCompactAction n I d Δ).tprod (σ.comp (Kc).subtype))
      (lieTensorRepresentation π ξ) (q + 1) := by
    intro F
    refine ⟨HarishChandraPair.compAlternatingMap_mem_cochains P (T F) (q + 1) hc.1,
      LinearMap.mem_ker.mpr ?_⟩
    ext x
    rw [HarishChandraPair.chevalleyEilenbergDifferential_compAlternatingMap,
      LinearMap.mem_ker.mp hc.2]
    simp
  -- the partial sums are coboundaries
  choose b hbmem hbd using hb
  have hsB : ∀ F, ∃ h ∈ (P).cochains
      ((harrisUnitarySmoothCompactAction n I d Δ).tprod (σ.comp (Kc).subtype))
      (lieTensorRepresentation π ξ) q,
      chevalleyEilenbergDifferential (lieTensorRepresentation π ξ) q h = ⇑(s F) := by
    intro F
    refine ⟨∑ j ∈ F, b j, Submodule.sum_mem _ fun j _ => hbmem j, ?_⟩
    funext x
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero, s, T, A]
      simp
    | insert j F hj ih =>
      rw [Finset.sum_insert hj, map_add]
      change chevalleyEilenbergDifferential (lieTensorRepresentation π ξ) q (b j) x +
        chevalleyEilenbergDifferential (lieTensorRepresentation π ξ) q (∑ j ∈ F, b j) x = _
      rw [ih, congrFun (hbd j) x]
      simp only [s, T, A, HarishChandraPair.tensorCoefficientIntertwiners_coe,
        LinearMap.compAlternatingMap_apply, Finset.sum_insert hj, LinearMap.rTensor_add,
        LinearMap.add_apply]
  -- the partial sums converge pointwise to `c`
  have hs : ∀ v : HarrisUnitarySmoothWordSpace π L,
      Tendsto (fun F => lift π L (A F) v) atTop (𝓝 v) := by
    intro v
    refine (isInducing_coordinates π L).tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun u => ?_)
    have h : ∀ F, coordinates π L (lift π L (A F) v) u =
        ∑ j ∈ F, (H j).starProjection (coordinates π L v u) := by
      intro F
      rw [coordinates_apply, coordinates_apply, lift_apply, LinearEquiv.symm_apply_apply,
        harrisUnitaryWord_comm (hAπ F)]
      simp only [A, LinearMap.sum_apply, map_sum, hpP]
    simp only [Function.comp_def, h]
    exact Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum H hsum _
  have : CompleteSpace (HarrisUnitarySmoothWordSpace π L) :=
    completeSpace_of_completeness π L (hcomp hn Δ hΔ hQ π hπ L)
  -- the topological coefficient module `S∞ ⊗ W`
  exact HarishChandraPair.exists_cochain_of_tendsto
    (V := CoefficientTensor (HarrisUnitarySmoothWordSpace π L) W) P
    (show Representation ℂ Kc (CoefficientTensor (HarrisUnitarySmoothWordSpace π L) W) from
      (harrisUnitarySmoothCompactAction n I d Δ).tprod (σ.comp (Kc).subtype))
    (show 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (CoefficientTensor (HarrisUnitarySmoothWordSpace π L) W) from
      lieTensorRepresentation π ξ)
    (fun k => CoefficientTensor.continuous_map
      (continuous_lift_rightAction π L hn0 hπ k.1) (σ k.1))
    (fun X => (CoefficientTensor.continuous_map (continuous_lift_lie π L X)
      LinearMap.id).fun_add (CoefficientTensor.continuous_map
        (A := (LinearMap.id : Module.End ℂ (HarrisUnitarySmoothWordSpace π L)))
        continuous_id (ξ X)))
    q hfin hc atTop s hsZ hsB fun x =>
      CoefficientTensor.tendsto_rTensor (fun F => lift π L (A F)) hs (c x)

end Langlands.Shimura
