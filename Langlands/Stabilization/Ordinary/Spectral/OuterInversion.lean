import Langlands.Stabilization.Ordinary.Spectral.DensityTensor
import Langlands.Stabilization.Ordinary.Spectral.OuterInterpolation

/-! Inversion using only the two-sided compact-finite outer tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 7000

open Finset MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Global
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral

/-- A stable evaluation after passage to orbital classes and local transfer. -/
def PlaceInverse.rowForm (A : PlaceInverse) (j : A.J) : A.source.Test →ₗ[ℂ] ℂ :=
  A.stable j ∘ₗ A.transfer j ∘ₗ A.source.classOf

namespace FibreInversion

open KernelRank LocalHeightProduct CompoundBranch CompoundBranch.HeightLimit
open private select from Langlands.Stabilization.Ordinary.Spectral.FibreCoefficients
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (P : FibreInversion D M) {π : L.Rep.{0} M}

local notation "J" => L.atLevi M

abbrev TestMaps := ∀ v : (J).V, C(localKernel J v, ℂ) →ₗ[ℂ] (P.place v).source.Test

def contract (j : P.Choices) (b : P.TestMaps) : Coefficients J →ₗ[ℂ] ℂ :=
  evaluate (fun v => (P.place v).rowForm (j v) ∘ₗ b v)

theorem contract_sum (b : P.TestMaps) :
    ∑ j : P.Choices, P.coefficient j • P.contract j b =
      evaluate (fun v => (P.place v).trace (P.place v).chosen ∘ₗ b v) := by
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun c => ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, contract, evaluate_pure]
  exact P.local_inverse (fun v => b v (c v))

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The comparison is made before height integration. A single family of local
maps is shared by all the endoscopic choices. -/
def MatchesTensor (f : L.Tests M) (u : X → Coefficients J)
    (a : X → ∀ v : (J).V, C(localKernel J v, ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∃ b : X → P.TestMaps,
    (∀ᵐ x ∂ν, ∀ v, (P.place v).trace (P.place v).chosen ∘ₗ b x v = a x v) ∧
    ∀ j : P.Choices, let C := P.branch j
      Dominated C C.bottom (move C.bottom_eq f) (P.fibre j).m ∧
      ∃ e : X → C.Q.H, MeasurePreserving e ν C.Q.μ ∧
        ∀ᵐ x ∂ν, (P.fibre j).density f (e x) = P.contract j (b x) (u x)

theorem row_of_density (j : P.Choices) (f : L.Tests M) (z : X → ℂ)
    (hd : Dominated (P.branch j) (P.branch j).bottom (move (P.branch j).bottom_eq f) (P.fibre j).m)
    {e : X → (P.branch j).Q.H} (he : MeasurePreserving e ν (P.branch j).Q.μ)
    (hz : ∀ᵐ x ∂ν, (P.fibre j).density f (e x) = z x) :
    Integrable z ν ∧ P.row j f = ∫ x, z x ∂ν := by
  have hi := (P.fibre j).integrable f hd
  refine ⟨(he.integrable_comp_of_integrable hi).congr hz, ?_⟩
  rw [P.row_apply, (P.fibre j).ordinary f hd]
  change (∫ y, (P.fibre j).density f y ∂(P.branch j).Q.μ) = _
  have hm : AEStronglyMeasurable ((P.fibre j).density f) (ν.map e) := by
    rw [he.map_eq]
    exact hi.aestronglyMeasurable
  rw [← he.map_eq, integral_map he.measurable.aemeasurable hm]
  exact integral_congr_ae hz

theorem on_tensor (f : L.Tests M) (u : X → Coefficients J)
    (a : X → ∀ v : (J).V, C(localKernel J v, ℂ) →ₗ[ℂ] ℂ)
    (h : P.MatchesTensor ν f u a) :
    ∑ j : P.Choices, P.coefficient j * P.row j f = ∫ x, evaluate (a x) (u x) ∂ν := by
  obtain ⟨b,ha,hb⟩ := h
  let z (j : P.Choices) (x : X) := P.contract j (b x) (u x)
  have hz (j : P.Choices) : Integrable (z j) ν ∧ P.row j f = ∫ x, z j x ∂ν := by
    obtain ⟨hd,e,he,hz⟩ := hb j
    exact P.row_of_density ν j f (z j) hd he hz
  calc
    _ = ∫ x, ∑ j : P.Choices, P.coefficient j * z j x ∂ν := by
      rw [integral_finsetSum univ fun j _ => (hz j).1.const_mul (P.coefficient j)]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul, (hz j).2]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      have he := (P.contract_sum (b x)).trans (congrArg evaluate (funext hx))
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
        DFunLike.congr_fun he (u x)

variable {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)

/-- It suffices to compare the ordinary rows on the smaller family of generators. -/
theorem inversion_from_pairs (ho : ∀ v, OuterFamily (Q v).restricted)
    (h : ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
      let f := (R.level (Factors.forget i)).test (LevelKernel.middle R.level k)
      ∑ j : P.Choices, P.coefficient j * P.row j f = D.ordinary M π f) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 ∧
      ∀ f : L.Tests S.ambient, P.endoscopic f = invariantCharacter D M π f := by
  let T : L.Tests M →ₗ[ℂ] ℂ := ∑ j : P.Choices, P.coefficient j • P.row j
  have ht (b) : T b = ∑ j : P.Choices, P.coefficient j * P.row j b := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs : R.pairs ≤ LinearMap.ker (T - D.ordinary M π) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((ht _).trans (h i k)))
  have recover (a : L.Rep M → ℂ) :
      (∑ j : P.Choices, P.coefficient j * ∑ ρ ∈ (P.branch j).T.delta.support,
        (P.branch j).T.delta ρ * a ρ) = a π := by
    let s := insert π (univ.biUnion fun j : P.Choices => (P.branch j).T.delta.support)
    obtain ⟨f,hf,he⟩ := R.interpolate_pairs ho (D.traceable M) s a
    have eq (ρ : L.Rep M) (hρ : ρ ∈ s) : D.ordinary M ρ f = a ρ := he ρ hρ
    have heq : T f = D.ordinary M π f := sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hf))
    rw [ht] at heq
    refine Eq.trans ?_ (heq.trans (eq π (mem_insert_self _ _)))
    refine sum_congr rfl fun j _ => congrArg (P.coefficient j * ·) ?_
    rw [P.row_apply]
    exact sum_congr rfl fun ρ hρ => congrArg ((P.branch j).T.delta ρ * ·)
      (eq ρ (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hρ⟩))).symm
  constructor
  · ext ρ
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine Eq.trans ?_ (recover (fun σ => if σ = ρ then (1 : ℂ) else 0))
    exact sum_congr rfl fun j _ => congrArg (P.coefficient j * ·)
      (select (P.branch j).T.delta ρ).symm
  · intro f
    simp only [endoscopic, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      CompoundBranch.transferred_eq]
    exact recover (fun ρ => invariantCharacter D M ρ f)

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

theorem inversion_of_local_matching [MeasurableSpace (Base J)] [BorelSpace (Base J)]
    (T : LevelModel (E := E) J) (dy : ∀ v, Measure (localKernel J v)) [∀ v, (dy v).IsHaarMeasure]
    {s : Base J → (J).Domain} (hs : Measurable s) (hr : Function.RightInverse s (label J))
    (h : let hG := levi_reductive B M
      let A := T.realization (D.measures M) (B.group M).smooth hG
      ∀ (i : Factors.OuterIndex (mixed T.R T.U J)) (k : Factors.Index (mixed T.R T.U J)),
        P.MatchesTensor (slicing J dy (D.measures M) hG).base
          ((A.level (Factors.forget i)).test (LevelKernel.middle A.level k))
          (fun x => A.densityTensor π i hG T.allInfinite (s x)) ((fibres J dy s).momentForm k)) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 ∧
      ∀ f : L.Tests S.ambient, P.endoscopic f = invariantCharacter D M π f := by
  let hG := levi_reductive B M
  let A := T.realization (D.measures M) (B.group M).smooth hG
  let W := slicing J dy (D.measures M) hG
  refine P.inversion_from_pairs A (mixed_outer T.R T.U J) fun i k => ?_
  exact (P.on_tensor W.base _ _ _ (h i k)).trans
    (A.trace_tensor π i hG T.allInfinite dy s (W.preserving hs hr) (D.traceable M π) k).symm

end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.MatchesTensor
