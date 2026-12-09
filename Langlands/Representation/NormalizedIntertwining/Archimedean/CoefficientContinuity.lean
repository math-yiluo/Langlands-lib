import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientIntegrals

/-!
# Continuity of the coefficient function

Continuity of the smooth Iwasawa factors, of the inducing characters, of orbit functionals of
continuous families, and of the coefficient function. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F]

local instance unitaryBorelCC {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _
local instance unitaryBorelSpaceCC {n : ℕ} : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance unitarySecondCountableCC {n : ℕ} : SecondCountableTopology (unitaryCompact F n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance unitaryCompactSpaceCC {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n
local instance matrixSecondCountableCC {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompactCC {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountableCC {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompactCC {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace

/-! ### The smooth Iwasawa factors are continuous -/

theorem LeviTensor.CompactFactor.continuous_part {n : ℕ} (κ : LeviTensor.CompactFactor F n) :
    Continuous κ.part := by
  refine (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.continuous_iff.mpr
    ?_
  have h1 : ContinuousOn κ.toFun {y | IsUnit y} :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (κ.contDiffOn i j).continuousOn
  exact h1.comp_continuous Units.continuous_val fun x => x.isUnit

theorem LeviTensor.CompactFactor.continuous_leviPart {n : ℕ} (κ : LeviTensor.CompactFactor F n)
    (B : BlockShape n) : Continuous (κ.leviPart B) := by
  refine continuous_pi fun i => ?_
  refine (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) (B.size i)).isInducing.continuous_iff.mpr
    ?_
  have h := ((κ.contDiffOn_leviMatrix B i).continuousOn).comp_continuous Units.continuous_val
    fun x => x.isUnit
  refine h.congr fun x => ?_
  exact κ.leviMatrix_val B x i

/-! ### Continuity of the inducing character -/

theorem continuous_blockNorm {n : ℕ} (A : BlockShape n) (i : Fin A.length) :
    Continuous fun m : A.Levi F => blockNorm A m i :=
  ((Continuous.matrix_det (Units.continuous_val.comp (continuous_apply i))).norm).pow _

theorem continuous_inducingCharacter {n : ℕ} (A : BlockShape n) (s : Fin A.length → ℂ) :
    Continuous (inducingCharacter (F := F) A s) := by
  have h : inducingCharacter (F := F) A s = fun m : A.Levi F =>
      ∏ i, ((blockNorm A m i : ℝ) : ℂ) ^ (s i + (blockHalfExponent A.size i : ℂ)) :=
    funext fun m => inducingCharacter_eq_prod A s m
  rw [h]
  refine continuous_finsetProd _ fun i _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_blockNorm A i)).cpow continuous_const
    fun m => Complex.ofReal_mem_slitPlane.mpr (blockNorm_pos A m i)

/-! ### Orbit functionals of continuous families -/

section Orbit

variable {N : ℕ} {B : BlockShape N} (μK : ∀ i, Measure (unitaryCompact F (B.size i)))
  [∀ i, IsFiniteMeasure (μK i)]

theorem continuous_leviOrbitFunctional {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (θ : LeviOrbitFamily F B) {Φ : X → B.Levi F → ℂ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun x => leviOrbitFunctional μK θ (Φ x) := by
  unfold leviOrbitFunctional
  refine continuous_finsetSum _ fun y _ => ?_
  have hc : Continuous (Function.uncurry fun (x : X) (k : ∀ i, unitaryCompact F (B.size i)) =>
      (∏ i, θ i (y i) (k i)) * Φ x (fun i => y i * ((k i : unitaryCompact F (B.size i)) :
        Langlands.GeneralLinear (B.size i) F))) :=
    ((continuous_orbitWeight θ y).comp continuous_snd).mul (hΦ.comp (continuous_fst.prodMk
      (continuous_pi fun i => continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))))
  have h := continuous_parametric_integral_of_continuous (μ := Measure.pi μK) hc isCompact_univ
  simpa only [Measure.restrict_univ] using h

theorem TensorDatum.continuous_eval {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}
    (D : TensorDatum μK h) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {Φ : X → B.Levi F → ℂ} (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun x => D.eval (Φ x) := by
  unfold TensorDatum.eval
  exact continuous_finsetSum _ fun a _ =>
    continuous_const.mul (continuous_leviOrbitFunctional μK _ hΦ)

end Orbit

/-! ### Continuity of the coefficient function -/

theorem continuous_permutedLevi {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Continuous (permutedLevi (F := F) B σ) :=
  continuous_pi fun j => continuous_apply (σ⁻¹ j)

/-- **The coefficient function is continuous** for continuous `f` and `g`. -/
theorem continuous_coefficientFunction {N : ℕ} {B : BlockShape N}
    (κ : LeviTensor.CompactFactor F N) (σ : Equiv.Perm (Fin B.length))
    {μK : ∀ i, Measure (unitaryCompact F (B.size i))} [∀ i, IsFiniteMeasure (μK i)]
    {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}
    (s : Fin B.length → ℂ) (s' : Fin (permutedShape B σ).length → ℂ)
    {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (E : ι → TensorDatum μK h)
    {f g : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (coefficientFunction κ σ s s' x E f g) := by
  have hL : Continuous fun p : Langlands.GeneralLinear N F × B.Levi F =>
      permutedLevi B σ (p.2 * (κ.leviPart B p.1)⁻¹) :=
    (continuous_permutedLevi B σ).comp
      (continuous_snd.mul ((κ.continuous_leviPart B).comp continuous_fst).inv)
  have hΦ : Continuous (Function.uncurry fun (z : Langlands.GeneralLinear N F) (m : B.Levi F) =>
      rightShift (κ.leviPart B z)⁻¹ (gValue σ s' g z) m) := by
    have h1 : Continuous fun p : Langlands.GeneralLinear N F × B.Levi F =>
        (inducingCharacter (permutedShape B σ) s'
          (permutedLevi B σ (p.2 * (κ.leviPart B p.1)⁻¹)))⁻¹ *
          g ((permutedShape B σ).leviEmbedding F (permutedLevi B σ (p.2 * (κ.leviPart B p.1)⁻¹)) *
            (weylRepresentative F B σ * p.1)) :=
      (((continuous_inducingCharacter _ s').comp hL).inv₀ fun p =>
        PrincipalSeries.inducingCharacter_ne_zero _ _).mul
        (hg.comp ((((permutedShape B σ).leviEmbeddingContinuous F).continuous.comp hL).mul
          (continuous_const.mul continuous_fst)))
    exact h1
  have hev : ∀ a, Continuous fun z => (E a).eval (rightShift (κ.leviPart B z)⁻¹ (gValue σ s' g z)) :=
    fun a => (E a).continuous_eval μK hΦ
  unfold coefficientFunction
  exact ((continuous_inducingCharacter B s).comp (κ.continuous_leviPart B)).mul
    (continuous_finsetSum _ fun a _ => (hf.comp (continuous_const.mul κ.continuous_part)).mul
      (Complex.continuous_conj.comp (hev a)))

end Langlands.NormalizedIntertwining.Archimedean
