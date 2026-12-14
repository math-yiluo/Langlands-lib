import Langlands.Global.HermitianUnitaryTopology
import Langlands.Global.HermitianOrbitGeometry
import Langlands.Global.HermitianFramePoisson
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.LeftCosetFundamentalDomain

/-! # The adelic action on Hermitian triples and the rational subgroup -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

/-- The product of the real and finite isometry groups. -/
abbrev adelicFrameUnitary := extendedFrameUnitary σ a ℝ × extendedFrameUnitary σ a Af
local notation "H" => adelicFrameUnitary σ a
local notation "j" => frameUnitaryDiagonal σ a

/-- Right action on real triples by inverse evaluation. -/
def realUnitaryAction (g : H) : X ≃L[ℝ] X := g.1.val.symm.toContinuousLinearEquiv

/-- Right action on finite adelic triples by inverse evaluation. -/
def finiteUnitaryAction (g : H) : Xf ≃ₜ+ Xf where
  toAddEquiv := g.2.val.symm.toAddEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap g.2.val.symm.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap g.2.val.toLinearMap

/-- The paired right action with its Borel structure. -/
def adelicUnitaryAction (g : H) : Z ≃ᵐ Z :=
  splitFrameAction (realUnitaryAction σ a g) (finiteUnitaryAction σ a g)

theorem adelicUnitaryAction_isometry (g : H) :
    (∀ x, realFrameValue σ a (realUnitaryAction σ a g x) = realFrameValue σ a x) ∧
    ∀ x, finiteFrameValue σ a (finiteUnitaryAction σ a g x) = finiteFrameValue σ a x :=
  ⟨fun x => (g.1⁻¹).property x x, fun x => (g.2⁻¹).property x x⟩

theorem continuous_adelicUnitaryAction (x : Z) : Continuous fun g : H => adelicUnitaryAction σ a g x :=
  ((continuous_frameUnitary_eval_inv (σ.baseChange ℝ) (1 ⊗ₜ[ℚ] (a : B)) x.1).comp
    continuous_fst).prodMk ((continuous_frameUnitary_eval_inv (σ.baseChange Af)
      (1 ⊗ₜ[ℚ] (a : B)) x.2).comp continuous_snd)

theorem adelicUnitaryAction_mul (y g : H) (x : Z) :
    adelicUnitaryAction σ a (y * g) x = adelicUnitaryAction σ a g (adelicUnitaryAction σ a y x) := rfl

theorem adelicUnitaryAction_diagonal (g : frameUnitary σ (a : B)) (x : B × B × B) :
    adelicUnitaryAction σ a (j g) (frameDiagonal x) = frameDiagonal (g.val.symm x) := by
  have he (R : Type) [CommRing R] [Algebra ℚ R] :
      (extendFrameUnitary σ a R g).val.symm (frameExtension R x) = frameExtension R (g.val.symm x) := by
    rw [LinearEquiv.symm_apply_eq, extendFrameUnitary_extension, LinearEquiv.apply_symm_apply]
  exact Prod.ext (he ℝ) (he Af)

open NumberField RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

/-- The diagonal lattice of triples is discrete, as can be tested on row entries. -/
theorem discrete_frameLattice : DiscreteTopology (frameLattice B) := by
  let b := finBasis ℚ (B × B × B)
  let d := finrank ℚ (B × B × B)
  have := principalAdeles_discreteTopology ℚ
  have hc (γ : frameLattice B) (i : Fin 1) (k : Fin d) :
      frameRow b γ i k ∈ principalAdeles ℚ := by
    rw [frameRow_lattice]
    exact ⟨frameRowIndex b γ i k,rfl⟩
  let f : frameLattice B → Fin 1 → Fin d → principalAdeles ℚ :=
    fun γ i k => ⟨_,hc γ i k⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · refine continuous_pi fun i => continuous_pi fun k => Continuous.subtype_mk ?_ _
    exact (continuous_apply k).comp ((continuous_apply i).comp
      ((frameRow b).continuous.comp continuous_subtype_val))
  · intro x y he
    apply Subtype.ext
    apply (frameRow b).injective
    exact Matrix.ext fun i k => congrArg (fun z => (z i k).val) he

/-- Evaluation on a finite rational basis detects discreteness of the rational group. -/
theorem isDiscrete_frameUnitaryDiagonal : IsDiscrete ((j).range : Set H) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  let b := finBasis ℚ (B × B × B)
  let d := finrank ℚ (B × B × B)
  have := discrete_frameLattice (B := B)
  have hc (γ : (j).range) (i : Fin d) :
      adelicUnitaryAction σ a γ.val (frameDiagonal (b i)) ∈ frameLattice B := by
    obtain ⟨y,g,rfl⟩ := γ
    rw [adelicUnitaryAction_diagonal]
    exact ⟨_,rfl⟩
  let f : (j).range → Fin d → frameLattice B := fun γ i => ⟨_,hc γ i⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact continuous_pi fun i => ((continuous_adelicUnitaryAction σ a
      (frameDiagonal (b i))).comp continuous_subtype_val).subtype_mk _
  · rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ he
    apply Subtype.ext
    apply congrArg j
    apply Subtype.ext
    apply inv_injective
    change g.val.symm = h.val.symm
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    have he' : adelicUnitaryAction σ a (j g) (frameDiagonal (b i)) =
        adelicUnitaryAction σ a (j h) (frameDiagonal (b i)) := congrArg (fun z => (z i).val) he
    rw [adelicUnitaryAction_diagonal, adelicUnitaryAction_diagonal] at he'
    exact frameDiagonal_injective he'

/-- A fixed Borel transversal of the rational points acting by left translation. -/
def frameUnitaryDomain : Set H :=
  LeftCosetSpace.fundamentalDomain (j).range (isDiscrete_frameUnitaryDiagonal σ a)

open LeftCosetSpace

theorem frameUnitaryDomain_ne_zero (μ : Measure H) [μ.IsHaarMeasure] :
    μ.restrict (frameUnitaryDomain σ a) ≠ 0 := by
  have := countable_of_isDiscrete _ (isDiscrete_frameUnitaryDiagonal σ a)
  rw [Ne, Measure.restrict_eq_zero]
  exact (isFundamentalDomain _ (isDiscrete_frameUnitaryDiagonal σ a) μ).measure_ne_zero
    (NeZero.ne μ)

/-- The actual adelic isometry group unfolds the theta measure when the ambient
covolume is finite and the stabilizers satisfy the rectangle conditions. -/
theorem isFrameUnfolding_unitary [IsSimpleRing B] (ha : IsUnit (a : B))
    (hdiv : ∀ t : B, t ≠ 0 → IsUnit t) (hσ : σ.IsSecondKind)
    {d r : ℕ} (b : Basis (Fin d) ℚ (B × B × B)) (e : Basis (Fin r) ℚ (rationalLevels σ))
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (ν : rationalLevels σ → Measure Xf) (hn : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [IsFiniteMeasure (μ.restrict (frameUnitaryDomain σ a))] (m : rationalLevels σ → ℝ)
    (h : ∀ i, HasFrameOrbitRectangle σ a j μ (adelicUnitaryAction σ a) i
      (adelicFrameFiber σ a dx dw dy ν i) (m i)) :
    IsFrameUnfolding σ a dx dw dy ν m (μ.restrict (frameUnitaryDomain σ a))
      (realUnitaryAction σ a) (finiteUnitaryAction σ a) := by
  exact isFrameUnfolding_of_rectangles σ a ha hdiv j (frameUnitaryDomain σ a)
    (frameUnitaryDiagonal_injective σ a)
    (measurableSet_fundamentalDomain _ (isDiscrete_frameUnitaryDiagonal σ a))
    (fundamentalDomain_unique _ (isDiscrete_frameUnitaryDiagonal σ a)) μ b e hσ dx dw dy ν hn
    (realUnitaryAction σ a) (finiteUnitaryAction σ a) (adelicUnitaryAction_isometry σ a)
    (continuous_adelicUnitaryAction σ a) (adelicUnitaryAction_mul σ a)
    (adelicUnitaryAction_diagonal σ a) m (frameUnitaryDomain_ne_zero σ a μ) h

end Langlands.Global.WeilSiegel
