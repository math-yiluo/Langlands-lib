import Langlands.Stabilization.Ordinary.Spectral.LevelTensor

/-! A product of continuous local densities for the trace of a full convolution on a height fibre. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.LevelTensor

open KernelRank CentralDatum.Level LocalHeightProduct
open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable Measures.haar secondCountableDomain finite_fibre

private theorem diagonal_integral {D : Type} [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    (r : UnitaryClass.{0,0} D) (dg : Measure D) [IsFiniteMeasureOnCompacts dg]
    (a : C_c(D, ℂ)) {J : Type} [Fintype J] (w : J → r.model.P.space) :
    (∑ j, ⟪w j,r.integratedLinear dg a (w j)⟫_ℂ) =
      ∫ g, a g * ∑ j, ⟪w j,UnitaryOrbit.action r.model g (w j)⟫_ℂ ∂dg := by
  have hc (j) : Continuous (fun g => r.model.act g (w j)) :=
    continuous_induced_rng.mpr (r.model.continuous (w j).val)
  have hi (j) : Integrable (fun g => a g • r.model.act g (w j)) dg :=
    (a.continuous.smul (hc j)).integrable_of_hasCompactSupport a.hasCompactSupport.smul_right
  have hj (j) : Integrable (fun g => a g * ⟪w j,UnitaryOrbit.action r.model g (w j)⟫_ℂ) dg :=
    (a.continuous.mul (continuous_const.inner (hc j))).integrable_of_hasCompactSupport
      a.hasCompactSupport.mul_right
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hj j]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪w j,r.model.integrated dg a (w j)⟫_ℂ = _
  rw [UnitaryModel.integrated_apply, ← integral_inner (hi j)]
  exact integral_congr_ae (ae_of_all _ fun g => inner_smul_right _ _ _)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))
    {π : L.Unitary.{0}} (τ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))
    (f : C_c(L.Domain, ℂ)) [∀ v, FiniteDimensional ℂ (image Q τ f v)]

/-- One finite diagonal per place. The choice depends only on the outside kernel,
compact subgroups and local representations. -/
def density (v : L.V) : C(PlaceGroupPoints F G v.val, ℂ) :=
  let w := fun j => (stdOrthonormalBasis ℂ (image Q τ f v) j).val
  ⟨fun g => ∑ j, ⟪w j,UnitaryOrbit.action (τ v).model g (w j)⟫_ℂ,
    continuous_finsetSum _ fun j _ => continuous_const.inner
      (continuous_induced_rng.mpr ((τ v).model.continuous (w j).val))⟩

variable {τ} (p : LevelTensor π τ)

private theorem grid_sum (g : L.Domain) :
    let e := fun v => stdOrthonormalBasis ℂ (image Q τ f v)
    let w := p.toPureFamily.grid (image Q τ f) e
    (∑ j, ⟪w j, UnitaryOrbit.action π.val.model g (w j)⟫_ℂ) =
      ∏ v, density Q τ f v (g.val v) := by
  dsimp only [PureFamily.grid, density, ContinuousMap.coe_mk]
  simp only [p.action, p.inner_tensor, Fintype.prod_sum]

variable [LocallyOfFiniteType G.X.hom] (m : L.Measures)
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]

include p in
/-- The convolution itself may couple the places. The finite local diagonals are
uniform in both the fibre and the middle factor. -/
theorem fibre_density (b : C_c(L.Domain, ℂ)) (g : L.Domain) :
    fibreTrace L dy π (outerProduct m f b) g = ∫ y,
      outerProduct m f b (translate L g y) *
        ∏ v, density Q τ f v (g.val v * (y v).val) ∂Measure.pi dy := by
  let e := fun v => stdOrthonormalBasis ℂ (image Q τ f v)
  let w := p.toPureFamily.grid (image Q τ f) e
  let a := outerProduct m f b
  have hd (t : L.Domain) : (∑ j, ⟪w j,UnitaryOrbit.action π.val.model t (w j)⟫_ℂ) =
      ∏ v, density Q τ f v (t.val v) := grid_sum Q f p t
  refine (trace_grid Q p m dy f b g e).2.trans ((diagonal_integral π.val _ a w).trans ?_)
  simp only [hd]
  have hc : Continuous (fun t : L.Domain => a t * ∏ v, density Q τ f v (t.val v)) :=
    a.continuous.mul (continuous_finsetProd _ fun v _ => (density Q τ f v).continuous.comp
      ((continuous_apply v).comp continuous_subtype_val))
  exact integral_map (closed_translate L g).continuous.measurable.aemeasurable
    hc.aestronglyMeasurable

variable {m Q} (R : Factors.Realization m Q) (τ)

/-- Compact admissibility for the individual local models. -/
def Admissible (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))
    (τ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val)) : Prop :=
  ∀ v, IsAdmissibleGKModule
    (linearRepresentation ((UnitaryOrbit.action (τ v).model).comp (Q v).H.subtype))

theorem finite_level (ha : Admissible Q τ) (i : Factors.Index Q) (v : L.V) :
    FiniteDimensional ℂ (image Q τ (R.level i).kernel v) := by
  refine image_finite Q τ _ ?_ v (ha v)
  exact finite_product _ (Factors.subgroup Q) (fun t => (Q t).H)
    (fun t => (Factors.outer Q i t : PlaceGroupPoints F G t.val → ℂ))
    (fun k => k.property) (fun t => (Q t).finite (i t))

def factor (ha : Admissible Q τ) (i : Factors.Index Q) (v : L.V) :
    C(PlaceGroupPoints F G v.val, ℂ) :=
  letI := finite_level τ R ha i
  density Q τ (R.level i).kernel v

variable {τ}

include p in
theorem fibre_factor (ha : Admissible Q τ) (i : Factors.Index Q) (b : C_c(L.Domain, ℂ))
    (g : L.Domain) :
    let a := outerProduct m (R.level i).kernel b
    fibreTrace L dy π a g = ∫ y, a (translate L g y) *
      ∏ v, factor τ R ha i v (g.val v * (y v).val) ∂Measure.pi dy := by
  let := finite_level τ R ha i
  exact fibre_density Q (R.level i).kernel p m dy b g

end Langlands.Stabilization.Ordinary.Spectral.LevelTensor
