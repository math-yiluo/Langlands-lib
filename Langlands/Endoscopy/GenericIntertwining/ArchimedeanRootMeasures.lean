import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootBases
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExponentialProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSameChamber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Compatible Haar measures from bases on the common split component -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure Module
open scoped NNReal

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem addHaar_eq_of_subset (A : Basis ι ℝ E) (B : Basis κ ℝ E)
    (h : ∀ i, A i ∈ Set.range B) : A.addHaar = B.addHaar := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    apply A.injective
    rw [← hf, ← hf, he]
  have hc := Fintype.card_congr (A.indexEquiv B)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩)
  have he : A = B.reindex e.symm := by
    ext i
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact (hf i).symm
  rw [he, Basis.addHaar_reindex]

theorem addHaar_eq_map (A : Basis ι ℝ E) : A.addHaar = volume.map A.equivFun.symm := by
  classical
  have := A.finiteDimensional_of_finite
  have he : (Pi.basisFun ℝ ι).map A.equivFun.symm = A := by
    ext i
    rw [Basis.map_apply, Pi.basisFun_apply, Basis.equivFun_symm_single]
  rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def]
  exact ((Pi.basisFun ℝ ι).map_addHaar A.equivFun.symm.toContinuousLinearEquiv).trans
    (congrArg Basis.addHaar he) |>.symm

end

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open WeylLift.CompactLabel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} (B : RootBases S) (r : ℝ≥0)
  (a : WeylLift S P) (b : WeylLift S Q) (c : WeylLift S T)

local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

/-- Lebesgue measure in the transported basis, with a scale for each real coordinate. -/
def additive : Measure (a.ratio b).reverseSpace :=
  r ^ finrank ℝ (a.ratio b).reverseSpace • (B.inversionBasis b (a.ratio b)).addHaar

theorem additive_haar (hr : r ≠ 0) : IsAddHaarMeasure (B.additive r a b) :=
  IsAddHaarMeasure.nnreal_smul _ (pow_ne_zero _ hr)

theorem sum_preserving (p : Product (a.ratio b) (b.ratio c) (a.ratio c))
    (h : (a.ratio b).NoCancellation (b.ratio c)) :
    MeasurePreserving (p.inversionSum h) ((B.additive r a b).prod (B.additive r b c))
      (B.additive r a c) := by
  let e := p.inversionSum h
  let A := B.inversionBasis b (a.ratio b)
  let D := B.inversionBasis c (b.ratio c)
  let C := B.inversionBasis c (a.ratio c)
  have he : ((A.prod D).map e.toLinearEquiv).addHaar = C.addHaar := by
    apply addHaar_eq_of_subset
    rintro (i|i) <;> rw [Basis.map_apply, Basis.prod_apply]
    · exact B.inversionBasis_left p h i
    · exact B.inversionBasis_right p h i
  have hn := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hn
  refine ⟨e.continuous.measurable, ?_⟩
  unfold additive
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_add, hn,
    Measure.map_smul _ e.continuous.measurable.aemeasurable, ← Basis.prod_addHaar,
    Basis.map_addHaar, he]

variable [MeasurableSpace (a.ratio b).domain] [BorelSpace (a.ratio b).domain]

/-- The exponential quotient measure defined by the common root coordinates. -/
def quotient : Measure (a.ratio b).domain := (B.additive r a b).map (a.ratio b).expDomain

theorem measureLaw (hr : r ≠ 0) : (a.ratio b).MeasureLaw (B.quotient r a b) := by
  have := B.additive_haar r a b hr
  exact (a.ratio b).measureLaw_expDomain _

theorem finite (hr : r ≠ 0) : IsFiniteMeasureOnCompacts (B.quotient r a b) := by
  have := B.additive_haar r a b hr
  exact (a.ratio b).finite_map_expDomain _

theorem sigmaFinite (hr : r ≠ 0) : SigmaFinite (B.quotient r a b) := by
  have := B.additive_haar r a b hr
  exact (a.ratio b).sigmaFinite_map_expDomain _

theorem nonzero (hr : r ≠ 0) : B.quotient r a b ≠ 0 := by
  have := B.additive_haar r a b hr
  exact (a.ratio b).map_expDomain_ne_zero _

theorem probability (he : (a.ratio b).inversions = ∅) :
    IsProbabilityMeasure (B.quotient r a b) := by
  let w := a.ratio b
  have : Subsingleton w.reverseSpace := by
    constructor
    intro X Y
    apply w.expDomain.injective
    exact (w.class_eq_one w.hasOppositeRepresentatives he _).trans
      (w.class_eq_one w.hasOppositeRepresentatives he _).symm
  let A := B.inversionBasis b w
  have hu : parallelepiped A = Set.univ := by
    have hn : (parallelepiped A).Nonempty := by
      by_contra! hempty
      have hz := A.addHaar_self
      rw [hempty, measure_empty] at hz
      exact zero_ne_one hz
    exact Set.eq_univ_of_forall fun x => (Subsingleton.elim hn.choose x) ▸ hn.choose_spec
  have hr : r ^ finrank ℝ w.reverseSpace = 1 := by
    rw [Module.finrank_zero_of_subsingleton, pow_zero]
  constructor
  change (B.additive r a b).map w.expDomain Set.univ = 1
  rw [Measure.map_apply w.expDomain.measurable MeasurableSet.univ, Set.preimage_univ,
    additive, hr, one_smul, ← hu]
  exact A.addHaar_self

variable [MeasurableSpace (b.ratio c).domain] [BorelSpace (b.ratio c).domain]
  [MeasurableSpace (a.ratio c).domain] [BorelSpace (a.ratio c).domain]

theorem productChart (hr : r ≠ 0) (h : (a.ratio b).NoCancellation (b.ratio c)) :
    RatioIntegral.ProductChart (a.ratio b) (b.ratio c) (a.ratio c)
      (B.quotient r a b) (B.quotient r b c) (B.quotient r a c) := by
  have hz : (a.ratio c).rep = (b.ratio c).rep * (a.ratio b).rep * ((1 : P.zeroLeviSubgroup) : G) :=
    (a.ratio_rep b c).trans (mul_one _).symm
  let p := h.product (a.ratio b).hasOppositeRepresentatives (b.ratio c).hasOppositeRepresentatives 1 hz
  have := B.additive_haar r b c hr
  have := B.additive_haar r a c hr
  exact ⟨p.oppositeProduct h, p.measurePreserving_expDomain h (B.sum_preserving r a b c p h)⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
