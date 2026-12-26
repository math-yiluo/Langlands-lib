import Langlands.Endoscopy.LieKernel.Weyl
import Langlands.Endoscopy.LieKernel.WeylConcrete
import Langlands.Endoscopy.LieKernel.WeylDensity
import Langlands.Endoscopy.LieKernel.RegularLocusProof
import Langlands.Endoscopy.LieKernel.CartansProof

/-! # Weyl integration on the rational Lie algebra -/

noncomputable section
open scoped Topology NNReal ENNReal

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace WeylProof

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- **The orbit decomposition of the self-dual measure.** If the regular points are conull and
every Weyl group of a chosen Cartan is finite and nonempty, then the self-dual measure of the Lie
algebra is the sum over the chosen Cartans of the images, under `(z, T g) ↦ g⁻¹ • z` on
`𝔱(F) × T(F)\G(F)`, of the product of `cartanDensity` times the self-dual measure of the Cartan
with the quotient measure, each divided by the order of its Weyl group. -/
theorem dx_eq_sum {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization)
    (C : Cartans G) (hw : ∀ i, 0 < weylOrder G (C.point i))
    (hreg : ∀ᵐ z ∂P.dx, Regular G z) :
    P.dx = ∑ i, (((weylOrder G (C.point i) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
      (((P.dZ (C.point i)).withDensity
          (fun z => (WeylConcrete.cartanDensity N (C.point i) z : ℝ≥0∞))).prod
        (P.measures (C.point i) (C.regular i)).ν).map (WeylFibres.orb (C.regular i)) := by
  have hsum : ∀ i, (((weylOrder G (C.point i) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
      (((P.dZ (C.point i)).withDensity
          (fun z => (WeylConcrete.cartanDensity N (C.point i) z : ℝ≥0∞))).prod
        (P.measures (C.point i) (C.regular i)).ν).map (WeylFibres.orb (C.regular i)) =
      P.dx.restrict
        (WeylFibres.orb (C.regular i) '' (WeylFibres.generic (C.point i) ×ˢ Set.univ)) := by
    intro i
    have hne : (weylOrder G (C.point i) : ℝ≥0) ≠ 0 := by exact_mod_cast (hw i).ne'
    rw [WeylConcrete.map_orbit_cartan P N (C.regular i) (hw i), smul_smul, ENNReal.coe_inv hne,
      ENNReal.coe_natCast, ENNReal.inv_mul_cancel (by exact_mod_cast (hw i).ne')
        (ENNReal.natCast_ne_top _), one_smul]
  rw [Finset.sum_congr rfl fun i _ => hsum i, ← Measure.sum_fintype,
    ← Measure.restrict_iUnion (fun i j hij => WeylFibres.disjoint_image C hij)
      (fun i => WeylFibres.measurableSet_image (C.regular i))]
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  filter_upwards [hreg] with z hz
  exact Set.mem_iUnion.mpr (WeylFibres.exists_mem_image C hz)

end WeylProof

/-- **Weyl integration on the Lie algebra.** For a connected reductive group over a
characteristic-zero nonarchimedean local field and coherent orbit measures, the ordinary Weyl
integration formula holds, and so does its extension to products of a test function with an
invariant function whose product is absolutely integrable. -/
theorem weyl : WeylStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P hcoh
  obtain ⟨-, hae, hcart⟩ := RegularLocusProof.regularLocus G hG
  have hw : ∀ x, Regular G x → 0 < weylOrder G x := (cartans G hG).2
  have hdx : P.dx.IsAddHaarMeasure := by
    have : IsModuleTopology F (Space G) := ⟨rfl⟩
    have := IsModuleTopology.isTopologicalAddGroup F (Space G)
    have := locallyCompactSpace_of_finiteDimensional F (Space G)
    have := secondCountableTopology_of_finiteDimensional F (Space G)
    have := compactOpenExhaustion_of_finiteDimensional F (Space G)
    exact isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
  have hreg := hae P.dx hdx
  have key : ∀ (N : P.Normalization) (C : Cartans G) (i : Fin C.n),
      ∀ᵐ z ∂P.dZ (C.point i), Regular G z.val ∧ torus G z.val = torus G (C.point i) ∧
        ((WeylConcrete.cartanDensity N (C.point i) z : ℝ≥0) : ℝ) =
          N.b z.val / N.a * lieDiscriminantFactor F z.val ^ 2 := by
    intro N C i
    have hx := C.regular i
    filter_upwards [(hcart _ hx).1 (P.dZ (C.point i))
      (WeylConcrete.isAddHaarMeasure_dZ_dQ P hx).1] with z hz'
    obtain ⟨hz, ht⟩ := hz'
    have hc : Cartan G z.val = Cartan G (C.point i) :=
      (WeylCartanFacts.cartan_eq_iff_torus_eq hx hz).mpr ht
    refine ⟨hz, ht, ?_⟩
    have hgen : z ∈ WeylFibres.generic (C.point i) := hc
    rw [WeylConcrete.cartanDensity, Set.indicator_of_mem hgen,
      WeylDensity.b_eq_of_cartan_eq P N hcoh hx hz hc,
      Real.coe_toNNReal _ (mul_nonneg (div_nonneg (N.toralPositive _ hx).le N.positive.le)
        (sq_nonneg _))]
  refine ⟨fun N C f => ?_, fun N C f h hh _ _ hint => ?_⟩
  · exact weylSum_one_of_eq_sum_map P hcoh N C
      (fun i => WeylConcrete.cartanDensity N (C.point i))
      (fun i => WeylConcrete.measurable_cartanDensity N (C.regular i))
      (fun i => WeylFibres.orb (C.regular i)) (fun i => WeylFibres.measurable_orb (C.regular i))
      (fun i z g => rfl) (fun i => (hw _ (C.regular i)).ne') (key N C)
      (WeylProof.dx_eq_sum P N C (fun i => hw _ (C.regular i)) hreg) f
  · exact weylSum_of_eq_sum_map P hcoh N C
      (fun i => WeylConcrete.cartanDensity N (C.point i))
      (fun i => WeylConcrete.measurable_cartanDensity N (C.regular i))
      (fun i => WeylFibres.orb (C.regular i)) (fun i => WeylFibres.measurable_orb (C.regular i))
      (fun i z g => rfl) (fun i => (hw _ (C.regular i)).ne') (key N C)
      (WeylProof.dx_eq_sum P N C (fun i => hw _ (C.regular i)) hreg) f h hh hint

end Langlands.Endoscopy.LieKernel
