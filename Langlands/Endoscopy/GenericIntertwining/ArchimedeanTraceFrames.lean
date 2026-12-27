import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient

/-! # Standard-character factors for mixed real and complex root coordinates -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S F : ParabolicPair R} (B : RootBases F)
  (J : Dual ℝ F.splitPart → Bool) (hs : S.splitPart ≤ F.splitPart)
  (b : WeylLift S Q) (w : WeylLift P Q)

/-- The frame is shortened by a factor of `√2` in each real direction of a trace plane. -/
def traceUnit (z : Bool) : ℝˣ :=
  if z then (Units.mk0 (Real.sqrt 2) (by positivity))⁻¹ else 1

/-- Mark the fine weight spaces with complex trace coordinates by `true`. -/
def traceFrame : RootBases F where
  basis α := (B.basis α).unitsSMul fun _ => traceUnit (J α)

theorem traceFrame_vector (i : Index F) :
    (B.traceFrame J).vector i = (traceUnit (J i.1) : ℝ) • B.vector i := by
  simp only [vector, traceFrame, Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul_of_tower]

/-- Symmetric choices of trace weights are compatible with the opposite chart. -/
theorem cartanPaired_traceFrame (hc : B.CartanPaired) (hj : ∀ α, J (-α) = J α) :
    (B.traceFrame J).CartanPaired := by
  intro i hi
  obtain ⟨j,he⟩ := hc i hi
  have hneg : j.1 = -i.1 := by
    by_contra hn
    let V := ⨆ (γ) (_ : γ ≠ j.1), F.rootSpace γ
    have hd : Disjoint (F.rootSpace j.1) V := F.iSupIndep_rootSpace j.1
    have hv : B.vector j ∈ V := by
      rw [he]
      apply (le_iSup₂ (f := fun γ (_ : γ ≠ j.1) => F.rootSpace γ) _ (Ne.symm hn) :
        F.rootSpace (-i.1) ≤ V)
      exact (F.rootSpace (-i.1)).neg_mem (F.dagger_mem_rootSpace (B.basis i.1 i.2).property)
    exact (B.basis j.1).ne_zero j.2 (Subtype.ext
      (Submodule.disjoint_def.mp hd (B.vector j) (B.basis j.1 j.2).property hv))
  refine ⟨j, ?_⟩
  rw [B.traceFrame_vector, B.traceFrame_vector, hneg, hj, he, map_smul R.dagger.linear, smul_neg]

/-- Index in the fine frame of the selected inversion vector. -/
def fineIndex (k : Fin (finrank ℝ w.reverseSpace)) : Index F :=
  ((B.mem_coarsen_inversionBasis hs b w _).mp (Set.mem_range_self k)).choose

theorem fineIndex_spec (k : Fin (finrank ℝ w.reverseSpace)) :
    R.ad b.rep (B.vector (B.fineIndex hs b w k)) = ((B.coarsen hs).inversionBasis b w k : 𝔸) :=
  ((B.mem_coarsen_inversionBasis hs b w _).mp (Set.mem_range_self k)).choose_spec

/-- Count the marked real coordinates after all inversion and transport choices. -/
def traceCount : ℕ :=
  (Finset.univ.filter fun k => J (B.fineIndex hs b w k).1).card

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

private theorem traceHaar :
    (((B.traceFrame J).coarsen hs).inversionBasis b w).addHaar =
      ENNReal.ofReal (Real.sqrt 2 ^ B.traceCount J hs b w) •
        ((B.coarsen hs).inversionBasis b w).addHaar := by
  let I := Fin (finrank ℝ w.reverseSpace)
  let D := (B.coarsen hs).inversionBasis b w
  let s := fun k : I => traceUnit (J (B.fineIndex hs b w k).1)
  let A := D.unitsSMul s
  have he : A.addHaar = (((B.traceFrame J).coarsen hs).inversionBasis b w).addHaar := by
    apply addHaar_eq_of_subset
    intro k
    apply ((B.traceFrame J).mem_coarsen_inversionBasis hs b w _).mpr
    refine ⟨B.fineIndex hs b w k, ?_⟩
    rw [B.traceFrame_vector, map_smul, B.fineIndex_spec]
    simp only [A, Basis.unitsSMul_apply, Units.smul_def]
    rfl
  let e := ContinuousLinearEquiv.refl ℝ w.reverseSpace
  have hu := CoordinateHaar.factor_of_units A D e (Equiv.refl I) s (by
    intro k
    simp only [A, Equiv.refl_symm, Equiv.refl_apply, Basis.unitsSMul_apply, Units.smul_def]
    rfl)
  have hf : (∏ k, |(s k : ℝ)|)⁻¹ = Real.sqrt 2 ^ B.traceCount J hs b w := by
    rw [← Finset.prod_inv_distrib, traceCount, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [s]
    cases J (B.fineIndex hs b w k).1 <;>
      simp [traceUnit, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hm := CoordinateHaar.map_addHaar A D e (Equiv.refl I)
  rw [hu, hf] at hm
  rw [← he]
  exact (Measure.map_id (μ := A.addHaar)).symm.trans hm

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

theorem traceFrame_rootVolume (r : ℝ≥0) :
    ((B.traceFrame J).coarsen hs).rootVolume r b w =
      ENNReal.ofReal (Real.sqrt 2 ^ B.traceCount J hs b w) • (B.coarsen hs).rootVolume r b w := by
  rw [rootVolume, rootVolume, B.traceHaar, smul_comm, Measure.map_smul _ w.expDomain.measurable.aemeasurable]

/-- In raw real coordinates, `m` complex trace parameters cost `2 ^ m` in addition to the
uniform change of real character in the entire inversion dimension. -/
theorem mixed_rootVolume (a : ℝˣ) {m : ℕ} (hm : B.traceCount J hs b w = 2 * m) :
    ((B.traceFrame J).coarsen hs).rootVolume (RootSpectrum.realScale a) b w =
      ENNReal.ofReal (2 ^ m * Real.sqrt |a.val| ^ finrank ℝ w.reverseSpace) •
        (B.coarsen hs).rootVolume 1 b w := by
  rw [B.traceFrame_rootVolume, hm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    real_rootVolume, smul_smul, ENNReal.ofReal_mul (by positivity)]

theorem unitary_rootVolume (a : ℝˣ) (hm : B.traceCount J hs b w = 2)
    (hd : finrank ℝ w.reverseSpace = 3) :
    ((B.traceFrame J).coarsen hs).rootVolume (RootSpectrum.realScale a) b w =
      ENNReal.ofReal ((2 * |a.val|) * Real.sqrt |a.val|) • (B.coarsen hs).rootVolume 1 b w := by
  rw [B.mixed_rootVolume J hs b w a (m := 1) hm, hd, pow_one, pow_succ, Real.sq_sqrt (abs_nonneg _),
    mul_assoc]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
