import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberRays
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallUnitCoordinate

/-! # Logarithms and volumes for a root subgroup parametrizing a wall quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.HarmonicAnalysis _root_.MeasureTheory _root_.MeasureTheory.Measure Module
open scoped NNReal

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {F : Type*} [RCLike F]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Real linear coordinates obtained by taking the logarithm of the upper unipotent. -/
structure UpperLog (w : WeylLift P Q) (φ : SL2.G F →* G) where
  linear : F ≃ₗ[ℝ] w.reverseSpace
  exp_eq : ∀ x, ((w.reverseExpHomeomorph (linear x)).val : G) = φ (sl2Upper x)

namespace UpperLog

variable {φ : SL2.G F →* G}

private theorem exp_lie (w : WeylLift P Q) (X : R.lieAlgebra) (h : (X : 𝔸) ∈ w.reverseSpace) :
    ((w.reverseExpHomeomorph ⟨X,h⟩).val : G) = R.exp X := by
  apply R.toUnits_injective
  rw [w.toUnits_reverseExpHomeomorph]
  apply Units.ext
  rw [coe_expUnit, R.coe_toUnits_exp]

private theorem log_exists {A : Set G} (h : RootImages φ (R.expSet w.reverseSpace) A) :
    ∃ e : F ≃ w.reverseSpace, ∀ x, ((w.reverseExpHomeomorph (e x)).val : G) = φ (sl2Upper x) := by
  let f (X : w.reverseSpace) := ((w.reverseExpHomeomorph X).val : G)
  have hi : Function.Injective f := fun _ _ he =>
    w.reverseExpHomeomorph.injective (Subtype.ext (Subtype.ext he))
  have hv : ∀ x, ∃ X, f X = φ (sl2Upper x) := by
    intro x
    obtain ⟨X,hX,hg⟩ := h.upper.le (Set.mem_range_self x)
    exact ⟨⟨X,hX⟩, (exp_lie w X hX).trans hg⟩
  choose e he using hv
  refine ⟨Equiv.ofBijective e ⟨fun x y hxy => h.embedding.injective
    ((he x).symm.trans ((congrArg f hxy).trans (he y))), ?_⟩, he⟩
  intro X
  have hl : w.reverseSpace ≤ R.lieAlgebra.toSubmodule :=
    (show w.reverseSpace ≤ Q.nilradical from inf_le_left).trans
      (iSup₂_le fun _ _ _ hx => (Q.mem_rootSpace.mp hx).1)
  let Y : R.lieAlgebra := ⟨X.val, hl X.property⟩
  obtain ⟨x,hx⟩ := h.upper.ge (show R.exp Y ∈ R.expSet w.reverseSpace from ⟨Y,X.property,rfl⟩)
  exact ⟨x, hi ((he x).trans (hx.trans (exp_lie w Y X.property).symm))⟩

section Log

variable {e : F ≃ w.reverseSpace}
  (he : ∀ x, ((w.reverseExpHomeomorph (e x)).val : G) = φ (sl2Upper x))
  (hc : Continuous fun x => φ (sl2Upper x))

include he hc in
private theorem scalar (s : ℝ) (x : F) : e (s • x) = s • e x := by
  let f (t : ℝ) := Q.nilradicalExpHomeomorph (w.reverseInclusion (e (t • x)))
  have hf (t : ℝ) : (f t : G) = φ (sl2Upper (t • x)) := he _
  have hcont : Continuous f := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    exact (hc.comp (continuous_id.smul (continuous_const (y := x)))).congr (fun t => (hf t).symm)
  have ha (a b : ℝ) : f (a + b) = f a * f b := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hf, hf, hf, add_smul, SL2.sl2Upper_add, map_mul]
  have h := Wall.radical_line Q f hcont ha s
  simp only [f, one_smul, Homeomorph.symm_apply_apply] at h
  exact Subtype.ext (congrArg (fun z : Q.nilradical => (z : 𝔸))
    (Q.nilradicalExpHomeomorph.injective h.symm))

include he hc in
private theorem commute (x y : F) : Commute (e x : 𝔸) (e y : 𝔸) := by
  have h (t : ℝ) (z : F) : NormedSpace.exp (t • (e z : 𝔸)) =
      (R.toUnits (φ (sl2Upper (t • z))) : 𝔸) := by
    rw [← he, scalar he hc, w.toUnits_reverseExpHomeomorph, coe_expUnit]
    rfl
  apply commute_of_forall_exp_smul
  intro s
  apply Commute.symm
  apply commute_of_forall_exp_smul
  intro t
  rw [h, h]
  have hh : Commute (φ (sl2Upper (t • y))) (φ (sl2Upper (s • x))) := by
    unfold Commute SemiconjBy
    rw [← map_mul, ← map_mul, ← SL2.sl2Upper_add, ← SL2.sl2Upper_add, add_comm]
  exact (hh.map R.toUnits).map (Units.coeHom 𝔸)

set_option maxHeartbeats 800000 in
theorem exists_of_images {A : Set G} (h : RootImages φ (R.expSet w.reverseSpace) A) :
    Nonempty (UpperLog w φ) := by
  obtain ⟨f,hf⟩ := log_exists h
  refine ⟨⟨{ toEquiv := f, map_smul' := scalar hf h.embedding.continuous, map_add' := ?_ }, hf⟩⟩
  intro x y
  apply w.reverseExpHomeomorph.injective
  apply Subtype.ext
  apply Subtype.ext
  change ((w.reverseExpHomeomorph (f (x + y))).val : G) = ((w.reverseExpHomeomorph (f x + f y)).val : G)
  rw [hf, SL2.sl2Upper_add, map_mul, ← hf, ← hf]
  apply R.toUnits_injective
  apply Units.ext
  rw [map_mul, Units.val_mul, w.toUnits_reverseExpHomeomorph,
    w.toUnits_reverseExpHomeomorph, w.toUnits_reverseExpHomeomorph,
    coe_expUnit, coe_expUnit, coe_expUnit, Submodule.coe_add,
    exp_add_of_commute' (commute hf h.embedding.continuous x y)]

end Log

variable (e : UpperLog w φ) (B : RootBases S) (b : WeylLift S Q)
    {n : ℕ} (hn : finrank ℝ F = n)

/-- Parameters of the inversion basis in the upper root coordinate. -/
def params : Fin n → F :=
  e.linear.symm ∘ B.inversionBasis b w ∘ finCongr (e.linear.finrank_eq.symm.trans hn).symm

theorem params_injective : Function.Injective (e.params B b hn) :=
  e.linear.symm.injective.comp ((B.inversionBasis b w).injective.comp (finCongr _).injective)

theorem basis_image (hb : b.rep = 1) :
    B.rayBasisExp (w.reverseSpace.map (R.ad b.rep⁻¹)) = Set.range fun i =>
      φ (sl2Upper (e.params B b hn i)) := by
  rw [B.rayBasisExp_inversion]
  let j := finCongr (e.linear.finrank_eq.symm.trans hn).symm
  have heq (i : Fin n) : φ (sl2Upper (e.params B b hn i)) =
      MulAut.conj b.rep⁻¹ ((w.reverseExpHomeomorph (B.inversionBasis b w (j i))).val : G) := by
    rw [← e.exp_eq, MulAut.conj_apply, hb, inv_one, inv_one, one_mul, mul_one]
    simp only [params, Function.comp_apply, LinearEquiv.apply_symm_apply, j]
  simp_rw [heq]
  exact (j.surjective.range_comp (fun i =>
    MulAut.conj b.rep⁻¹ ((w.reverseExpHomeomorph (B.inversionBasis b w i)).val : G))).symm

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace w.domain] [BorelSpace w.domain]

set_option maxHeartbeats 800000 in
theorem rootVolume (μ : Measure F) [IsAddHaarMeasure μ] {r : ℝ≥0}
    (hv : μ.real (parallelepiped (e.params B b hn)) = (r : ℝ) ^ n) :
    μ.map (w.expDomain ∘ e.linear) = B.rootVolume r b w := by
  let A := B.inversionBasis b w
  have hm : MeasurableEmbedding e.linear := e.linear.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have : IsAddHaarMeasure (μ.map e.linear) := e.linear.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have hd : finrank ℝ w.reverseSpace = n := e.linear.finrank_eq.symm.trans hn
  have he : e.linear ⁻¹' (parallelepiped A) = parallelepiped (e.params B b hn) := by
    change e.linear ⁻¹' (parallelepiped A) = parallelepiped ((e.linear.symm ∘ A) ∘ finCongr hd.symm)
    rw [parallelepiped_comp_equiv]
    change _ = parallelepiped (e.linear.symm.toLinearMap ∘ A)
    rw [← image_parallelepiped]
    exact (e.linear.toEquiv.image_symm_eq_preimage _).symm
  have heq : (μ.map e.linear) A.parallelepiped = ↑(r ^ finrank ℝ w.reverseSpace : ℝ≥0) := by
    apply (ENNReal.toReal_eq_toReal_iff' (A.parallelepiped.isCompact.measure_ne_top) ENNReal.coe_ne_top).mp
    change (μ.map e.linear (parallelepiped A)).toReal = _
    rw [hm.map_apply, he, ENNReal.coe_toReal, NNReal.coe_pow, hd]
    exact hv
  rw [← Measure.map_map w.expDomain.measurable hm.measurable, RootBases.rootVolume,
    addHaarMeasure_unique (μ.map e.linear) A.parallelepiped, heq]
  congr 1
  ext U
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Basis.addHaar_def, A]

end UpperLog
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
