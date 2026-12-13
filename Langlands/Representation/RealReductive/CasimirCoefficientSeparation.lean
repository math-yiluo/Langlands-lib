import Langlands.Representation.RealReductive.CartanLengthConjugation
import Langlands.Representation.RealReductive.CasimirTensorInvariance
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition
import Langlands.Representation.RealReductive.ScalarCharacterTestSeparationProof

/-! # Separation by coefficients with scalar Casimir -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory Function
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

namespace RealReductiveGroup

open private complexRegularMatrix_injective complexRegularMatrix_dagger from
  Langlands.Representation.RealReductive.CartanLengthConjugation

/-- The complexified left regular matrix of the element representing `g`. -/
def groupRegularMatrix (R : RealReductiveGroup A G) :
    G →* Matrix (Fin (Module.finrank ℝ A)) (Fin (Module.finrank ℝ A)) ℂ :=
  R.complexRegularMatrix.toMonoidHom.comp ((Units.coeHom A).comp R.toUnits)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem groupRegularMatrix_spec (R : RealReductiveGroup A G) :
    Continuous R.groupRegularMatrix ∧ Injective R.groupRegularMatrix ∧
      ∀ g, R.groupRegularMatrix (R.cartan g)⁻¹ = star (R.groupRegularMatrix g) := by
  refine ⟨R.complexRegularMatrix.toLinearMap.continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp R.isEmbedding.continuous), fun _ _ h =>
      R.toUnits_injective (Units.ext (complexRegularMatrix_injective R h)), fun g => ?_⟩
  change R.complexRegularMatrix (R.toUnits (R.cartan g)⁻¹ : A) = _
  rw [map_inv, R.toUnits_cartan, R.cartanUnits_apply, inv_inv]
  exact complexRegularMatrix_dagger R _

variable {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

theorem CasimirForm.IsAdaptedBasis.envelopingAdjoint_casimir (hY : B.IsAdaptedBasis Y s) (g : G) :
    R.envelopingAdjoint g (R.casimir Y s) = R.casimir Y s := by
  let Φ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra →ₗ[ℂ] U :=
    ((LinearMap.mul ℂ U).comp (gen).toLinearMap).compl₂ (gen).toLinearMap
  simp only [casimir, map_sum, map_smul, map_mul, envelopingAdjoint_ι]
  exact hY.sum_smul_bilin_complexAdjoint g Φ

end RealReductiveGroup

open private finiteDimensionalGK_irreducible from
  Langlands.Representation.RealReductive.ScalarCharacterIntegralSeparationProof

variable {B : R.CasimirForm} {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

/-- A scalar Casimir on a nonzero finite-dimensional module is the value of
some character of the center, even when the entire center is not scalar. -/
theorem exists_character_of_scalar_center {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L))
    (c : ℂ) (h : UniversalEnvelopingAlgebra.lift ℂ d z = algebraMap ℂ (Module.End ℂ V) c) :
    ∃ χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ, χ z = c := by
  have hfin : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v) := fun _ => inferInstance
  by_contra! hχ
  have hbot : (UniversalEnvelopingAlgebra.lift ℂ d z).maxGenEigenspace c ≤ ⊥ := by
    rw [maxGenEigenspace_center_eq_iSup d hfin]
    refine iSup_le fun ψ => iSup_le fun he => ?_
    by_cases hz : generalizedEigenspace d ψ = ⊥
    · exact hz.le
    obtain ⟨χ, hχ'⟩ := exists_algHom_of_generalizedEigenspace_ne_bot d hz hfin
    exact (hχ χ ((hχ' z).trans he)).elim
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact hx ((Submodule.mem_bot ℂ).mp (hbot (Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (by rw [h]; rfl)))))

theorem exists_casimirCharacter_of_irreducible (hY : B.IsAdaptedBasis Y s)
    (hΩ : R.casimir Y s ∈ R.envelopingCenter) (V : HilbertRepresentation.{v,w} G)
    [FiniteDimensional ℂ V.Space] (hi : V.IsIrreducible) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) (R.casimir Y s) =
        algebraMap ℂ _ (χ ⟨R.casimir Y s, hΩ⟩) := by
  let d := harishChandraLieAction R V.toFrechet
  let H := harishChandraSpace R V.toFrechet
  have hIrr := finiteDimensionalGK_irreducible R V hi
  have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
  have hAdm : IsAdmissibleLC V.action R.maximalCompact := fun _ _ _ => inferInstance
  have hGK := hHC.2.2
  have hs : ∃ c : ℂ, envelopingAction d (R.casimir Y s) = algebraMap ℂ (Module.End ℂ H) c := by
    refine hIrr.exists_eq_algebraMap_of_commute (isAdmissibleGKModule_of_isHarishChandraModuleOf hAdm hHC)
      hGK.1 hGK.2.1 _ ?_ ?_
    · intro k
      refine LinearMap.ext fun x => ?_
      have h := rep_lift_eq R hGK k (R.casimir Y s) x
      rw [hY.envelopingAdjoint_casimir] at h
      exact h.symm
    · intro X
      apply Commute.symm
      have h := congrArg (envelopingAction d)
        ((Subalgebra.mem_center_iff.mp hΩ) (UniversalEnvelopingAlgebra.ι ℂ X))
      simpa only [commute_iff_eq, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h
  obtain ⟨c, hc⟩ := hs
  let : Nontrivial H := hIrr.1
  let : FiniteDimensional ℂ H := FiniteDimensional.of_injective
    (R.finiteDimensionalHarishChandraEquiv V).toLinearMap (R.finiteDimensionalHarishChandraEquiv V).injective
  obtain ⟨χ, hχ⟩ := exists_character_of_scalar_center d ⟨R.casimir Y s, hΩ⟩ c hc
  exact ⟨χ, hχ.symm ▸ hc⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private theorem integrable_pairing {f : G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (V : HilbertRepresentation.{v,0} G) (x : V.Space) (F : V.Space →L[ℂ] ℂ) :
    Integrable (fun g => f g * F (V.action g x)) μ :=
  (hf.mul (F.continuous.comp (V.continuous_action.comp (continuous_id.prodMk continuous_const))))
    |>.integrable_of_hasCompactSupport hc.mul_right

theorem eq_zero_of_casimirCoefficient (hY : B.IsAdaptedBasis Y s)
    (hΩ : R.casimir Y s ∈ R.envelopingCenter) {f : G → ℂ}
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hScalar : ∀ (V : HilbertRepresentation.{v,0} G) [FiniteDimensional ℂ V.Space]
      (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) (R.casimir Y s) =
        algebraMap ℂ _ (χ ⟨R.casimir Y s, hΩ⟩) →
      ∀ (x : V.Space) (F : V.Space →L[ℂ] ℂ), (∫ g, f g * F (V.action g x) ∂μ) = 0) : f = 0 := by
  have := R.t2Space
  let adj := fun g => (R.cartan g)⁻¹
  have hAll (d : ℕ) (V : HilbertRepresentation.{v, 0} G) (hFd : FiniteDimensional ℂ V.Space)
      (hd : Module.finrank ℂ V.Space = d)
      (hAdj : ∀ (g : G) (x y : V.Space), ⟪V.action (adj g) x, y⟫_ℂ = ⟪x, V.action g y⟫_ℂ) :
      ∀ (x : V.Space) (F : V.Space →L[ℂ] ℂ), (∫ g, f g * F (V.action g x) ∂μ) = 0 := by
    induction d using Nat.strong_induction_on generalizing V with
    | h d ih =>
      let : FiniteDimensional ℂ V.Space := hFd
      intro x F
      by_cases hIrr : V.IsIrreducible
      · obtain ⟨χ, hχ⟩ := exists_casimirCharacter_of_irreducible hY hΩ V hIrr
        exact hScalar V χ hχ x F
      by_cases hNontrivial : Nontrivial V.Space
      · have hProper : ∃ S : Submodule ℂ V.Space,
            (∀ g y, y ∈ S → V.action g y ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
          by_contra! h
          exact hIrr ⟨hNontrivial, fun S _ hS => or_iff_not_imp_left.mpr (h S hS)⟩
        obtain ⟨S, hS, hBot, hTop⟩ := hProper
        have hPerp (g : G) (y : V.Space) (hy : y ∈ Sᗮ) : V.action g y ∈ Sᗮ :=
          (S.mem_orthogonal _).mpr fun z hz => (hAdj g z y).symm.trans
            ((S.mem_orthogonal _).mp hy (V.action (adj g) z) (hS (adj g) z hz))
        have hSmaller (W : Submodule ℂ V.Space) (hW : W ≠ ⊤) : Module.finrank ℂ W < d := by
          rw [← hd]
          simpa only [finrank_top] using
            Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
        have hZero (W : Submodule ℂ V.Space) (hW : W ≠ ⊤)
            (hInv : ∀ g y, y ∈ W → V.action g y ∈ W) (y : W) :
            (∫ g, f g * F (V.action g (y : V.Space)) ∂μ) = 0 := by
          exact ih (Module.finrank ℂ W) (hSmaller W hW) (V.invariantSubspace W hInv)
            (show FiniteDimensional ℂ W by infer_instance) rfl (fun g a b => hAdj g a.val b.val)
            y (F.comp W.subtypeL)
        let y := S.orthogonalProjectionOnto x
        let z := Sᗮ.orthogonalProjectionOnto x
        have hx : (y : V.Space) + (z : V.Space) = x := S.starProjection_add_starProjection_orthogonal x
        have hy := hZero S hTop hS y
        have hz := hZero Sᗮ (fun h => hBot ((S.orthogonal_eq_top_iff).mp h)) hPerp z
        rw [← hx]
        simp only [map_add, mul_add]
        rw [integral_add (integrable_pairing μ hf hComp V y F)
          (integrable_pairing μ hf hComp V z F), hy, hz, add_zero]
      · let : Subsingleton V.Space := not_nontrivial_iff_subsingleton.mp hNontrivial
        simp [Subsingleton.elim x (0 : V.Space)]
  refine starMatrixCoefficientSeparation.{v, 0} G adj
    ⟨_, inferInstance, inferInstance, R.groupRegularMatrix, R.groupRegularMatrix_spec⟩ μ
    inferInstance inferInstance f hf hComp ?_
  intro ι _ _ ρ hρ hStar i j
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let V : HilbertRepresentation.{v, 0} G :=
    { Space := EuclideanSpace ℂ ι
      action := L.toMonoidHom.comp ρ
      continuous_action := by
        apply continuous_induced_rng.mpr
        apply continuous_pi
        intro k
        change Continuous (fun z : G × EuclideanSpace ℂ ι => ∑ l, ρ z.1 k l * z.2 l)
        exact continuous_finsetSum _ fun l _ =>
          ((hρ.matrix_elem k l).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 (fun _ : ι => ℂ) l).comp continuous_snd) }
  have hAdj (g : G) (x y : V.Space) : ⟪V.action (adj g) x, y⟫_ℂ = ⟪x, V.action g y⟫_ℂ := by
    change ⟪L (ρ (adj g)) x, y⟫_ℂ = ⟪x, L (ρ g) y⟫_ℂ
    have hL : L (ρ (adj g)) = (L (ρ g)).adjoint :=
      (congrArg L (hStar g)).trans (map_star L (ρ g))
    exact (congrArg (fun T => ⟪T x, y⟫_ℂ) hL).trans
      (ContinuousLinearMap.adjoint_inner_left (L (ρ g)) y x)
  let x : V.Space := WithLp.toLp 2 (Pi.single j 1)
  let coord : V.Space →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) i
  have hEval (g : G) : coord (V.action g x) = ρ g i j :=
    congrFun (Matrix.mulVec_single_one (ρ g) j) i
  simp_rw [← hEval]
  exact hAll _ V (show FiniteDimensional ℂ (EuclideanSpace ℂ ι) by infer_instance) rfl hAdj x coord

theorem eq_of_casimirCoefficient (hY : B.IsAdaptedBasis Y s)
    (hΩ : R.casimir Y s ∈ R.envelopingCenter) {f p : G → ℂ}
    (hf : Continuous f) (hComp : HasCompactSupport f) (hp : Continuous p) (hPc : HasCompactSupport p)
    (hScalar : ∀ (V : HilbertRepresentation.{v,0} G) [FiniteDimensional ℂ V.Space]
      (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R V.toFrechet) (R.casimir Y s) =
        algebraMap ℂ _ (χ ⟨R.casimir Y s, hΩ⟩) →
      ∀ (x : V.Space) (F : V.Space →L[ℂ] ℂ), (∫ g, f g * F (V.action g x) ∂μ) =
        ∫ g, p g * F (V.action g x) ∂μ) : f = p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_casimirCoefficient μ hY hΩ (hf.sub hp) (hComp.sub hPc)
  intro V hV χ hχ x F
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_pairing μ hf hComp V x F) (integrable_pairing μ hp hPc V x F),
    hScalar V χ hχ x F, sub_self]

end Langlands.RealReductive
