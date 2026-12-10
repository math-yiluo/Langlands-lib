import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The Harish-Chandra module of a finite-dimensional Hilbert tensor -/

noncomputable section

open Langlands.Archimedean Langlands.FiniteVectors
open scoped BigOperators TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

section KFinite

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "H" => PiLp 2 (fun _ : ι => E)

/-- In the diagonal matrix tensor action, a vector is `K`-finite exactly when
all of its coordinates in the first factor are `K`-finite. -/
theorem mem_kFiniteVectors_matrixTensorAction_iff
    (σ : G →* Matrix ι ι ℂ) (π : G →* (E →L[ℂ] E)) (K : Subgroup G) (x : H) :
    x ∈ kFiniteVectors (linearRepresentation (matrixTensorAction σ π)) K ↔
      ∀ i, x i ∈ kFiniteVectors (linearRepresentation π) K := by
  let τ : Representation ℂ K H := (linearRepresentation (matrixTensorAction σ π)).comp K.subtype
  let ρ : Representation ℂ K E := (linearRepresentation π).comp K.subtype
  let T := orbitSpan τ x
  let p (i : ι) : H →ₗ[ℂ] E := (PiLp.proj 2 (fun _ : ι => E) i).toLinearMap
  constructor
  · intro hx j
    have : FiniteDimensional ℂ T := hx
    let W := ⨆ i, T.map (p i)
    have hW : orbitSpan ρ (x j) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have he : ρ k (x j) = ∑ i, σ (k : G)⁻¹ j i • (τ k x) i := by
        symm
        change (∑ i, σ (k : G)⁻¹ j i • matrixTensorAction σ π (k : G) x i) = π (k : G) (x j)
        calc
          _ = ∑ l, (σ (k : G)⁻¹ * σ (k : G)) j l • π (k : G) (x l) := by
            simp only [matrixTensorAction_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply,
              Finset.sum_smul]
            exact Finset.sum_comm
          _ = π (k : G) (x j) := by
            rw [← map_mul, inv_mul_cancel, map_one]
            simp [Matrix.one_apply]
      change ρ k (x j) ∈ W
      rw [he]
      exact W.sum_mem fun i _ => W.smul_mem _
        (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (action_mem_orbitSpan τ k x)))
    exact Submodule.finiteDimensional_of_le hW
  · intro hx
    let W := ⨆ i : ι, orbitSpan ρ (x i)
    have (i : ι) : FiniteDimensional ℂ (orbitSpan ρ (x i)) := hx i
    have hp (i : ι) : T ≤ W.comap (p i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change matrixTensorAction σ π (k : G) x i ∈ W
      rw [matrixTensorAction_apply]
      exact W.sum_mem fun j _ => W.smul_mem _
        (Submodule.mem_iSup_of_mem j (action_mem_orbitSpan ρ k (x j)))
    let e : T →ₗ[ℂ] (ι → W) := LinearMap.pi fun i =>
      ((p i).comp T.subtype).codRestrict W fun y => hp i y.2
    exact FiniteDimensional.of_injective e fun y z hyz =>
      Subtype.ext (PiLp.ext fun i => congrArg (fun w : ι → W => (w i : E)) hyz)

end KFinite

section Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (F π : HilbertRepresentation.{v, w} G)
  [FiniteDimensional ℂ F.Space]

local notation "V" => harishChandraSpace R π.toFrechet
local notation "W" => harishChandraSpace R F.toFrechet
local notation "T" => F.tensorFiniteDimensional π
local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "b" => stdOrthonormalBasis ℂ F.Space
local notation "Q" => V ⊗[ℂ] W
local notation "HT" => PiLp 2 (fun _ : ι => π.Space)

private def finiteHarishChandraEquiv : W ≃ₗ[ℂ] F.Space :=
  LinearEquiv.ofBijective (W).subtype
    ⟨Subtype.val_injective, fun y => ⟨⟨y, by
      rw [R.harishChandraSpace_eq_top_of_finiteDimensional F]
      exact Submodule.mem_top⟩, rfl⟩⟩

private def algebraicTensorCoordinates : Q ≃ₗ[ℂ] (ι → V) :=
  (TensorProduct.equivFinsuppOfBasisRight ((b).toBasis.map (finiteHarishChandraEquiv R F).symm)).trans
    (Finsupp.linearEquivFunOnFinite ℂ V ι)

private def tensorCoordinates : Q →ₗ[ℂ] HT :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => π.Space)).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.pi fun i => (V).subtype.comp (LinearMap.proj i))).comp
    (algebraicTensorCoordinates R F π).toLinearMap

private theorem tensorCoordinates_apply (t : Q) (i : ι) :
    tensorCoordinates R F π t i = (algebraicTensorCoordinates R F π t i).val := rfl

private theorem tensorCoordinates_tmul_apply (x : V) (y : W) (i : ι) :
    tensorCoordinates R F π (x ⊗ₜ[ℂ] y) i = (b).repr y.val i • x.val := by
  rw [tensorCoordinates_apply]
  change ((TensorProduct.equivFinsuppOfBasisRight
    ((b).toBasis.map (finiteHarishChandraEquiv R F).symm)) (x ⊗ₜ[ℂ] y) i).val = _
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  change (b).toBasis.repr y.val i • x.val = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply]

private theorem tensorCoordinates_injective : Function.Injective (tensorCoordinates R F π) := by
  intro x y he
  apply (algebraicTensorCoordinates R F π).injective
  funext i
  exact Subtype.ext (congrArg (fun t : HT => t i) he)

private theorem tensorCoordinates_action_tmul (g : G) (x : V) (y : W) (i : ι) :
    @WithLp.ofLp 2 (ι → π.Space) ((T).action g (tensorCoordinates R F π (x ⊗ₜ[ℂ] y))) i =
      (b).repr (F.action g y.val) i • π.action g x.val := by
  change matrixTensorAction F.finiteDimensionalMatrix π.action g
    (tensorCoordinates R F π (x ⊗ₜ[ℂ] y)) i = _
  rw [matrixTensorAction_apply]
  simp only [tensorCoordinates_tmul_apply, map_smul, smul_smul, ← Finset.sum_smul]
  congr 1
  have hr := congrArg (fun z => (b).repr (F.action g z) i) ((b).toBasis.sum_repr y.val)
  simpa only [map_sum, map_smul, Finsupp.sum_fintype, zero_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, HilbertRepresentation.finiteDimensionalMatrix_apply, mul_comm] using hr

variable {R F π}
variable
  {ρπ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}
  (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
  (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)

include hπ hF in
private theorem tensorCoordinates_derivative (X : R.lieAlgebra) (t : Q) :
    HasLieDerivativeFrechet R (T).toFrechet X (tensorCoordinates R F π t)
      (tensorCoordinates R F π (tensorLieAction dπ dF ((1 : ℂ) ⊗ₜ[ℝ] X) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      have hDx := RealReductiveGroup.hasLieDerivativeFrechet_dπ hπ X x
      have hDy := RealReductiveGroup.hasLieDerivativeFrechet_dπ hF X y
      let actionCurve (s : ℝ) : HT :=
        (T).action (R.exp (s • X)) (tensorCoordinates R F π (x ⊗ₜ[ℂ] y))
      let dx : V := dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x
      let dy : W := dF ((1 : ℂ) ⊗ₜ[ℝ] X) y
      let ξ : π.Space := x.val
      let dξ : π.Space := dx.val
      have hx : HasDerivAt (fun s : ℝ => π.action (R.exp (s • X)) x.val) dx.val 0 := by
        have h := hasDerivAt_action_exp_smul π hDx 0
        rw [zero_smul, R.exp_zero, map_one] at h
        exact h
      have hy : HasDerivAt (fun s : ℝ => F.action (R.exp (s • X)) y.val) dy.val 0 := by
        have h := hasDerivAt_action_exp_smul F hDy 0
        rw [zero_smul, R.exp_zero, map_one] at h
        exact h
      let d : HT := tensorCoordinates R F π (dx ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] dy)
      have hcoord (i : ι) : HasDerivAt (fun s => actionCurve s i) (d i) 0 := by
        let l : F.Space →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) i ∘L
          (b).repr.toContinuousLinearEquiv.toContinuousLinearMap
        have hl := (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
        have hp := hl.smul hx
        change HasDerivAt (fun s : ℝ =>
          l (F.action (R.exp (s • X)) y.val) • π.action (R.exp (s • X)) x.val)
          (l (F.action (R.exp ((0 : ℝ) • X)) y.val) • dξ +
            l dy.val • π.action (R.exp ((0 : ℝ) • X)) x.val) 0 at hp
        have heval (s : ℝ) : actionCurve s i =
            l (F.action (R.exp (s • X)) y.val) • π.action (R.exp (s • X)) x.val :=
          tensorCoordinates_action_tmul R F π _ x y i
        have hd₀ : d i = l y.val • dξ + l dy.val • ξ := by
          dsimp only [d]
          rw [map_add, PiLp.add_apply, tensorCoordinates_tmul_apply, tensorCoordinates_tmul_apply]
          rfl
        rw [hd₀, show (fun s => actionCurve s i) = _ from funext heval]
        rw [zero_smul, R.exp_zero, F.action.map_one, π.action.map_one] at hp
        exact hp
      let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => π.Space)
      have he : HasDerivAt (fun s => e (actionCurve s)) (e d) 0 := hasDerivAt_pi.mpr hcoord
      have hd : HasDerivAt actionCurve d 0 := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          (e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 he
      have hzero : actionCurve 0 = tensorCoordinates R F π (x ⊗ₜ[ℂ] y) := by
        dsimp only [actionCurve]
        rw [zero_smul, R.exp_zero, map_one]
        rfl
      rw [hasDerivAt_iff_tendsto_slope] at hd
      rw [tensorLieAction_tmul]
      refine hd.congr' (eventually_nhdsWithin_of_forall fun s _ => ?_)
      change slope actionCurve 0 s = s⁻¹ • (actionCurve s - tensorCoordinates R F π (x ⊗ₜ[ℂ] y))
      calc
        _ = (s - 0)⁻¹ • (actionCurve s - actionCurve 0) := slope_def_module _ _ _
        _ = _ := by rw [sub_zero, hzero]
  | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact hx.add hy

include hπ hF in
private theorem tensorCoordinates_mem (t : Q) :
    tensorCoordinates R F π t ∈ harishChandraSpace R (T).toFrechet := by
  apply (mem_harishChandraSpace_iff R (T).toFrechet _).mpr
  constructor
  · apply (mem_kFiniteVectors_matrixTensorAction_iff _ _ R.maximalCompact _).mpr
    intro i
    exact (algebraicTensorCoordinates R F π t i).2.1
  · let P := LinearMap.range (tensorCoordinates R F π)
    have hP (v : HT) (hv : v ∈ P) (X : R.lieAlgebra) :
        ∃ w ∈ P, HasLieDerivativeFrechet R (T).toFrechet X v w := by
      obtain ⟨t', rfl⟩ := hv
      exact ⟨_, ⟨_, rfl⟩, tensorCoordinates_derivative hπ hF X t'⟩
    exact le_smoothVectorsFrechet (R := R) (π := (T).toFrechet) P hP
      (LinearMap.mem_range_self _ t)

/-- The algebraic tensor of the two Harish-Chandra spaces is the Harish-Chandra
space of the Hilbert tensor when the first factor is admissible. -/
def tensorHarishChandraEquiv (hadm : IsAdmissibleLC π.toFrechet.action R.maximalCompact) :
    Q ≃ₗ[ℂ] harishChandraSpace R (T).toFrechet :=
  LinearEquiv.ofBijective
    ((show Q →ₗ[ℂ] (T).toFrechet.Space from tensorCoordinates R F π).codRestrict _
      (tensorCoordinates_mem hπ hF))
    ⟨fun _ _ h => tensorCoordinates_injective R F π (congrArg Subtype.val h), by
      intro z
      have hz := (mem_kFiniteVectors_matrixTensorAction_iff
        F.finiteDimensionalMatrix π.action R.maximalCompact z.val).mp z.2.1
      let coords : HT := z.val
      let y : ι → V := fun i => ⟨coords i, by
        rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
        exact hz i⟩
      refine ⟨(algebraicTensorCoordinates R F π).symm y, Subtype.ext (PiLp.ext fun i => ?_)⟩
      change tensorCoordinates R F π ((algebraicTensorCoordinates R F π).symm y) i = _
      rw [tensorCoordinates_apply, LinearEquiv.apply_symm_apply]⟩

variable (hadm : IsAdmissibleLC π.toFrechet.action R.maximalCompact)

local notation "e" => tensorHarishChandraEquiv hπ hF hadm

/-- The coordinate equivalence intertwines the compact actions. -/
theorem tensorHarishChandraEquiv_compact (k : R.maximalCompact) (t : Q) :
    e (tensorKRepresentation ρπ ρF k t) =
      harishChandraKAction R (T).toFrechet k (e t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      apply Subtype.ext
      apply PiLp.ext
      intro i
      change tensorCoordinates R F π (tensorKRepresentation ρπ ρF k (x ⊗ₜ[ℂ] y)) i =
        @WithLp.ofLp 2 (ι → π.Space) ((T).action (k : G) (tensorCoordinates R F π (x ⊗ₜ[ℂ] y))) i
      rw [tensorKRepresentation_tmul, tensorCoordinates_tmul_apply, tensorCoordinates_action_tmul,
        hπ.1 k x, hF.1 k y]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coordinate equivalence intertwines the sum of the two infinitesimal actions. -/
theorem tensorHarishChandraEquiv_lie (X : R.complexLieAlgebra) (t : Q) :
    e (tensorLieAction dπ dF X t) =
      harishChandraLieAction R (T).toFrechet X (e t) := by
  have hreal (Y : R.lieAlgebra) :
      e (tensorLieAction dπ dF ((1 : ℂ) ⊗ₜ[ℝ] Y) t) =
        harishChandraLieAction R (T).toFrechet ((1 : ℂ) ⊗ₜ[ℝ] Y) (e t) := by
    apply Subtype.ext
    rw [(isHarishChandraModuleOf_harishChandra R (T).toFrechet).2.1 Y]
    exact (tensorCoordinates_derivative hπ hF Y t).lieDerivativeFrechet_eq.symm
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
      have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hc, map_smul, LinearMap.smul_apply, hreal]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Coordinates

end Langlands.RealReductive
