import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Algebra.FiniteDimensionalLieQuotient
import Langlands.LinearAlgebra.LocallyFiniteHermitian
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight
import Langlands.Representation.RealReductive.CompactKHighestWeight
import Mathlib.LinearAlgebra.Contraction

/-! # Occurrence of the bottom compact highest weight in a tensor -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Algebra (dualLieRepresentation dualLieRepresentation_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation identifies a tensor with a finite-dimensional right factor with
linear maps from the dual of that factor. -/
def tensorDualEvaluationEquiv (V F : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] :
    V ⊗[ℂ] F ≃ₗ[ℂ] (Module.Dual ℂ F →ₗ[ℂ] V) :=
  (TensorProduct.comm ℂ V F).trans
    ((TensorProduct.congr (Module.evalEquiv ℂ F) (LinearEquiv.refl ℂ V)).trans
      (dualTensorHomEquiv ℂ (Module.Dual ℂ F) V))

@[simp] theorem tensorDualEvaluationEquiv_tmul {V F : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (v : V) (f : F) (ℓ : Module.Dual ℂ F) :
    tensorDualEvaluationEquiv V F (v ⊗ₜ[ℂ] f) ℓ = ℓ f • v := by
  simp [tensorDualEvaluationEquiv]

private theorem exists_tensorIntertwiner_of_dualTensorIntertwiner
    {L V W F : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dW : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (p : W ⊗[ℂ] Module.Dual ℂ F →ₗ[ℂ] V)
    (hp : ∀ Y z, p (tensorLieAction dW (dualLieRepresentation dF) Y z) = dV Y (p z)) :
    ∃ j : W →ₗ[ℂ] V ⊗[ℂ] F,
      (∀ w ℓ, tensorDualEvaluationEquiv V F (j w) ℓ = p (w ⊗ₜ[ℂ] ℓ)) ∧
      ∀ Y w, j (dW Y w) = tensorLieAction dV dF Y (j w) := by
  let E := tensorDualEvaluationEquiv V F
  let j := E.symm.toLinearMap.comp (TensorProduct.curry p)
  have heval (w : W) (ℓ : Module.Dual ℂ F) : E (j w) ℓ = p (w ⊗ₜ[ℂ] ℓ) := by
    change E (E.symm (TensorProduct.curry p w)) ℓ = _
    rw [E.apply_symm_apply, TensorProduct.curry_apply]
  have hlie (Y : L) (z : V ⊗[ℂ] F) (ℓ : Module.Dual ℂ F) :
      E (tensorLieAction dV dF Y z) ℓ = dV Y (E z ℓ) - E z (dualLieRepresentation dF Y ℓ) := by
    induction z using TensorProduct.inductionOn with
    | tmul v f =>
      simp [E, sub_eq_add_neg]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
      abel
  refine ⟨j, heval, fun Y w => E.injective (LinearMap.ext fun ℓ => ?_)⟩
  rw [hlie, heval, heval, heval, eq_sub_iff_add_eq]
  simpa only [tensorLieAction_tmul, map_add] using hp Y (w ⊗ₜ[ℂ] ℓ)

namespace RealReductiveGroup

open Langlands.Archimedean
open Langlands.Algebra (exists_irreducibleLieQuotient)
open Langlands.Algebra.UniversalEnveloping (quotientLieAction_lift_apply)
open Langlands.LinearAlgebra (projection_commute_of_invariant)

open private exists_weightBasis_containing eq_or_im_lt_of_eq_add_rootSum from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight
open private weightCoord_cartan from
  Langlands.Representation.RealReductive.CompactCartanTensorWeights

universe u v w s t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
  {W : Type t} [AddCommGroup W] [Module ℂ W]

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra

/-- The coefficient of a bottom weight vector in a Cartan weight basis is a
highest weight vector of the contragredient representation. -/
theorem exists_dualHighestWeight_of_bottom (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) {η₀ : 𝔱 →ₗ[ℝ] ℂ}
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF)
    {f : F} (hf : f ≠ 0) (hfw : f ∈ R.compactCartanWeightSpace dF η₀) :
    ∃ ℓ : Module.Dual ℂ F, ℓ f = 1 ∧
      ℓ ∈ R.compactCartanHighestWeightSpace Δ (dualLieRepresentation dF) (-η₀) := by
  classical
  obtain ⟨ι, b, wt, i₀, hi₀, hb⟩ := exists_weightBasis_containing R hf hfw hF.1
  have hw₀ : wt i₀ = η₀ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i₀) := hi₀ ▸ hb i₀
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  let ℓ := b.coord i₀
  refine ⟨ℓ, by simp [ℓ, ← hi₀], R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩⟩
  · intro X
    apply LinearMap.ext
    intro y
    have hy := weightCoord_cartan R b wt dF hb X i₀ y
    change ℓ (dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) y) = wt i₀ X * ℓ y at hy
    rw [dualLieRepresentation_apply, LinearMap.smul_apply, LinearMap.neg_apply, hy, hw₀,
      smul_eq_mul, neg_mul]
  · intro α hα Y hY
    apply b.ext
    intro i
    rw [dualLieRepresentation_apply, LinearMap.zero_apply, neg_eq_zero]
    have hwi : (η₀ X₀).im ≤ (wt i X₀).im :=
      (eq_or_im_lt_of_eq_add_rootSum R X₀ hpos (hF.2 _ (fun h =>
        b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hb i))))).elim
        (fun h => by rw [h]) le_of_lt
    have hw := R.mem_compactCartanWeightSpace.mp
      (mem_compactCartanWeightSpace_root_apply R (hb i) hY) X₀
    have hy := weightCoord_cartan R b wt dF hb X₀ i₀ (dF Y (b i))
    rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul, hw₀] at hy
    change b.repr (dF Y (b i)) i₀ = 0
    by_contra hn
    have h := congrArg Complex.im (mul_right_cancel₀ hn hy)
    rw [LinearMap.add_apply, Complex.add_im] at h
    linarith [hpos α hα]

private theorem mem_compactCartanKHighestWeightSpace_tensor (h𝔱 : R.IsCompactCartan 𝔱)
    {dV : K →ₗ⁅ℂ⁆ Module.End ℂ V} {dF : K →ₗ⁅ℂ⁆ Module.End ℂ F}
    {ν η : 𝔱 →ₗ[ℝ] ℂ} {v : V} {f : F}
    (hv : v ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dV ν)
    (hf : f ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dF η) :
    v ⊗ₜ[ℂ] f ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ (tensorLieAction dV dF) (ν + η) := by
  obtain ⟨hv₁, hv₂⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hv
  obtain ⟨hf₁, hf₂⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hf
  apply (R.mem_compactCartanKHighestWeightSpace h𝔱).mpr
  refine ⟨fun Y => ?_, fun α hα Y hY => ?_⟩
  · have hadd : R.complexCartanForm (ν + η) = R.complexCartanForm ν + R.complexCartanForm η := by
      apply R.complexCartan_ext
      intro X
      simp only [LinearMap.add_apply, R.complexCartanForm_one]
    simp only [tensorLieAction_tmul, hv₁, hf₁, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, hadd, LinearMap.add_apply, add_smul]
  · simp [hv₂ α hα Y hY, hf₂ α hα Y hY]

/-- The bottom weight occurs if a finite compact representation with the
required highest weight exists and the dual tensor has invariant complements. -/
theorem compactCartanKHighestWeightSpace_tensor_ne_bot [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ W] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (dV : K →ₗ⁅ℂ⁆ Module.End ℂ V) (hV : IsIrreducibleLieRepresentation dV)
    (dW : K →ₗ⁅ℂ⁆ Module.End ℂ W) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {ν η₀ : 𝔱 →ₗ[ℝ] ℂ} {v : V} {w : W} {f : F}
    (hv₀ : v ≠ 0) (hw₀ : w ≠ 0) (hf₀ : f ≠ 0)
    (hv : v ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dV (ν - η₀))
    (hw : w ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dW ν)
    (hf : f ∈ R.compactCartanWeightSpace dF η₀) (hF : R.HasPositiveRootShiftWeights Δ η₀ dF)
    (hcompl : let d := tensorLieAction dW (dualLieRepresentation (dF.comp R.kAlgebra.incl))
      ∀ S : Submodule ℂ (W ⊗[ℂ] Module.Dual ℂ F), (∀ Y x, x ∈ S → d Y x ∈ S) →
        ∃ T : Submodule ℂ (W ⊗[ℂ] Module.Dual ℂ F), IsCompl S T ∧ ∀ Y x, x ∈ T → d Y x ∈ T) :
    R.compactCartanKHighestWeightSpace h𝔱 Δ (tensorLieAction dV (dF.comp R.kAlgebra.incl)) ν ≠ ⊥ := by
  have hsystem := hΔ
  obtain ⟨X₀, _, hsys⟩ := hsystem
  let dFK := dF.comp R.kAlgebra.incl
  let d := tensorLieAction dW (dualLieRepresentation dFK)
  obtain ⟨ℓ, hℓf, hℓ⟩ := R.exists_dualHighestWeight_of_bottom X₀
    (fun α hα => (show α ∈ R.positiveRootsOf 𝔱 X₀ from hsys ▸ hα).2) dF hF hf₀ hf
  have hℓK : ℓ ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ (dualLieRepresentation dFK) (-η₀) := by
    change ℓ ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ
      ((dualLieRepresentation dF).comp R.kAlgebra.incl) (-η₀)
    rw [R.compactCartanKHighestWeightSpace_restrict h𝔱]
    obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hℓ
    exact R.mem_compactCartanHighestWeightSpace.mpr ⟨hw, fun α hα => hk α hα.1⟩
  let z := w ⊗ₜ[ℂ] ℓ
  have hz₀ : z ≠ 0 := by
    intro hz
    have he := congrArg (fun x => tensorDualEvaluationEquiv W (Module.Dual ℂ F) x
      (Module.Dual.eval ℂ F f)) hz
    exact hw₀ (by simpa [z, hℓf] using he)
  have hz : z ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ d (ν - η₀) := by
    rw [sub_eq_add_neg]
    exact R.mem_compactCartanKHighestWeightSpace_tensor h𝔱 hw hℓK
  let C := cyclicLieSubmodule d z
  have hc : ∀ Y x, x ∈ C → d Y x ∈ C := fun Y _ => cyclicLieSubmodule_stable d z Y
  let zC : C := ⟨z, mem_cyclicLieSubmodule d z⟩
  have hzC : zC ≠ 0 := fun h => hz₀ (congrArg Subtype.val h)
  let : Nontrivial C := nontrivial_of_ne zC 0 hzC
  let dC := HarishChandraPair.restrictLieAction d C hc
  obtain ⟨P, hP, hQ⟩ := exists_irreducibleLieQuotient dC
  let dQ := Langlands.Algebra.UniversalEnveloping.quotientLieAction dC P hP
  have hq₀ : P.mkQ zC ≠ 0 := by
    intro hzq
    have hzero (y : C) : P.mkQ y = 0 := by
      obtain ⟨a, ha⟩ := y.property
      have hy : UniversalEnvelopingAlgebra.lift ℂ dC a zC = y := by
        apply Subtype.ext
        exact (lift_apply_map_of_intertwines dC d C.subtype (fun _ _ => rfl) a zC).trans ha
      rw [← hy, ← quotientLieAction_lift_apply dC P hP, hzq, map_zero]
    let := hQ.1
    obtain ⟨y, hy⟩ := exists_ne (0 : C ⧸ P)
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    exact hy (hzero x)
  obtain ⟨T, hCT, ht⟩ := hcompl C hc
  let q := P.mkQ.comp (C.projectionOnto T hCT)
  have hq (Y : K) (x : W ⊗[ℂ] Module.Dual ℂ F) : q (d Y x) = dQ Y (q x) := by
    have hp : C.projectionOnto T hCT (d Y x) = dC Y (C.projectionOnto T hCT x) := by
      apply Subtype.ext
      exact projection_commute_of_invariant hCT (d Y) (hc Y) (ht Y) x
    change P.mkQ (C.projectionOnto T hCT (d Y x)) = P.mkQ (dC Y (C.projectionOnto T hCT x))
    rw [hp]
  have hqz : q z = P.mkQ zC := by
    exact congrArg P.mkQ (C.projectionOnto_apply_left hCT zC)
  obtain ⟨hz₁, hz₂⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hz
  have hqhw : q z ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dQ (ν - η₀) := by
    apply (R.mem_compactCartanKHighestWeightSpace h𝔱).mpr
    exact ⟨fun Y => by rw [← hq, hz₁, map_smul], fun α hα Y hY => by rw [← hq, hz₂ α hα Y hY, map_zero]⟩
  obtain ⟨e, hez, he⟩ := R.exists_equiv_of_matching_compactCartanKHighestWeight h𝔱 hΔ
    dQ dV hQ hV (fun h => hq₀ (hqz ▸ h)) hv₀ hqhw hv
  let p := e.toLinearMap.comp q
  have hp (Y : K) (x : W ⊗[ℂ] Module.Dual ℂ F) : p (d Y x) = dV Y (p x) := by
    change e (q (d Y x)) = dV Y (e (q x))
    rw [hq, he]
  obtain ⟨j, hjeval, hj⟩ := exists_tensorIntertwiner_of_dualTensorIntertwiner dV dW dFK p hp
  have hjw₀ : j w ≠ 0 := by
    intro hzero
    have h := hjeval w ℓ
    change _ = e (q z) at h
    rw [hzero, map_zero, LinearMap.zero_apply, hez] at h
    exact hv₀ h.symm
  obtain ⟨hw₁, hw₂⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hw
  have hmem : j w ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ (tensorLieAction dV dFK) ν := by
    apply (R.mem_compactCartanKHighestWeightSpace h𝔱).mpr
    exact ⟨fun Y => by rw [← hj, hw₁, map_smul], fun α hα Y hY => by rw [← hj, hw₂ α hα Y hY, map_zero]⟩
  exact fun h => hjw₀ ((Submodule.mem_bot ℂ).mp (h ▸ hmem))

end RealReductiveGroup
end Langlands.RealReductive
