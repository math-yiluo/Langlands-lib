import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Analysis.FiniteSpanBilinear
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Finite-dimensional relative cohomology for admissible representations -/

noncomputable section

open scoped TensorProduct BigOperators
open Langlands.Analysis.FiniteSpanIntegral

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section FiniteSource

variable {K U W : Type*} [Group K] [TopologicalSpace K]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (α : Representation ℂ K U) (τ : Representation ℂ K W)

/-- The exterior power of a representation. -/
private def exteriorAction (q : ℕ) : Representation ℂ K (⋀[ℂ]^q U) where
  toFun k := exteriorPower.map q (α k)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' k k' := by rw [map_mul]; exact exteriorPower.map_comp (α k') (α k)

private theorem continuous_exteriorAction_coefficients
    (hα : ∀ (x : U) (l : Module.Dual ℂ U), Continuous fun k => l (α k x))
    (q : ℕ) (x : ⋀[ℂ]^q U) (l : Module.Dual ℂ (⋀[ℂ]^q U)) :
    Continuous fun k => l (exteriorAction α q k x) := by
  classical
  have hx : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q (M := U))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    let b := Module.finBasis ℂ U
    let f : MultilinearMap ℂ (fun _ : Fin q => U) ℂ :=
      (l.compAlternatingMap (exteriorPower.ιMulti ℂ q)).toMultilinearMap
    have hexp (k : K) :
        l (exteriorAction α q k (exteriorPower.ιMulti ℂ q m)) =
          ∑ j : Fin q → Fin (Module.finrank ℂ U),
            (∏ i, b.coord (j i) (α k (m i))) * f (fun i => b (j i)) := by
      change l (exteriorPower.map q (α k) (exteriorPower.ιMulti ℂ q m)) = _
      rw [exteriorPower.map_apply_ιMulti]
      change f (fun i => α k (m i)) = _
      calc
        _ = f (fun i => ∑ j, b.coord j (α k (m i)) • b j) := by
          congr 1
          funext i
          exact (b.sum_repr (α k (m i))).symm
        _ = _ := by
          rw [f.map_sum]
          simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
    simp_rw [hexp]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_finsetProd _ fun i _ => hα (m i) (b.coord (j i))).mul continuous_const
  | zero =>
    simpa only [map_zero] using (continuous_const : Continuous fun _ : K => (0 : ℂ))
  | add y z _ _ hy hz =>
    simp only [map_add]
    exact continuous_add.comp (hy.prodMk hz)
  | smul a y _ hy =>
    simp only [map_smul, smul_eq_mul]
    exact hy.const_mul a

private theorem continuous_dual_coefficients [IsTopologicalGroup K]
    (hτ : ∀ (x : W) (l : Module.Dual ℂ W), Continuous fun k => l (τ k x))
    (x : Module.Dual ℂ W) (l : Module.Dual ℂ (Module.Dual ℂ W)) :
    Continuous fun k => l (τ.dual k x) := by
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℂ W).surjective l
  change Continuous fun k : K => x (τ k⁻¹ w)
  exact (hτ w x).comp continuous_inv

private theorem continuous_tprod_coefficients
    (hα : ∀ (x : U) (l : Module.Dual ℂ U), Continuous fun k => l (α k x))
    (hτ : ∀ (x : W) (l : Module.Dual ℂ W), Continuous fun k => l (τ k x))
    (x : U ⊗[ℂ] W) (l : Module.Dual ℂ (U ⊗[ℂ] W)) :
    Continuous fun k => l ((α.tprod τ) k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u w =>
    have hu : HasFiniteContinuousSpan (fun k => α k u) :=
      ⟨Module.Finite.iff_fg.mp inferInstance, hα u⟩
    have hw : HasFiniteContinuousSpan (fun k => τ k w) :=
      ⟨Module.Finite.iff_fg.mp inferInstance, hτ w⟩
    change Continuous fun k => l (TensorProduct.mk ℂ U W (α k u) (τ k w))
    exact (hu.bilinear hw (TensorProduct.mk ℂ U W)).2 l
  | add x y hx hy =>
    simp only [map_add]
    exact continuous_add.comp (hx.prodMk hy)

end FiniteSource

variable {K L V W : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (τ : Representation ℂ K W)

/-- The space of equivariant alternating cochains with tensor coefficients is
finite-dimensional by admissibility of the first factor. -/
theorem finiteDimensional_equivariantTensorCochains
    (hρ : IsAdmissibleGKModule ρ)
    (had : ∀ (x : L) (l : Module.Dual ℂ L), Continuous fun k => l (P.ad k x))
    (hτ : ∀ (x : W) (l : Module.Dual ℂ W), Continuous fun k => l (τ k x))
    (q : ℕ) : FiniteDimensional ℂ (P.equivariantCochains (ρ.tprod τ) q) := by
  let X := ⋀[ℂ]^q L
  let α := exteriorAction P.ad q
  let η := α.tprod τ.dual
  let H : V ⊗[ℂ] W ≃ₗ[ℂ] (Module.Dual ℂ W →ₗ[ℂ] V) :=
    TensorProduct.comm ℂ V W ≪≫ₗ
      TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V) ≪≫ₗ
      dualTensorHomEquiv ℂ (Module.Dual ℂ W) V
  have H_tmul (v : V) (w : W) (l : Module.Dual ℂ W) : H (v ⊗ₜ[ℂ] w) l = l w • v := by
    simp [H]
  have H_action (k : K) (z : V ⊗[ℂ] W) (l : Module.Dual ℂ W) :
      H ((ρ.tprod τ) k z) (τ.dual k l) = ρ k (H z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have hinv : τ k⁻¹ (τ k w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, H_tmul, map_smul,
        Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, hinv]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  let exteriorLinear : (L [⋀^Fin q]→ₗ[ℂ] (V ⊗[ℂ] W)) ≃ₗ[ℂ] (X →ₗ[ℂ] (V ⊗[ℂ] W)) :=
    exteriorPower.alternatingMapLinearEquiv
  let toTensor : (L [⋀^Fin q]→ₗ[ℂ] (V ⊗[ℂ] W)) ≃ₗ[ℂ] (X ⊗[ℂ] Module.Dual ℂ W →ₗ[ℂ] V) :=
    exteriorLinear ≪≫ₗ LinearEquiv.congrRight H ≪≫ₗ
      TensorProduct.lift.equiv (RingHom.id ℂ) X (Module.Dual ℂ W) V
  let Z := P.equivariantCochains (ρ.tprod τ) q
  have intertwines (c : Z) (k : K) :
      (toTensor c.val).comp (η k) = (ρ k).comp (toTensor c.val) := by
    have hc : c.val ∈ P.equivariantCochains (ρ.tprod τ) q := c.property
    have hlin : (exteriorLinear c.val).comp (α k) =
        ((ρ.tprod τ) k).comp (exteriorLinear c.val) := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro m
      change exteriorPower.alternatingMapLinearEquiv c.val
          (exteriorPower.map q (P.ad k) (exteriorPower.ιMulti ℂ q m)) =
        (ρ.tprod τ) k (exteriorPower.alternatingMapLinearEquiv c.val (exteriorPower.ιMulti ℂ q m))
      rw [exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact hc k m
    apply TensorProduct.ext'
    intro x l
    change H (exteriorLinear c.val (α k x)) (τ.dual k l) = ρ k (H (exteriorLinear c.val x) l)
    have hlinx := LinearMap.congr_fun hlin x
    simp only [LinearMap.comp_apply] at hlinx
    rw [hlinx, H_action]
  let J : Z →ₗ[ℂ] (η.IntertwiningMap ρ) :=
    { toFun := fun c => ⟨toTensor c.val, intertwines c⟩
      map_add' := fun c c' => Representation.IntertwiningMap.ext (map_add toTensor c.val c'.val)
      map_smul' := fun a c => Representation.IntertwiningMap.ext (map_smul toTensor a c.val) }
  have hη : ∀ (x : X ⊗[ℂ] Module.Dual ℂ W) (l : Module.Dual ℂ (X ⊗[ℂ] Module.Dual ℂ W)),
      Continuous fun k => l (η k x) :=
    continuous_tprod_coefficients α τ.dual (continuous_exteriorAction_coefficients P.ad had q)
      (continuous_dual_coefficients τ hτ)
  let : FiniteDimensional ℂ (X ⊗[ℂ] Module.Dual ℂ W) := inferInstance
  let : FiniteDimensional ℂ (η.IntertwiningMap ρ) :=
    finiteDimensional_intertwiningMap_of_isAdmissible (U := X ⊗[ℂ] Module.Dual ℂ W) η ρ hη hρ
  have hJ : Function.Injective J := fun c c' h =>
    Subtype.ext (toTensor.injective (congrArg Representation.IntertwiningMap.toLinearMap h))
  exact Module.Finite.of_injective J hJ

/-- The tensor relative cohomology with a finite-dimensional coefficient is finite
when the first action is admissible and the finite-dimensional source actions
have continuous scalar coefficients. -/
theorem finiteDimensional_tensorCohomology
    (hρ : IsAdmissibleGKModule ρ)
    (had : ∀ (x : L) (l : Module.Dual ℂ L), Continuous fun k => l (P.ad k x))
    (hτ : ∀ (x : W) (l : Module.Dual ℂ W), Continuous fun k => l (τ k x))
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : ℕ) :
    FiniteDimensional ℂ (P.tensorCohomology ρ π τ ξ q) := by
  let : FiniteDimensional ℂ (P.equivariantCochains (ρ.tprod τ) q) :=
    P.finiteDimensional_equivariantTensorCochains ρ τ hρ had hτ q
  let : FiniteDimensional ℂ (P.cocycles (ρ.tprod τ) (lieTensorRepresentation π ξ) q) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_right)
  unfold HarishChandraPair.tensorCohomology HarishChandraPair.cohomology
  infer_instance

end Langlands.Archimedean.HarishChandraPair
