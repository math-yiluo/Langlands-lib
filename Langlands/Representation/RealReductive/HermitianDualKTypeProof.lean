import Langlands.Representation.RealReductive.HermitianDualKTypeStatement
import Langlands.Representation.Archimedean.HermitianExtremalInvariantsProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Proof of the contragredient compact type comparison -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem pairTangent_inv (γ : ℝ → R.maximalCompact) (X : R.complexLieAlgebra)
    (h : R.IsPairTangent γ X) : R.IsPairTangent (fun t => (γ t)⁻¹) (-X) := by
  obtain ⟨hγ, Y, rfl, hY⟩ := h
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let g (t : ℝ) : 𝔸ˣ := R.toUnits (γ t : G)
  change HasDerivAt (fun t => (g t : 𝔸)) (Y : 𝔸) 0 at hY
  have hg : g 0 = 1 := by simp [g, hγ]
  have hInvEq : (fun t => R.dagger (g t : 𝔸)) = fun t => ((g t)⁻¹ : 𝔸ˣ).val := by
    funext t
    have ht := (R.mem_maximalCompact_iff_cartanUnits (γ t)).mp (γ t).2
    simpa only [R.cartanUnits_apply, inv_inv, Langlands.Shimura.AlgebraInvolution.units_val] using
      congrArg (fun w : 𝔸ˣ => (w⁻¹ : 𝔸ˣ).val) ht
  have hInv : HasDerivAt (fun t => ((g t)⁻¹ : 𝔸ˣ).val) (R.dagger (Y : 𝔸)) 0 := by
    rw [← hInvEq]
    exact R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY
  have hprod := hInv.fun_mul hY
  simp only [Units.inv_mul, hg, inv_one, Units.val_one, mul_one, one_mul] at hprod
  have hskew : R.dagger (Y : 𝔸) = -(Y : 𝔸) :=
    eq_neg_of_add_eq_zero_left (hprod.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸)))
  refine ⟨by simp [hγ], -Y, by rw [TensorProduct.tmul_neg], ?_⟩
  change HasDerivAt (fun t => (R.toUnits ((γ t : G)⁻¹) : 𝔸)) (-(Y : 𝔸)) 0
  simpa only [g, map_inv, hskew] using hInv

set_option maxHeartbeats 1000000 in
theorem hermitianDualKType : HermitianDualKTypeStatement.{u,v,w} R := by
  intro H V _ _ _ κ π hκ hirr
  let P := R.harishChandraPair
  let πD := dualLieRepresentation π
  let E := H.minusInvariants πD
  let A := H.plusInvariants π
  have hadInv (k : R.maximalCompact) (Y : R.complexLieAlgebra) : P.ad k (P.ad k⁻¹ Y) = Y := by
    change (P.ad k * P.ad k⁻¹) Y = Y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hplus (k : R.maximalCompact) : A ≤ A.comap (κ k) := by
    intro a ha
    rw [H.mem_plusInvariants_iff] at ha
    apply (H.mem_plusInvariants_iff π).mpr
    intro Y
    have hY : P.ad k⁻¹ Y ∈ H.plus := by
      rw [H.mem_plus_iff, ← H.ad_element k⁻¹, ← P.ad_lie, H.mem_plus_iff.mp Y.property]
    have h := hκ.2.2.2 k (P.ad k⁻¹ Y) a
    rwa [hadInv, ha ⟨_, hY⟩, map_zero, eq_comm] at h
  have hminus (k : R.maximalCompact) : E ≤ E.comap (κ.dual k) := by
    intro f hf
    rw [H.mem_minusInvariants_iff] at hf
    apply (H.mem_minusInvariants_iff πD).mpr
    intro Y
    apply LinearMap.ext
    intro a
    change -f (κ k⁻¹ (π Y a)) = 0
    rw [hκ.2.2.2 k⁻¹ Y a]
    exact LinearMap.congr_fun (hf ⟨_, H.ad_mem_minus k⁻¹ Y.property⟩) (κ k⁻¹ a)
  have hlie (X : P.kAlgebra) (f : Module.Dual ℂ V) (hf : f ∈ E) : πD X f ∈ E := by
    rw [H.mem_minusInvariants_iff] at hf ⊢
    intro Y
    have h := DFunLike.congr_fun (πD.map_lie (X : R.complexLieAlgebra) (Y : R.complexLieAlgebra)) f
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      hf Y, map_zero, zero_sub, hf ⟨_, H.lie_mem_minus X.property Y.property⟩] at h
    exact neg_eq_zero.mp h.symm
  let σK := κ.dual.subrepresentation E hminus
  let σ := HarishChandraPair.restrictLieAction (πD.comp P.kAlgebra.incl) E hlie
  let ηK := κ.subrepresentation A hplus
  refine ⟨σK, σ, ηK, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · have heval (ℓ : E →ₗ[ℂ] ℂ) : ∃ a : V, ∀ f : E, ℓ f = f.val a := by
      obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
      refine ⟨(Module.evalEquiv ℂ V).symm ℓ', fun f => ?_⟩
      exact (LinearMap.congr_fun hℓ' f).symm.trans
        (Module.apply_evalEquiv_symm_apply ℂ V f.val ℓ').symm
    constructor
    · intro f ℓ
      obtain ⟨a, ha⟩ := heval ℓ
      simp only [ha]
      exact (hκ.2.1 a f.val).comp continuous_inv
    · intro γ X hγ f ℓ
      obtain ⟨a, ha⟩ := heval ℓ
      simp only [ha]
      change HasDerivAt (fun t => f.val (κ (γ t)⁻¹ a)) (-f.val (π X a)) 0
      simpa only [map_neg, LinearMap.neg_apply] using
        hκ.2.2.1 (fun t => (γ t)⁻¹) (-(X : R.complexLieAlgebra)) (pairTangent_inv R γ X hγ) a f.val
  · intro k X f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change -f.val (π X (κ k⁻¹ a)) = -f.val (κ k⁻¹ (π (P.ad k X) a))
    rw [hκ.2.2.2 k⁻¹ (P.ad k X) a]
    have hX := hadInv k⁻¹ (X : R.complexLieAlgebra)
    rw [inv_inv] at hX
    change -f.val (π X (κ k⁻¹ a)) = -f.val (π (P.ad k⁻¹ (P.ad k X)) (κ k⁻¹ a))
    rw [hX]
  · intro k
    obtain ⟨_, _, e, he⟩ := hermitianExtremalInvariantsStatement R.maximalCompact
      R.complexLieAlgebra P H V π hirr
    have htrace : e.conj (σK k⁻¹) = (ηK k).dualMap := by
      ext f a
      change e (σK k⁻¹ (e.symm f)) a = f (ηK k a)
      calc
        _ = (e.symm f).val (ηK k a).val := by
          rw [he]
          change (e.symm f).val (κ k⁻¹⁻¹ a.val) = (e.symm f).val (κ k a.val)
          rw [inv_inv]
        _ = e (e.symm f) (ηK k a) := (he _ _).symm
        _ = _ := by rw [LinearEquiv.apply_symm_apply]
    rw [← LinearMap.trace_conj' (σK k⁻¹) e, htrace]
    exact LinearMap.trace_transpose' (ηK k)

end Langlands.RealReductive
