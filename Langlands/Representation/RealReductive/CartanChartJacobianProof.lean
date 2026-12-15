import Langlands.Representation.RealReductive.CartanChartJacobianStatement
import Langlands.Representation.RealReductive.CartanCoordinateJacobianProof
import Langlands.Representation.RealReductive.CartanFlagVelocityProof
import Mathlib.LinearAlgebra.TensorProduct.Basis

open Module Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem transport_columns {L : Type*} [AddCommGroup L] [Module ℂ L]
    {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    (C : Basis I ℂ L) (a : Basis ι ℂ L) (σ : ι ≃ I) (e : L ≃ₗ[ℂ] L)
    (F : L →ₗ[ℂ] I → ℂ) :
    (Matrix.of fun i j => F (e.symm (a j)) (σ i)).det * LinearMap.det e.toLinearMap =
      C.det (a.reindex σ) * (Matrix.of fun i j => F (C j) i).det := by
  let Z := fun j => e.symm ((a.reindex σ) j)
  have hz : C.det (a.reindex σ) = LinearMap.det e.toLinearMap * C.det Z := by
    rw [← C.det_comp]
    congr 1
    funext j
    exact (e.apply_symm_apply _).symm
  let M := Matrix.of fun i j => F (C j) i
  have he : Matrix.reindex σ σ (Matrix.of fun i j => F (e.symm (a j)) (σ i)) =
      M * C.toMatrix Z := by
    ext i j
    change F (e.symm (a (σ.symm j))) (σ (σ.symm i)) = _
    rw [Equiv.apply_symm_apply, Matrix.mul_apply]
    have h := congrArg (fun z => F z i) (C.sum_repr (Z j))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← a.reindex_apply σ j]
    change F (Z j) i = _
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← Matrix.det_reindex_self σ, he, Matrix.det_mul, ← C.det_apply, hz]
  change M.det * C.det Z * _ = _ * M.det
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem cartanChartJacobian
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanChartJacobianStatement R := by
  classical
  intro h hh B f hf W L E Y w P ι τ I κ μ hμ m a
  obtain ⟨C, s, _, _, hdet⟩ := cartanCoordinateJacobian R h hh B f hf W.n W.opposite W.order κ μ hμ
  obtain ⟨b, hb⟩ := (cartanFlagVelocity R h hh B (-f)).2.2
  let a' : Basis (Fin m) ℂ L := a.baseChange ℂ
  let σ := a'.indexEquiv C
  refine ⟨σ, s, b, C.det (a'.reindex σ), (C.isUnit_det _).ne_zero, ?_⟩
  intro φ
  let V := A × E × E × Y
  let u : V →ₗ[ℝ] A := LinearMap.fst _ _ _
  let v : V →ₗ[ℝ] E × E × Y := LinearMap.snd _ _ _
  let n : V →ₗ[ℝ] E := (LinearMap.fst _ _ _).comp v
  let t : V →ₗ[ℝ] E := (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp v)
  let y : V →ₗ[ℝ] Y := (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp v)
  let diag := fun i : ι => (B.b.coord i).comp (LinearMap.applyₗ (R := ℂ) (M₂ := L) (B.b i))
  let tor := Sum.elim (fun i => ((diag i).restrictScalars ℝ).comp t) (fun j => (φ j).comp u)
  let neg := fun i => -((((B.b.coord (W.opposite i).val).comp b).restrictScalars ℝ).comp n)
  let rows : I → V →ₗ[ℝ] ℂ := Sum.elim neg
    (Sum.elim (fun i => (LinearMap.proj i).comp y) (tor ∘ s))
  let Q := LinearMap.pi (rows ∘ σ)
  have hQ (x : A) (N T : E) (y : Y) : Q (x,N,T,y) =
      (Sum.elim (fun i => -B.b.repr (b N) (W.opposite i).val)
        (Sum.elim y (Sum.elim (fun i => B.b.repr (T (B.b i)) i) (fun j => φ j x) ∘ s))) ∘ σ := by
    funext i
    change rows (σ i) _ = Sum.elim _ _ (σ i)
    rcases σ i with i | i | i
    · rfl
    · rfl
    · change tor (s i) _ = Sum.elim _ _ (s i)
      cases s i <;> rfl
  refine ⟨Q, hQ, ?_⟩
  intro x N T K H e J hφ hN hT hK he z D U M δ
  let A₀ : E := b.comp ((LinearMap.mul ℂ E N).comp (LieAlgebra.ad ℂ L).toLinearMap)
  let B₀ : L →ₗ[ℂ] E := (LinearMap.mul ℂ E T).comp
    ((LieAlgebra.ad ℂ L).toLinearMap.comp (1 - P))
  let S := J.comp B₀
  let ψ := fun j => ((φ j).comp ((LinearMap.mulLeft ℝ x).comp
    R.lieAlgebra.toSubmodule.subtype)).liftBaseChange ℂ
  let tor' := Sum.elim (fun i => (diag i).comp B₀) (fun j => (ψ j).comp e.toLinearMap)
  let F : L →ₗ[ℂ] I → ℂ := LinearMap.pi (Sum.elim
    (fun i => (B.b.coord (W.opposite i).val).comp (A₀.comp P))
    (Sum.elim (fun i => (LinearMap.proj i).comp S) (tor' ∘ s)))
  have hp (Z : L) (hZ : Z ∈ LieAlgebra.center ℂ L) : LieAlgebra.ad ℂ L Z = 0 ∧ P Z = 0 := by
    rw [← LieAlgebra.self_module_ker_eq_center, ← LieAlgebra.ad_ker_eq_self_module_ker,
      LieHom.mem_ker] at hZ
    refine ⟨hZ, proj_eq_zero B.b (fun _ hi => not_lt_of_ge hi)
      ((cartanFlagVelocity R h hh B f).1 Z ?_)⟩
    intro Y _
    rw [← LieAlgebra.ad_apply ℂ, hZ, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have hs (Z : L) (hZ : Z ∈ LieAlgebra.center ℂ L) (i : Fin W.n) : S Z i = 0 := by
    change J (T * LieAlgebra.ad ℂ L (Z - P Z)) i = 0
    rw [(hp Z hZ).2, sub_zero, (hp Z hZ).1, mul_zero, map_zero]
    rfl
  have hm (Z : L) (hZ : Z ∈ LieAlgebra.center ℂ L) (j : κ) : ψ j (e Z) = φ j x * μ j Z := by
    change ψ j (e.toLinearMap Z) = _
    rw [he, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, (hp Z hZ).2, map_zero, sub_zero, hK Z hZ]
    exact hφ j Z hZ
  have hmain := hdet A₀ T (fun j => φ j x) S (fun Z j => ψ j (e Z)) hT hs hm
  have hneg : coordinateMinor B.b (fun i => w i < 0) A₀ = 1 := by
    unfold coordinateMinor
    have hpr : P = proj B.b (fun i => 0 < (-f) (B.root i)) :=
      proj_congr B.b fun i => by simp [w]
    change LinearMap.det (1 + (A₀ - 1) * P) = 1
    rw [hpr]
    exact (hb N hN).2
  have hpos : Matrix.of (fun i j => S (B.b (W.order j).val) i) = M := by
    ext i j
    change J (T * LieAlgebra.ad ℂ L (B.b (W.order j).val - P (B.b (W.order j).val))) i = _
    unfold P
    rw [proj_basis, ite_eq_right (show ¬w (W.order j).val < 0 from not_lt_of_ge (W.order j).property.le), sub_zero]
    rfl
  dsimp only at hmain
  rw [hneg, one_mul, hpos] at hmain
  have hF : (Matrix.of fun i j => F (C j) i).det = M.det * ∏ k, δ (s k) := by
    refine Eq.trans ?_ hmain
    congr 1
    ext i j
    rcases i with i | i | i
    · rfl
    · rfl
    · change tor' (s i) _ = Sum.elim _ _ (s i)
      cases s i <;> rfl
  have hout : (Matrix.of fun i j => Q (x * (a j : A), D j, U j, J (U j)) i) =
      Matrix.of (fun i j => F (e.symm (a' j)) (σ i)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hQ, Function.comp_apply]
    rw [show a' j = (1 : ℂ) ⊗ₜ[ℝ] a j from a.baseChange_apply ℂ j]
    rcases σ i with i | i | i
    · change -B.b.repr (b (-(N * LieAlgebra.ad ℂ L (P (z j))))) _ = _
      rw [map_neg, map_neg, Finsupp.neg_apply, neg_neg]
      rfl
    · rfl
    · change Sum.elim _ _ (s i) = tor' (s i) _
      cases s i with
      | inl => rfl
      | inr l =>
        change φ l (x * (a j : A)) = ψ l (e (e.symm ((1 : ℂ) ⊗ₜ[ℝ] a j)))
        rw [e.apply_symm_apply]
        unfold ψ
        rw [LinearMap.liftBaseChange_tmul, one_smul]
        rfl
  rw [hout, transport_columns C a' σ e F, hF, mul_assoc]

end Langlands.RealReductive
