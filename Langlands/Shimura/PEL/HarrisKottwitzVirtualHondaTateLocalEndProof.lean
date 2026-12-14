import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLocalEnd
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateProjectiveProof
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Splitting the coefficient algebra over a local factor -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

private def extendTwice (M B W C : Type) [Field M] [CommRing B] [Field W] [Ring C]
    [Algebra M C] [Algebra M B] [Algebra B W] [Algebra M W] [IsScalarTower M B W] :
    W ⊗[M] C ≃ₐ[W] W ⊗[B] (B ⊗[M] C) :=
  AlgEquiv.ofLinearEquiv
    (AlgebraTensorModule.cancelBaseChange M B W W C).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (by intros; simp))

private theorem scalarSurj (M L C : Type) [Field M] [Algebra ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C] :
    let B := L ⊗[ℚ] M
    letI : Algebra M B := Algebra.TensorProduct.rightAlgebra
    ∃ q : L ⊗[ℚ] C →ₗ[ℚ] B ⊗[M] C, Function.Surjective q ∧
      ∀ a c, q (a ⊗ₜ[ℚ] c) = (a ⊗ₜ[ℚ] (1 : M)) ⊗ₜ[M] c := by
  intro B
  let : Algebra M B := Algebra.TensorProduct.rightAlgebra
  let j : L →ₗ[ℚ] B := TensorProduct.mk ℚ L M |>.flip (1 : M)
  let q := TensorProduct.lift <| (TensorProduct.mk M B C).restrictScalars₁₂ ℚ ℚ |>.comp j
  refine ⟨q, ?_, fun _ _ => rfl⟩
  intro z
  change z ∈ Set.range q
  rw [← LinearMap.coe_range]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul b c =>
    induction b using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy
    | tmul l m =>
      refine ⟨l ⊗ₜ[ℚ] (m • c), ?_⟩
      change (l ⊗ₜ[ℚ] (1 : M)) ⊗ₜ[M] (m • c) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      simp [Algebra.TensorProduct.right_algebraMap_apply]

set_option maxHeartbeats 800000 in
private theorem extendCentralAction {M L C V : Type} [Field M] [Algebra ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C]
    [AddCommGroup V] [Module L V]
    (F : L ⊗[ℚ] C →ₐ[L] Module.End L V) (inj : Function.Injective F) :
    let B := L ⊗[ℚ] M
    letI : Algebra M B := Algebra.TensorProduct.rightAlgebra
    ∃ _ : Module B V, IsScalarTower L B V ∧
      (∀ (a : L) (m : M) (x : V), (a ⊗ₜ[ℚ] m) • x = F (a ⊗ₜ[ℚ] algebraMap M C m) x) ∧
      ∃ G : B ⊗[M] C →ₐ[B] Module.End B V, Function.Injective G ∧
        (Function.Surjective G ↔
          ∀ T, (∀ a : M, Commute (F (1 ⊗ₜ[ℚ] algebraMap M C a)) T) → T ∈ F.range) := by
  let B := L ⊗[ℚ] M
  let : Algebra M B := Algebra.TensorProduct.rightAlgebra
  let j : B →ₐ[L] L ⊗[ℚ] C := Algebra.TensorProduct.map (AlgHom.id L L)
    (IsScalarTower.toAlgHom ℚ M C)
  have jmul (a : L) (m : M) : j (a ⊗ₜ[ℚ] m) = a ⊗ₜ[ℚ] algebraMap M C m := rfl
  let σ := F.comp j
  let : Module B V := Module.compHom V σ.toRingHom
  have act (b : B) (v : V) : b • v = F (j b) v := rfl
  have tower : IsScalarTower L B V := by
    constructor
    intro a b v
    rw [act, map_smul, map_smul, LinearMap.smul_apply, act]
  let u (c : C) : Module.End B V :=
    { toFun := F (1 ⊗ₜ[ℚ] c)
      map_add' := map_add _
      map_smul' := by
        intro b v
        rw [RingHom.id_apply, act, act]
        suffices F (1 ⊗ₜ[ℚ] c) * F (j b) = F (j b) * F (1 ⊗ₜ[ℚ] c) from
          LinearMap.congr_fun this v
        rw [← map_mul, ← map_mul]
        apply congrArg F
        induction b using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
        | tmul a m => simp [jmul, Algebra.commutes m c] }
  let : Algebra M (Module.End B V) := Algebra.restrictScalars M B _
  have : IsScalarTower M B (Module.End B V) := IsScalarTower.restrictScalars M B _
  let g : C →ₐ[M] Module.End B V :=
    { toFun := u
      map_zero' := by ext v; simp [u]
      map_one' := by ext v; simp [u, ← Algebra.TensorProduct.one_def]
      map_add' := by intros; ext v; simp [u, TensorProduct.tmul_add]
      map_mul' := by
        intro x y
        have eq : (1 : L) ⊗ₜ[ℚ] (x * y) = (1 ⊗ₜ[ℚ] x) * (1 ⊗ₜ[ℚ] y) := by simp
        ext v
        change F (1 ⊗ₜ[ℚ] (x * y)) v = F (1 ⊗ₜ[ℚ] x) (F (1 ⊗ₜ[ℚ] y) v)
        rw [eq, map_mul, Module.End.mul_apply]
      commutes' := by
        intro m
        ext v
        change F (1 ⊗ₜ[ℚ] algebraMap M C m) v = F (j (1 ⊗ₜ[ℚ] m)) v
        rfl }
  let G := AlgHom.liftEquiv M B C (Module.End B V) g
  obtain ⟨q, hq, eq⟩ := scalarSurj M L C
  have compat (z : L ⊗[ℚ] C) (v : V) : G (q z) v = F z v := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul a c =>
      rw [eq]
      change F (j (a ⊗ₜ[ℚ] 1)) (F (1 ⊗ₜ[ℚ] c) v) = _
      rw [← Module.End.mul_apply, ← map_mul]
      simp [jmul]
  refine ⟨inferInstance, tower, fun _ _ _ => rfl, G, ?_, ?_⟩
  · intro x y e
    obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    apply congrArg q
    apply inj
    ext v
    rw [← compat, ← compat, e]
  · constructor
    · intro surj T hT
      let S : Module.End B V :=
        { toFun := T
          map_add' := map_add T
          map_smul' := by
            intro b x
            rw [RingHom.id_apply, act, act]
            induction b using TensorProduct.inductionOn with
            | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
            | tmul a m =>
              rw [jmul, show a ⊗ₜ[ℚ] algebraMap M C m = a • ((1 : L) ⊗ₜ[ℚ] algebraMap M C m) by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
                LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
              exact congrArg (a • ·) (LinearMap.congr_fun (hT m).symm x) }
      obtain ⟨y, hy⟩ := surj S
      obtain ⟨z, rfl⟩ := hq y
      refine ⟨z, ?_⟩
      change F z = T
      ext x
      rw [← compat, hy]
      rfl
    · intro full T
      obtain ⟨z, hz⟩ := full (T.restrictScalars L) (by
        intro m
        apply LinearMap.ext
        intro v
        have t := (T.map_smul ((1 : L) ⊗ₜ[ℚ] m) v).symm
        rw [act, act] at t
        exact t)
      refine ⟨q z, ?_⟩
      ext v
      rw [compat]
      exact LinearMap.congr_fun hz v
set_option maxHeartbeats 800000 in
theorem virtualLocalEnd {M L C V : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (F : L ⊗[ℚ] C →ₐ[L] Module.End L V) (W : Type) [Field W] [Algebra M W] [Algebra L W] :
    VirtualLocalEndStatement (M := M) F W := by
  intro inj full
  let B := L ⊗[ℚ] M
  let : Algebra M B := Algebra.TensorProduct.rightAlgebra
  obtain ⟨modV, tower, _, G, hinj, hsurj⟩ := extendCentralAction (M := M) F inj
  have bi : Function.Bijective G := ⟨hinj, hsurj.mpr full⟩
  have : Module.Finite B V := Module.Finite.of_restrictScalars_finite L B V
  have : Algebra.FormallyUnramified ℚ M := Algebra.FormallyUnramified.of_isSeparable ℚ M
  have : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field L B
  have : IsArtinianRing B := IsArtinianRing.of_finite L B
  have : IsSemisimpleRing B := IsArtinianRing.isSemisimpleRing_of_isReduced B
  have : Module.Projective B V := Module.projective_of_isSemisimpleRing B V
  let : Algebra ℚ W := (algebraMap L W).comp (algebraMap ℚ L) |>.toAlgebra
  let h := AlgHom.liftEquiv ℚ L M W (IsScalarTower.toAlgHom ℚ M W)
  let : Algebra B W := h.toRingHom.toAlgebra
  have : IsScalarTower M B W := IsScalarTower.of_algebraMap_eq fun m => by
    change algebraMap M W m = h (1 ⊗ₜ[ℚ] m)
    simp [h]
  let e := AlgEquiv.ofBijective G bi
  let t := AlgEquiv.ofBijective (LinearMap.tensorProductEnd B W V) (virtualProjectiveEnd B W V)
  exact ⟨_, ⟨(extendTwice M B W C).trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : W ≃ₐ[W] W) e).trans <|
    t.trans (LinearMap.toMatrixAlgEquiv (Module.finBasis W (W ⊗[B] V)))⟩⟩

end Langlands.Shimura.PEL.KottwitzPointCount
