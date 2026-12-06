import Langlands.Shimura.PEL.HarrisKottwitzCohomologyEuler
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Finite sums of Harris Euler–Poincaré characteristics -/

/-! # The Harris Euler–Poincaré characteristic from the compact action -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Algebra Module Langlands.Archimedean
open scoped Classical TensorProduct

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "V" P => ↥((P : RealRepresentation D C).finitePart.toSubmodule)

private theorem product_hasDerivAt {ι : Type*} [Fintype ι]
    (P : ι → RealRepresentation.{u,v,w,h} D C) {Y : D.realLieAlgebra}
    (hY : Y ∈ D.archimedeanCentralizerLie C) (v : ∀ i, V (P i))
    (ℓ : (∀ i, V (P i)) →ₗ[ℂ] ℂ) :
    HasDerivAt
      (fun t => ℓ (fun i => (P i).compactAction (D.archimedeanOneParameter C hY t) (v i)))
      (ℓ (fun i => (P i).lie ((1 : ℂ) ⊗ₜ[ℝ] Y) (v i))) 0 := by
  have hsum (w : ∀ i, V (P i)) : (∑ i, ℓ (Pi.single i (w i))) = ℓ w := by
    rw [← map_sum, LinearMap.sum_single_apply]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (P i).isGKModule.2.2.1 _ _ (D.archimedeanTangent_archimedeanOneParameter C hY)
      (v i) (ℓ.comp (LinearMap.single ℂ (fun j => V (P j)) i)))
  simpa only [LinearMap.comp_apply, LinearMap.single_apply, hsum] using hd

private theorem productIntertwines_lie {ι κ : Type*} [Fintype ι]
    (P : ι → RealRepresentation.{u,v,w,h} D C) (Q : κ → RealRepresentation.{u,v,w,h} D C)
    (e : (∀ i, V (P i)) →ₗ[ℂ] (∀ j, V (Q j)))
    (hK : ∀ (k : K∞) v,
      e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j))
    (X : 𝔤) (hX : X ∈ (D.archimedeanPair C).kAlgebra) (v : ∀ i, V (P i)) :
    e (fun i => (P i).lie X (v i)) = fun j => (Q j).lie X (e v j) := by
  let S : LieSubalgebra ℂ 𝔤 :=
    { carrier := {X | ∀ v, e (fun i => (P i).lie X (v i)) = fun j => (Q j).lie X (e v j)}
      zero_mem' := by
        intro v
        simp only [map_zero, LinearMap.zero_apply]
        exact e.map_zero
      add_mem' := by
        intro x y hx hy v
        simp only [map_add, LinearMap.add_apply]
        change e ((fun i => (P i).lie x (v i)) + (fun i => (P i).lie y (v i))) = _
        rw [map_add, hx v, hy v]
        rfl
      smul_mem' := by
        intro c x hx v
        simp only [map_smul, LinearMap.smul_apply]
        change e (c • (fun i => (P i).lie x (v i))) = _
        rw [map_smul, hx v]
        rfl
      lie_mem' := by
        intro x y hx hy v
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply]
        change e ((fun i => (P i).lie x ((P i).lie y (v i))) -
          (fun i => (P i).lie y ((P i).lie x (v i)))) = _
        rw [map_sub, hx (fun i => (P i).lie y (v i)), hy (fun i => (P i).lie x (v i)),
          hy v, hx v]
        rfl }
  have hS : (D.archimedeanPair C).kAlgebra ≤ S := by
    change LieSubalgebra.lieSpan ℂ 𝔤 _ ≤ S
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨Y, rfl⟩ v
    funext j
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    let γ := D.archimedeanOneParameter C Y.property
    have hγ := D.archimedeanTangent_archimedeanOneParameter C Y.property
    have hv₁ := product_hasDerivAt D C P Y.property v
      (ℓ.comp ((LinearMap.proj j).comp e))
    have hv₂ := (Q j).isGKModule.2.2.1 γ _ hγ (e v j) ℓ
    exact (by simpa only [LinearMap.comp_apply, LinearMap.proj_apply, hK] using hv₁ :
      HasDerivAt (fun t => ℓ ((Q j).compactAction (γ t) (e v j)))
        (ℓ (e (fun i => (P i).lie ((1 : ℂ) ⊗ₜ[ℝ] Y.val) (v i)) j)) 0).unique hv₂
  exact hS hX v

section Tensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {M : ι → Type*} {N : κ → Type*} {S : Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]
  [AddCommGroup S] [Module ℂ S]

private def tensorProductEquiv (e : (∀ i, M i) ≃ₗ[ℂ] (∀ j, N j)) :
    (∀ i, M i ⊗[ℂ] S) ≃ₗ[ℂ] (∀ j, N j ⊗[ℂ] S) :=
  (TensorProduct.piLeft ℂ S M).symm ≪≫ₗ
    TensorProduct.congr e (LinearEquiv.refl ℂ S) ≪≫ₗ TensorProduct.piLeft ℂ S N

private theorem tensorPiLeft_tmul (v : ∀ i, M i) (s : S) :
    TensorProduct.piLeft ℂ S M (v ⊗ₜ[ℂ] s) = fun i => v i ⊗ₜ[ℂ] s := by
  funext i
  simp [TensorProduct.piLeft, LinearEquiv.piCongrRight_apply]

private theorem tensorProductEquiv_tmul (e : (∀ i, M i) ≃ₗ[ℂ] (∀ j, N j))
    (v : ∀ i, M i) (s : S) :
    tensorProductEquiv e (fun i => v i ⊗ₜ[ℂ] s) = fun j => e v j ⊗ₜ[ℂ] s := by
  rw [tensorProductEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← tensorPiLeft_tmul v s, LinearEquiv.symm_apply_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, tensorPiLeft_tmul]

private theorem tensorProductEquiv_intertwines (e : (∀ i, M i) ≃ₗ[ℂ] (∀ j, N j))
    (A : ∀ i, Module.End ℂ (M i)) (B : ∀ j, Module.End ℂ (N j)) (c : Module.End ℂ S)
    (he : ∀ v, e (fun i => A i (v i)) = fun j => B j (e v j))
    (z : ∀ i, M i ⊗[ℂ] S) :
    tensorProductEquiv e (fun i => TensorProduct.map (A i) c (z i)) =
      fun j => TensorProduct.map (B j) c (tensorProductEquiv e z j) := by
  let J := TensorProduct.piLeft ℂ S M
  obtain ⟨z, rfl⟩ := J.surjective z
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [J, tensorPiLeft_tmul, TensorProduct.map_tmul, tensorProductEquiv_tmul, he]
  | add z z' hz hz' =>
    change tensorProductEquiv e (LinearMap.piMap (fun i => TensorProduct.map (A i) c)
        (J (z + z'))) =
      LinearMap.piMap (fun j => TensorProduct.map (B j) c) (tensorProductEquiv e (J (z + z')))
    simp only [map_add]
    exact congrArg₂ (· + ·) hz hz'

end Tensor

section Cochains

variable {K 𝔩 ι κ : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
  {M : ι → Type*} {N : κ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]
  (pair : HarishChandraPair K 𝔩)
  {α : ∀ i, Representation ℂ K (M i)} {β : ∀ j, Representation ℂ K (N j)}
  {π : ∀ i, 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ (M i)} {τ : ∀ j, 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ (N j)}

private def productCochainsMap (q : ℕ) (e : (∀ i, M i) →ₗ[ℂ] (∀ j, N j))
    (hK : ∀ k v, e (fun i => α i k (v i)) = fun j => β j k (e v j))
    (hk : ∀ X ∈ pair.kAlgebra, ∀ v, e (fun i => π i X (v i)) = fun j => τ j X (e v j)) :
    (∀ i, pair.cochains (α i) (π i) q) →ₗ[ℂ] (∀ j, pair.cochains (β j) (τ j) q) where
  toFun f j := ⟨((LinearMap.proj j).comp e).compAlternatingMap
    (AlternatingMap.pi fun i => (f i).val), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x l hl
      have hzero : (fun i => (f i).val x) = 0 := funext fun i => (f i).property.1.1 x l hl
      change e (fun i => (f i).val x) j = 0
      rw [hzero, map_zero]
      rfl
    · intro X hX x
      have hsum : (fun i => π i X ((f i).val x)) =
          ∑ l : Fin q, fun i => (f i).val (Function.update x l ⁅X, x l⁆) := by
        funext i
        simpa only [Finset.sum_apply] using (f i).property.1.2 X hX x
      change τ j X (e (fun i => (f i).val x) j) =
        ∑ l, e (fun i => (f i).val (Function.update x l ⁅X, x l⁆)) j
      rw [← congrFun (hk X hX (fun i => (f i).val x)) j, hsum, map_sum, Finset.sum_apply]
    · intro k x
      change e (fun i => (f i).val (fun l => pair.ad k (x l))) j =
        β j k (e (fun i => (f i).val x) j)
      simp only [fun i => (f i).property.2 k x, hK]⟩
  map_add' f g := by
    funext j
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change e ((fun i => (f i).val x) + (fun i => (g i).val x)) j = _
    rw [map_add]
    rfl
  map_smul' c f := by
    funext j
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change e (c • (fun i => (f i).val x)) j = _
    rw [map_smul]
    rfl

private def productCochainsEquiv (q : ℕ) (e : (∀ i, M i) ≃ₗ[ℂ] (∀ j, N j))
    (hK : ∀ k v, e (fun i => α i k (v i)) = fun j => β j k (e v j))
    (hk : ∀ X ∈ pair.kAlgebra, ∀ v, e (fun i => π i X (v i)) = fun j => τ j X (e v j)) :
    (∀ i, pair.cochains (α i) (π i) q) ≃ₗ[ℂ] (∀ j, pair.cochains (β j) (τ j) q) where
  toLinearMap := productCochainsMap pair q e.toLinearMap hK hk
  invFun := productCochainsMap pair q e.symm.toLinearMap
    (fun k v => e.injective (by simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hK]))
    (fun X hX v => e.injective (by simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hk X hX]))
  left_inv f := by
    funext i
    exact Subtype.ext (AlternatingMap.ext fun x => congrFun (e.symm_apply_apply (fun j => (f j).val x)) i)
  right_inv f := by
    funext j
    exact Subtype.ext (AlternatingMap.ext fun x => congrFun (e.apply_symm_apply (fun i => (f i).val x)) j)

end Cochains

private theorem finite_cochains {K 𝔩 T : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup T] [Module ℂ T] (pair : HarishChandraPair K 𝔩)
    (α : Representation ℂ K T) (π : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ T) (q : ℕ)
    (h : Module.Finite ℂ (pair.equivariantCochains α q)) :
    Module.Finite ℂ (pair.cochains α π q) := by
  let := h
  exact Submodule.finiteDimensional_of_le inf_le_right

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- An intertwiner of finite sums of `K_∞`-actions gives an equivalence of the
corresponding sums of Harris relative cochains in every degree. -/
def harrisRelativeCochainsProductEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → RealRepresentation.{u,v,w,h} D C) (Q : κ → RealRepresentation.{u,v,w,h} D C)
    (e : (∀ i, V (P i)) ≃ₗ[ℂ] (∀ j, V (Q j)))
    (hK : ∀ (k : K∞) v,
      e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j))
    (q : ℕ) :
    (∀ i, harrisRelativeCochains D C ρ (P i) q) ≃ₗ[ℂ]
      (∀ j, harrisRelativeCochains D C ρ (Q j) q) := by
  let J := tensorProductEquiv (S := ℂ ⊗[L] W) e
  refine productCochainsEquiv (D.archimedeanPair C) q J ?_ ?_
  · intro k z
    simpa only [J, Representation.tprod_apply] using tensorProductEquiv_intertwines e
      (fun i => (P i).compactAction k) (fun j => (Q j).compactAction k)
      (D.coefficientKRepresentation C ρ k) (hK k) z
  · intro X hX z
    have h₁ := tensorProductEquiv_intertwines e (fun i => (P i).lie X) (fun j => (Q j).lie X)
      (LinearMap.id : Module.End ℂ (ℂ ⊗[L] W))
      (productIntertwines_lie D C P Q e.toLinearMap hK X hX) z
    have h₂ := tensorProductEquiv_intertwines e
      (fun i => (LinearMap.id : Module.End ℂ (V (P i))))
      (fun j => (LinearMap.id : Module.End ℂ (V (Q j))))
      (D.coefficientLie ρ X) (fun _ => rfl) z
    change J ((fun i => TensorProduct.map ((P i).lie X) LinearMap.id (z i)) +
      (fun i => TensorProduct.map LinearMap.id (D.coefficientLie ρ X) (z i))) = _
    rw [map_add]
    exact congrArg₂ (· + ·) h₁ h₂

private theorem sum_eulerPoincare_eq_sum_finrank_cochains [FiniteDimensional L W]
    {η : Type*} [Fintype η] (R : η → RealRepresentation.{u,v,w,h} D C) :
    ∑ i, eulerPoincare D C ρ (R i) = ∑ q ∈ Finset.range (2 * (n - 1) + 1),
      (-1 : ℂ) ^ q * ((∑ i, finrank ℂ (harrisRelativeCochains D C ρ (R i) q) : ℕ) : ℂ) := by
  simp_rw [eulerPoincare_eq_sum_finrank_cochains, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The sum of Harris Euler–Poincaré characteristics depends only on the sum of
the restricted `K_∞`-actions on the finite vectors. -/
theorem sum_eulerPoincare_eq_of_compactIntertwiner [FiniteDimensional L W]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → RealRepresentation.{u,v,w,h} D C) (Q : κ → RealRepresentation.{u,v,w,h} D C)
    (e : (∀ i, V (P i)) ≃ₗ[ℂ] (∀ j, V (Q j)))
    (hK : ∀ (k : K∞) v,
      e (fun i => (P i).compactAction k (v i)) = fun j => (Q j).compactAction k (e v j)) :
    ∑ i, eulerPoincare D C ρ (P i) = ∑ j, eulerPoincare D C ρ (Q j) := by
  have hfinite (R : RealRepresentation.{u,v,w,h} D C) (q : ℕ) :
      Module.Finite ℂ (harrisRelativeCochains D C ρ R q) := by
    let α := R.compactAction.tprod (D.coefficientKRepresentation C ρ)
    let π := lieTensorRepresentation R.lie (D.coefficientLie ρ)
    exact finite_cochains (D.archimedeanPair C) α π q
      (finiteDimensional_equivariantCochains D C ρ R q)
  have hsum (q : ℕ) : ∑ i, finrank ℂ (harrisRelativeCochains D C ρ (P i) q) =
      ∑ j, finrank ℂ (harrisRelativeCochains D C ρ (Q j) q) := by
    let : ∀ i, Module.Finite ℂ (harrisRelativeCochains D C ρ (P i) q) := fun i => hfinite (P i) q
    let : ∀ j, Module.Finite ℂ (harrisRelativeCochains D C ρ (Q j) q) := fun j => hfinite (Q j) q
    rw [← Module.finrank_pi_fintype, ← Module.finrank_pi_fintype]
    exact (harrisRelativeCochainsProductEquiv D C ρ P Q e hK q).finrank_eq
  rw [sum_eulerPoincare_eq_sum_finrank_cochains, sum_eulerPoincare_eq_sum_finrank_cochains]
  exact Finset.sum_congr rfl fun q _ => by rw [hsum q]

end Langlands.Shimura.KottwitzReal
