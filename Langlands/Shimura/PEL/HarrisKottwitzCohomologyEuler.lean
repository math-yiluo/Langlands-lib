import Langlands.Representation.Archimedean.RelativeCohomologyEuler
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyDegree
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness

/-! # The Harris Euler–Poincaré characteristic from the compact action -/

noncomputable section

set_option autoImplicit false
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

private theorem finiteDimensional_cochains {K 𝔩 V : Type*} [Group K] [LieRing 𝔩]
    [LieAlgebra ℂ 𝔩] [AddCommGroup V] [Module ℂ V] (pair : HarishChandraPair K 𝔩)
    (α : Representation ℂ K V) (π : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (h : FiniteDimensional ℂ (pair.equivariantCochains α q)) :
    FiniteDimensional ℂ (pair.cochains α π q) := by
  let := h
  exact Submodule.finiteDimensional_of_le inf_le_right

section Coefficients

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The Harris relative cochains with the actual tensor product actions used in
`relativeCohomology`. -/
abbrev harrisRelativeCochains (P : RealRepresentation.{u,v,w,h} D C) (q : ℕ) :=
  (D.archimedeanPair C).cochains (P.compactAction.tprod (D.coefficientKRepresentation C ρ))
    (lieTensorRepresentation P.lie (D.coefficientLie ρ)) q

private theorem harrisTensor_covariant (P : RealRepresentation.{u,v,w,h} D C) (k : K∞)
    (X : 𝔤) (z : P.finitePart.toSubmodule ⊗[ℂ] (ℂ ⊗[L] W)) :
    (P.compactAction.tprod (D.coefficientKRepresentation C ρ)) k
        (lieTensorRepresentation P.lie (D.coefficientLie ρ) X z) =
      lieTensorRepresentation P.lie (D.coefficientLie ρ) ((D.archimedeanPair C).ad k X)
        ((P.compactAction.tprod (D.coefficientKRepresentation C ρ)) k z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [lieTensorRepresentation_tmul, map_add, Representation.tprod_apply,
      TensorProduct.map_tmul, P.isGKModule.2.2.2, D.coefficientKRepresentation_coefficientLie]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The Harris Euler–Poincaré characteristic equals the alternating sum of relative
cochain dimensions over its full degree range. -/
theorem eulerPoincare_eq_sum_finrank_cochains [FiniteDimensional L W]
    (P : RealRepresentation.{u,v,w,h} D C) :
    eulerPoincare D C ρ P = ∑ q ∈ Finset.range (2 * (n - 1) + 1),
      (-1 : ℂ) ^ q * (finrank ℂ (harrisRelativeCochains D C ρ P q) : ℂ) := by
  let pair := D.archimedeanPair C
  let α := P.compactAction.tprod (D.coefficientKRepresentation C ρ)
  let π := lieTensorRepresentation P.lie (D.coefficientLie ρ)
  exact pair.sum_finrank_cohomology_eq_sum_finrank_cochains α π
    (harrisTensor_covariant D C ρ P)
    (fun q => finiteDimensional_cochains pair α π q (finiteDimensional_equivariantCochains D C ρ P q))
    (2 * (n - 1))
    (subsingleton_cochains_of_degree D C α π (Nat.lt_succ_self _))

end Coefficients

private theorem intertwines_compactLie (P Q : RealRepresentation.{u,v,w,h} D C)
    (e : P.finitePart.toSubmodule →ₗ[ℂ] Q.finitePart.toSubmodule)
    (he : ∀ k v, e (P.compactAction k v) = Q.compactAction k (e v))
    (X : 𝔤) (hX : X ∈ (D.archimedeanPair C).kAlgebra) (v : P.finitePart.toSubmodule) :
    e (P.lie X v) = Q.lie X (e v) := by
  let S : LieSubalgebra ℂ 𝔤 :=
    { carrier := {X | ∀ v, e (P.lie X v) = Q.lie X (e v)}
      zero_mem' := by intro v; simp
      add_mem' := by
        intro x y hx hy v
        simp only [map_add, LinearMap.add_apply, hx v, hy v]
      smul_mem' := by
        intro c x hx v
        simp only [map_smul, LinearMap.smul_apply, hx v]
      lie_mem' := by
        intro x y hx hy v
        change ∀ v, e (P.lie x v) = Q.lie x (e v) at hx
        change ∀ v, e (P.lie y v) = Q.lie y (e v) at hy
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        change e (P.lie x (P.lie y v) - P.lie y (P.lie x v)) =
          Q.lie x (Q.lie y (e v)) - Q.lie y (Q.lie x (e v))
        simp only [map_sub, hx, hy] }
  have hS : (D.archimedeanPair C).kAlgebra ≤ S := by
    change LieSubalgebra.lieSpan ℂ 𝔤 _ ≤ S
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨Y, rfl⟩ v
    let γ := D.archimedeanOneParameter C Y.property
    have hγ := D.archimedeanTangent_archimedeanOneParameter C Y.property
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    have hv₁ := P.isGKModule.2.2.1 γ _ hγ v (ℓ.comp e)
    have hv₂ := Q.isGKModule.2.2.1 γ _ hγ (e v) ℓ
    exact (by simpa only [LinearMap.comp_apply, he] using hv₁ :
      HasDerivAt (fun t => ℓ (Q.compactAction (γ t) (e v)))
        (ℓ (e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y.val) v))) 0).unique hv₂
  exact hS hX v

section Intertwining

variable {K 𝔩 V₁ V₂ : Type*} [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

variable (pair : HarishChandraPair K 𝔩)
  {α₁ : Representation ℂ K V₁} {α₂ : Representation ℂ K V₂}
  {π₁ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V₁} {π₂ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V₂}

private def cochainsMap (e : V₁ →ₗ[ℂ] V₂)
    (hK : ∀ k v, e (α₁ k v) = α₂ k (e v))
    (hk : ∀ X ∈ pair.kAlgebra, ∀ v, e (π₁ X v) = π₂ X (e v)) (q : ℕ) :
    pair.cochains α₁ π₁ q →ₗ[ℂ] pair.cochains α₂ π₂ q :=
  ((e.compAlternatingMapₗ ℂ).comp (pair.cochains α₁ π₁ q).subtype).codRestrict _
    (fun z => by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x i hi
        change e (z.val x) = 0
        rw [z.property.1.1 x i hi, map_zero]
      · intro y hy x
        change π₂ y (e (z.val x)) = ∑ i, e (z.val (Function.update x i ⁅y, x i⁆))
        rw [← hk y hy, z.property.1.2 y hy, map_sum]
      · intro k x
        change e (z.val (fun i => pair.ad k (x i))) = α₂ k (e (z.val x))
        rw [z.property.2 k x, hK])

private def cochainsEquiv (e : V₁ ≃ₗ[ℂ] V₂)
    (hK : ∀ k v, e (α₁ k v) = α₂ k (e v))
    (hk : ∀ X ∈ pair.kAlgebra, ∀ v, e (π₁ X v) = π₂ X (e v)) (q : ℕ) :
    pair.cochains α₁ π₁ q ≃ₗ[ℂ] pair.cochains α₂ π₂ q := by
  let forward := cochainsMap pair e.toLinearMap hK hk q
  let backward : pair.cochains α₂ π₂ q →ₗ[ℂ] pair.cochains α₁ π₁ q :=
    cochainsMap pair e.symm.toLinearMap
      (fun k v => e.injective (by simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hK]))
      (fun X hX v => e.injective (by simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hk X hX])) q
  exact
    { toLinearMap := forward
      invFun := backward
      left_inv := fun z => Subtype.ext (AlternatingMap.ext fun x => e.symm_apply_apply (z.val x))
      right_inv := fun z => Subtype.ext (AlternatingMap.ext fun x => e.apply_symm_apply (z.val x)) }

end Intertwining

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- A compact intertwining equivalence on finite vectors induces an equivalence of Harris
relative cochains in each degree. -/
def harrisRelativeCochainsEquiv (P Q : RealRepresentation.{u,v,w,h} D C)
    (e : P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule)
    (hK : ∀ k v, e (P.compactAction k v) = Q.compactAction k (e v)) (q : ℕ) :
    harrisRelativeCochains D C ρ P q ≃ₗ[ℂ] harrisRelativeCochains D C ρ Q q := by
  let J := TensorProduct.congr e (LinearEquiv.refl ℂ (ℂ ⊗[L] W))
  refine cochainsEquiv (D.archimedeanPair C) J ?_ ?_ q
  · intro k z
    induction z using TensorProduct.inductionOn with
    | tmul v w => simp only [J, Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, hK]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · intro X hX z
    have he := intertwines_compactLie D C P Q e.toLinearMap hK X hX
    induction z using TensorProduct.inductionOn with
    | tmul v w => simp only [J, lieTensorRepresentation_tmul, map_add,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.coe_coe] at he ⊢
                  rw [he]
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The Harris Euler–Poincaré characteristic depends only on the restricted
`K_∞`-action on the finite vectors. -/
theorem eulerPoincare_eq_of_compactIntertwiner [FiniteDimensional L W]
    (P Q : RealRepresentation.{u,v,w,h} D C)
    (e : P.finitePart.toSubmodule ≃ₗ[ℂ] Q.finitePart.toSubmodule)
    (hK : ∀ k v, e (P.compactAction k v) = Q.compactAction k (e v)) :
    eulerPoincare D C ρ P = eulerPoincare D C ρ Q := by
  rw [eulerPoincare_eq_sum_finrank_cochains, eulerPoincare_eq_sum_finrank_cochains]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(harrisRelativeCochainsEquiv D C ρ P Q e hK q).finrank_eq]

end Langlands.Shimura.KottwitzReal
