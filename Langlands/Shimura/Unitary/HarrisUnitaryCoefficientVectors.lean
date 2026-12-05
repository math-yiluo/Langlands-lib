import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology

/-!
# The vectors of `V ⊗ M` fixed by the factors away from the distinguished place

See `HarrisUnitaryCoefficientVectors.md`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Tensor products with a finite-dimensional space -/

section TensorDual

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M]

variable (V M) in
/-- `V ⊗ M ≅ Hom(M^*, V)`, `v ⊗ m ↦ (φ ↦ φ(m) v)`, for a finite-dimensional `M`. -/
def tensorDualHomEquiv : V ⊗[ℂ] M ≃ₗ[ℂ] (Module.Dual ℂ M →ₗ[ℂ] V) :=
  (TensorProduct.comm ℂ V M).trans
    ((TensorProduct.congr (Module.evalEquiv ℂ M) (LinearEquiv.refl ℂ V)).trans
      (dualTensorHomEquiv ℂ (Module.Dual ℂ M) V))

@[simp] theorem tensorDualHomEquiv_tmul (v : V) (m : M) (φ : Module.Dual ℂ M) :
    tensorDualHomEquiv V M (v ⊗ₜ m) φ = φ m • v := rfl

/-- `A ⊗ B` corresponds to `T ↦ A ∘ T ∘ Bᵀ`. -/
theorem tensorDualHomEquiv_map (A : V →ₗ[ℂ] V) (B : M →ₗ[ℂ] M) (t : V ⊗[ℂ] M) :
    tensorDualHomEquiv V M (TensorProduct.map A B t) =
      A ∘ₗ tensorDualHomEquiv V M t ∘ₗ B.dualMap := by
  induction t using TensorProduct.inductionOn with
  | tmul v m =>
    ext φ
    simp [LinearMap.dualMap_apply, map_smul]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, LinearMap.add_comp, LinearMap.comp_add]

/-- `A ⊗ 1 + 1 ⊗ B` corresponds to `T ↦ A ∘ T + T ∘ Bᵀ`. -/
theorem tensorDualHomEquiv_lie (A : V →ₗ[ℂ] V) (B : M →ₗ[ℂ] M) (t : V ⊗[ℂ] M) :
    tensorDualHomEquiv V M (A.rTensor M t + B.lTensor V t) =
      A ∘ₗ tensorDualHomEquiv V M t + tensorDualHomEquiv V M t ∘ₗ B.dualMap := by
  induction t using TensorProduct.inductionOn with
  | tmul v m =>
    ext φ
    simp [LinearMap.dualMap_apply, map_smul]
  | add a b ha hb =>
    have hsplit : A.rTensor M (a + b) + B.lTensor V (a + b) =
        (A.rTensor M a + B.lTensor V a) + (A.rTensor M b + B.lTensor V b) := by
      rw [map_add, map_add]
      abel
    rw [hsplit, map_add, ha, hb, map_add, LinearMap.add_comp, LinearMap.comp_add]
    abel

/-- **Product rule for pure tensors.** If the matrix coefficients of `a` and `b` have
derivatives given by `a'` and `b'` at `0`, then every linear functional of `a(s) ⊗ b(s)` has
derivative the functional of `a' ⊗ b(0) + a(0) ⊗ b'` at `0`. -/
theorem hasDerivAt_tmul {a : ℝ → V} {b : ℝ → M} {a' : V} {b' : M}
    (ha : ∀ ℓ : V →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (a s)) (ℓ a') 0)
    (hb : ∀ ℓ : M →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (b s)) (ℓ b') 0)
    (Λ : V ⊗[ℂ] M →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => Λ (a s ⊗ₜ b s)) (Λ (a' ⊗ₜ b 0 + a 0 ⊗ₜ b')) 0 := by
  let e := Module.finBasis ℂ M
  have hexp : ∀ (x : V) (y : M), Λ (x ⊗ₜ y) = ∑ j, e.coord j y * Λ (x ⊗ₜ e j) := by
    intro x y
    conv_lhs => rw [← e.sum_repr y]
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hfun : (fun s => Λ (a s ⊗ₜ b s)) = fun s => ∑ j, e.coord j (b s) * Λ (a s ⊗ₜ e j) :=
    funext fun s => hexp _ _
  rw [hfun, map_add, hexp a' (b 0), hexp (a 0) b', ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 := hb (e.coord j)
  have h2 := ha (Λ ∘ₗ (TensorProduct.mk ℂ V M).flip (e j))
  convert h1.fun_mul h2 using 1
  · rfl
  · rw [add_comm]
    rfl

end TensorDual

/-! ## The compact factors inside `K₀,∞` -/

section Compact

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

/-- The compact factors lie in `K₀,∞`. -/
theorem harrisFactorComplement_le_harrisUnitaryK :
    harrisFactorComplement n d ≤ harrisUnitaryK n I d := by
  intro g hg
  change ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d *
      signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      I → Matrix (Fin n) (Fin n) ℂ) d
  rw [mem_harrisFactorComplement_iff.mp hg, one_mul, mul_one]

/-- An element of `K₀,∞` has component `1` at `d` exactly when it lies in the compact factors. -/
theorem harrisFactorKProjection_eq_one_iff {k : harrisUnitaryK n I d} :
    harrisFactorKProjection n d k = 1 ↔
      (k : (harrisArchimedeanInvolution n I d).unitary) ∈ harrisFactorComplement n d := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- The factor at `d` of `K₀,∞` commutes with the elements with component `1` at `d`. -/
theorem harrisFactorKInclusion_commute (h : harrisUnitaryK n Unit ()) {k : harrisUnitaryK n I d}
    (hk : harrisFactorKProjection n d k = 1) :
    harrisFactorKInclusion n d h * k = k * harrisFactorKInclusion n d h :=
  Subtype.ext (harrisFactorInclusion_commute (h : (harrisArchimedeanInvolution n Unit ()).unitary)
    (harrisFactorKProjection_eq_one_iff.mp hk))

end Compact

/-! ## The actions on `M` at the factor at `d` and on the compact factors -/

section PartActions

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

omit [Fintype I] in
/-- On the compact factors, `ρ_M` is the action of `ξK`. -/
theorem harrisFactorPartK_apply_coe_of_mem {g : (harrisArchimedeanInvolution n I d).unitary}
    (hg : g ∈ harrisFactorComplement n d) (m : M.toSubmodule) :
    (harrisFactorPartK M g m : W) = ξK g m := by
  rw [harrisFactorPartK_apply_coe]
  have h1 : harrisFactorProjection n d g = 1 := hg
  rw [h1, map_one, inv_one, one_mul]

omit [Fintype I] in
/-- The factor at `d` acts trivially on `M`. -/
theorem harrisFactorPartK_inclusion (h : (harrisArchimedeanInvolution n Unit ()).unitary) :
    harrisFactorPartK M (harrisFactorInclusion n d h) = 1 := by
  ext m
  rw [harrisFactorPartK_apply_coe, harrisFactorProjection_inclusion, inv_mul_cancel, map_one]
  rfl

/-- The Lie algebra of the factor at `d` acts by `0` on `M`. -/
theorem harrisFactorPartLie_inclusion (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisFactorPartLie M hξ (harrisFactorLieInclusion n d X) = 0 := by
  ext m
  rw [harrisFactorPartLie_apply_coe, harrisFactorComplementLie_inclusion, map_zero]
  rfl

/-- For `Y` with component `0` at `d`, `π_M(Y)` is the action of `ξ(Y)`. -/
theorem harrisFactorPartLie_apply_coe_of_projection_eq_zero
    (hξ : IsHarrisUnitaryDifferential ξK ξ) {Y : HarrisUnitaryLieAlgebra n I}
    (hY : harrisFactorLieProjection n d Y = 0) (m : M.toSubmodule) :
    (harrisFactorPartLie M hξ Y m : W) = ξ Y m := by
  rw [harrisFactorPartLie_apply_coe, harrisFactorComplementLie_apply, hY, map_zero, sub_zero]

end PartActions

/-! ## Invariants under the compact factors are killed by their Lie algebra -/

section Invariants

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The one-parameter subgroup of a real-form element with component `0` at `d`, as a curve in
`K₀,∞`. -/
def harrisFactorComplementCurve {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0) (s : ℝ) :
    harrisUnitaryK n I d :=
  ⟨harrisUnitaryExpCurve Y hY s,
    harrisFactorComplement_le_harrisUnitaryK (harrisUnitaryExpCurve_mem_complement hY hYd s)⟩

omit [Fintype I] in
@[simp] theorem harrisFactorComplementCurve_coe {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0) (s : ℝ) :
    (harrisFactorComplementCurve hY hYd s : (harrisArchimedeanInvolution n I d).unitary) =
      harrisUnitaryExpCurve Y hY s :=
  rfl

omit [Fintype I] in
theorem harrisFactorComplementCurve_projection {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0) (s : ℝ) :
    harrisFactorKProjection n d (harrisFactorComplementCurve hY hYd s) = 1 :=
  harrisFactorKProjection_eq_one_iff.mpr (harrisUnitaryExpCurve_mem_complement hY hYd s)

omit [Fintype I] in
theorem harrisFactorComplementCurve_isTangent {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0) :
    (harrisUnitaryPair n I d).IsTangent (harrisFactorComplementCurve hY hYd) Y :=
  isHarrisUnitaryTangent_expCurve Y hY

omit [Fintype I] in
theorem harrisFactorComplementCurve_zero {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0) :
    harrisFactorComplementCurve hY hYd 0 = 1 :=
  Subtype.ext (harrisFactorComplementCurve_isTangent hY hYd).1

/-- Along the one-parameter subgroup of a real-form element `Y` with component `0` at `d`, the
matrix coefficients of `V ⊗ M` have derivative given by the action of `Y` at `0`. -/
theorem harrisCoefficientPart_hasDerivAt (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π) {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hYd : harrisFactorLieProjection n d Y = 0)
    (t : V ⊗[ℂ] M.toSubmodule) (Λ : V ⊗[ℂ] M.toSubmodule →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => Λ (harrisCoefficientPartK ρ M (harrisFactorComplementCurve hY hYd s) t))
      (Λ (harrisCoefficientPartLie π M hξ Y t)) 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul v m =>
    have hγ := harrisFactorComplementCurve_isTangent hY hYd
    have h0 := harrisFactorComplementCurve_zero hY hYd
    have ha : ∀ ℓ : V →ₗ[ℂ] ℂ,
        HasDerivAt (fun s => ℓ (ρ (harrisFactorComplementCurve hY hYd s) v)) (ℓ (π Y v)) 0 :=
      fun ℓ => hGK.2.2.1 _ Y hγ v ℓ
    have hb : ∀ ℓ : M.toSubmodule →ₗ[ℂ] ℂ,
        HasDerivAt (fun s => ℓ (harrisFactorPartK M
          (harrisFactorComplementCurve hY hYd s : (harrisArchimedeanInvolution n I d).unitary) m))
          (ℓ (harrisFactorPartLie M hξ Y m)) 0 := by
      intro ℓ
      obtain ⟨L, hL⟩ := LinearMap.exists_extend ℓ
      have hLe (u : M.toSubmodule) : ℓ u = L u := (LinearMap.congr_fun hL u).symm
      simp_rw [hLe, harrisFactorComplementCurve_coe, harrisFactorPartK_apply_coe_of_mem M
        (harrisUnitaryExpCurve_mem_complement hY hYd _),
        harrisFactorPartLie_apply_coe_of_projection_eq_zero M hξ hYd]
      exact hξ (fun s => (harrisFactorComplementCurve hY hYd s :
        (harrisArchimedeanInvolution n I d).unitary)) Y hγ m L
    have h := hasDerivAt_tmul (a := fun s => ρ (harrisFactorComplementCurve hY hYd s) v)
      (b := fun s => harrisFactorPartK M
        (harrisFactorComplementCurve hY hYd s : (harrisArchimedeanInvolution n I d).unitary) m)
      ha hb Λ
    rw [h0] at h
    simp only [map_one, OneMemClass.coe_one, Module.End.one_apply] at h
    simpa only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
      MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      lieTensorRepresentation_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul] using h
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

/-- **Invariants of the compact factors.** For a `(𝔤, K₀,∞)`-module `V`, a vector of `V ⊗ M`
fixed by every element of `K₀,∞` with component `1` at `d` is killed by every `Y` with
component `0` at `d`. -/
theorem harrisCoefficientPartLie_eq_zero (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π) {t : V ⊗[ℂ] M.toSubmodule}
    (ht : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      harrisCoefficientPartK ρ M k t = t)
    {Y : HarrisUnitaryLieAlgebra n I} (hYd : harrisFactorLieProjection n d Y = 0) :
    harrisCoefficientPartLie π M hξ Y t = 0 := by
  refine harrisFactorComplementLie_induction
    (p := fun Y => harrisCoefficientPartLie π M hξ Y t = 0) ?_ ?_ ?_ hYd
  · intro Y hY hYd
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun Λ => ?_
    have h := harrisCoefficientPart_hasDerivAt M hξ hGK hY hYd t Λ
    simp_rw [ht _ (harrisFactorComplementCurve_projection hY hYd _)] at h
    exact h.unique (hasDerivAt_const 0 _)
  · intro Y Z hY hZ
    rw [map_add, LinearMap.add_apply, hY, hZ, add_zero]
  · intro c Y hY
    rw [map_smul, LinearMap.smul_apply, hY, smul_zero]

end Invariants

/-! ## Intertwiners from the dual of `M` -/

section Hom

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisUnitaryK n I d) V)
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The action `k ↦ ρ_M(k)` of `K₀,∞` on `M` through the compact factors. -/
abbrev harrisCoefficientPartRep : Representation ℂ (harrisUnitaryK n I d) M.toSubmodule :=
  (harrisFactorPartK M).comp (harrisUnitaryK n I d).subtype

/-- The linear maps `T : M^* → V` with `T ∘ ρ_M^*(k) = ρ(k) ∘ T` for every `k ∈ K₀,∞` with
component `1` at `d`: the intertwiners from the dual of `M` to `V` for the compact factors. -/
def harrisCoefficientHom : Submodule ℂ (Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) where
  carrier := {T | ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
    T ∘ₗ (harrisCoefficientPartRep M).dual k = ρ k ∘ₗ T}
  zero_mem' k _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  add_mem' {T T'} hT hT' k hk := by
    rw [LinearMap.add_comp, LinearMap.comp_add, hT k hk, hT' k hk]
  smul_mem' c T hT k hk := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hT k hk]

variable {ρ M}

omit [Fintype I] in
theorem mem_harrisCoefficientHom_iff {T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V} :
    T ∈ harrisCoefficientHom ρ M ↔ ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      T ∘ₗ (harrisCoefficientPartRep M).dual k = ρ k ∘ₗ T :=
  Iff.rfl

omit [Fintype I] in
theorem harrisCoefficientHom_postcomp_mem {A : Module.End ℂ V}
    (hA : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ A = A ∘ₗ ρ k)
    {T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V} (hT : T ∈ harrisCoefficientHom ρ M) :
    A ∘ₗ T ∈ harrisCoefficientHom ρ M := by
  intro k hk
  rw [LinearMap.comp_assoc, hT k hk, ← LinearMap.comp_assoc, ← hA k hk, LinearMap.comp_assoc]

variable (ρ M) in
/-- Composition on the left with an endomorphism of `V` commuting with the compact factors. -/
def harrisCoefficientHomPostcomp (A : Module.End ℂ V)
    (hA : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ A = A ∘ₗ ρ k) :
    Module.End ℂ (harrisCoefficientHom ρ M) where
  toFun T := ⟨A ∘ₗ T.1, harrisCoefficientHom_postcomp_mem hA T.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)

omit [Fintype I] in
@[simp] theorem harrisCoefficientHomPostcomp_apply_coe (A : Module.End ℂ V)
    (hA : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ A = A ∘ₗ ρ k) (T : harrisCoefficientHom ρ M) :
    (harrisCoefficientHomPostcomp ρ M A hA T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) =
      A ∘ₗ (T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) := rfl

omit [Fintype I] in
theorem harrisCoefficientHomPostcomp_congr {A B : Module.End ℂ V} (h : A = B)
    (hA : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ A = A ∘ₗ ρ k) :
    harrisCoefficientHomPostcomp ρ M A hA = harrisCoefficientHomPostcomp ρ M B (h ▸ hA) := by
  subst h
  rfl

omit [Fintype I] in
/-- Composition on the left turns commutators into commutators. -/
theorem harrisCoefficientHomPostcomp_lie (A B : Module.End ℂ V)
    (hA : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ A = A ∘ₗ ρ k)
    (hB : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ B = B ∘ₗ ρ k)
    (hAB : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      ρ k ∘ₗ ⁅A, B⁆ = ⁅A, B⁆ ∘ₗ ρ k) :
    harrisCoefficientHomPostcomp ρ M ⁅A, B⁆ hAB =
      ⁅harrisCoefficientHomPostcomp ρ M A hA, harrisCoefficientHomPostcomp ρ M B hB⁆ := by
  apply LinearMap.ext
  intro T
  apply Subtype.ext
  apply LinearMap.ext
  intro φ
  change ⁅A, B⁆ (T.1 φ) = A (B (T.1 φ)) - B (A (T.1 φ))
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]

omit [Fintype I] in
theorem harrisFactorKInclusion_rho_commute (h : harrisUnitaryK n Unit ()) (k : harrisUnitaryK n I d)
    (hk : harrisFactorKProjection n d k = 1) :
    ρ k ∘ₗ ρ (harrisFactorKInclusion n d h) = ρ (harrisFactorKInclusion n d h) ∘ₗ ρ k := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    harrisFactorKInclusion_commute h hk]

variable (ρ M) in
/-- The compact group of the factor at `d` acting on `harrisCoefficientHom`,
`h · T = ρ(incl h) ∘ T`. -/
def harrisCoefficientHomK : Representation ℂ (harrisUnitaryK n Unit ()) (harrisCoefficientHom ρ M)
    where
  toFun h := harrisCoefficientHomPostcomp ρ M (ρ (harrisFactorKInclusion n d h))
    fun k hk => harrisFactorKInclusion_rho_commute h k hk
  map_one' := by
    ext T φ
    simp
  map_mul' h h' := by
    ext T φ
    simp [map_mul]

omit [Fintype I] in
@[simp] theorem harrisCoefficientHomK_apply_coe (h : harrisUnitaryK n Unit ())
    (T : harrisCoefficientHom ρ M) :
    (harrisCoefficientHomK ρ M h T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) =
      ρ (harrisFactorKInclusion n d h) ∘ₗ (T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) := rfl

omit [Fintype I] in
theorem harrisFactorLieInclusion_pi_commute
    (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
      ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))
    (X : HarrisUnitaryLieAlgebra n Unit) (k : harrisUnitaryK n I d)
    (hk : harrisFactorKProjection n d k = 1) :
    ρ k ∘ₗ π (harrisFactorLieInclusion n d X) = π (harrisFactorLieInclusion n d X) ∘ₗ ρ k := by
  ext v
  rw [LinearMap.comp_apply, hρ, LinearMap.comp_apply]
  congr 2
  exact harrisUnitaryAd_lieInclusion_of_mem_complement (harrisFactorKProjection_eq_one_iff.mp hk) X

variable (M) in
/-- The Lie algebra of the factor at `d` acting on `harrisCoefficientHom`,
`X · T = π(incl X) ∘ T`. -/
def harrisCoefficientHomLie
    (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
      ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v)) :
    HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (harrisCoefficientHom ρ M) where
  toFun X := harrisCoefficientHomPostcomp ρ M (π (harrisFactorLieInclusion n d X))
    fun k hk => harrisFactorLieInclusion_pi_commute hρ X k hk
  map_add' X Y := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    apply LinearMap.ext
    intro φ
    change π (harrisFactorLieInclusion n d (X + Y)) (T.1 φ) =
      π (harrisFactorLieInclusion n d X) (T.1 φ) + π (harrisFactorLieInclusion n d Y) (T.1 φ)
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' c X := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    apply LinearMap.ext
    intro φ
    change π (harrisFactorLieInclusion n d (c • X)) (T.1 φ) =
      c • π (harrisFactorLieInclusion n d X) (T.1 φ)
    rw [map_smul, map_smul, LinearMap.smul_apply]
  map_lie' {X Y} := by
    have hXY : π (harrisFactorLieInclusion n d ⁅X, Y⁆) =
        ⁅π (harrisFactorLieInclusion n d X), π (harrisFactorLieInclusion n d Y)⁆ := by
      rw [LieHom.map_lie (harrisFactorLieInclusion n d) X Y,
        LieHom.map_lie π (harrisFactorLieInclusion n d X) (harrisFactorLieInclusion n d Y)]
    exact (harrisCoefficientHomPostcomp_congr hXY _).trans
      (harrisCoefficientHomPostcomp_lie _ _ _ _ _)

omit [Fintype I] in
@[simp] theorem harrisCoefficientHomLie_apply_coe
    (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
      ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))
    (X : HarrisUnitaryLieAlgebra n Unit) (T : harrisCoefficientHom ρ M) :
    (harrisCoefficientHomLie M hρ X T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) =
      π (harrisFactorLieInclusion n d X) ∘ₗ (T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) := rfl

end Hom

/-! ## The identification `(V ⊗ M)₀ ≅ Hom_{K'}(M^*, V)` -/

section Equiv

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hξ : IsHarrisUnitaryDifferential ξK ξ)
  (M : Subrepresentation (harrisFactorComplementRep ξK))

omit [Fintype I] in
theorem tensorDualHomEquiv_harrisCoefficientPartK (k : harrisUnitaryK n I d)
    (t : V ⊗[ℂ] M.toSubmodule) :
    tensorDualHomEquiv V M.toSubmodule (harrisCoefficientPartK ρ M k t) =
      ρ k ∘ₗ tensorDualHomEquiv V M.toSubmodule t ∘ₗ (harrisCoefficientPartRep M k).dualMap :=
  tensorDualHomEquiv_map _ _ t

theorem tensorDualHomEquiv_harrisCoefficientPartLie (X : HarrisUnitaryLieAlgebra n I)
    (t : V ⊗[ℂ] M.toSubmodule) :
    tensorDualHomEquiv V M.toSubmodule (harrisCoefficientPartLie π M hξ X t) =
      π X ∘ₗ tensorDualHomEquiv V M.toSubmodule t +
        tensorDualHomEquiv V M.toSubmodule t ∘ₗ (harrisFactorPartLie M hξ X).dualMap :=
  tensorDualHomEquiv_lie _ _ t

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientPartRep_dual_apply (k : harrisUnitaryK n I d)
    (φ : Module.Dual ℂ M.toSubmodule) :
    (harrisCoefficientPartRep M).dual k φ = (harrisCoefficientPartRep M k⁻¹).dualMap φ := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.dualMap_apply']

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientPartRep_dualMap (k : harrisUnitaryK n I d)
    (φ : Module.Dual ℂ M.toSubmodule) :
    (harrisCoefficientPartRep M k).dualMap φ = (harrisCoefficientPartRep M).dual k⁻¹ φ := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.dualMap_apply', inv_inv]

omit [Fintype I] in
/-- If `t` is fixed by the compact factors, the corresponding map `M^* → V` intertwines them. -/
theorem tensorDualHomEquiv_mem_harrisCoefficientHom {t : V ⊗[ℂ] M.toSubmodule}
    (hK : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
      harrisCoefficientPartK ρ M k t = t) :
    tensorDualHomEquiv V M.toSubmodule t ∈ harrisCoefficientHom ρ M := by
  intro k hk
  have hk' : harrisFactorKProjection n d k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
  have h := congrArg (tensorDualHomEquiv V M.toSubmodule) (hK k⁻¹ hk')
  rw [tensorDualHomEquiv_harrisCoefficientPartK] at h
  apply LinearMap.ext
  intro φ
  have h1 := LinearMap.congr_fun h φ
  simp only [LinearMap.comp_apply] at h1
  simp only [LinearMap.comp_apply]
  calc tensorDualHomEquiv V M.toSubmodule t ((harrisCoefficientPartRep M).dual k φ)
      = tensorDualHomEquiv V M.toSubmodule t ((harrisCoefficientPartRep M k⁻¹).dualMap φ) :=
        congrArg (tensorDualHomEquiv V M.toSubmodule t) (harrisCoefficientPartRep_dual_apply M k φ)
    _ = ρ k (ρ k⁻¹ (tensorDualHomEquiv V M.toSubmodule t
          ((harrisCoefficientPartRep M k⁻¹).dualMap φ))) :=
        (Representation.self_inv_apply ρ k _).symm
    _ = ρ k (tensorDualHomEquiv V M.toSubmodule t φ) := congrArg (ρ k) h1

omit [Fintype I] in
/-- If the map `M^* → V` corresponding to `t` intertwines the compact factors, then `t` is fixed by
them. -/
theorem harrisCoefficientPartK_eq_of_mem_harrisCoefficientHom {t : V ⊗[ℂ] M.toSubmodule}
    (hT : tensorDualHomEquiv V M.toSubmodule t ∈ harrisCoefficientHom ρ M)
    (k : harrisUnitaryK n I d) (hk : harrisFactorKProjection n d k = 1) :
    harrisCoefficientPartK ρ M k t = t := by
  have hk' : harrisFactorKProjection n d k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
  apply (tensorDualHomEquiv V M.toSubmodule).injective
  rw [tensorDualHomEquiv_harrisCoefficientPartK]
  have h := hT k⁻¹ hk'
  apply LinearMap.ext
  intro φ
  have h1 := LinearMap.congr_fun h φ
  simp only [LinearMap.comp_apply] at h1
  simp only [LinearMap.comp_apply]
  calc ρ k (tensorDualHomEquiv V M.toSubmodule t ((harrisCoefficientPartRep M k).dualMap φ))
      = ρ k (tensorDualHomEquiv V M.toSubmodule t ((harrisCoefficientPartRep M).dual k⁻¹ φ)) :=
        congrArg (fun ψ => ρ k (tensorDualHomEquiv V M.toSubmodule t ψ))
          (harrisCoefficientPartRep_dualMap M k φ)
    _ = ρ k (ρ k⁻¹ (tensorDualHomEquiv V M.toSubmodule t φ)) := congrArg (ρ k) h1
    _ = tensorDualHomEquiv V M.toSubmodule t φ := Representation.self_inv_apply ρ k _

/-- `t ∈ (V ⊗ M)₀` exactly when the corresponding map `M^* → V` intertwines the compact factors,
for a `(𝔤, K₀,∞)`-module `V`. -/
theorem mem_harrisFactorVectors_iff_mem_harrisCoefficientHom
    (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π) (t : V ⊗[ℂ] M.toSubmodule) :
    t ∈ harrisFactorVectors n d (harrisCoefficientPartK ρ M) (harrisCoefficientPartLie π M hξ) ↔
      tensorDualHomEquiv V M.toSubmodule t ∈ harrisCoefficientHom ρ M := by
  constructor
  · rintro ⟨hK, -⟩
    exact tensorDualHomEquiv_mem_harrisCoefficientHom M hK
  · intro hT
    have hK : ∀ k : harrisUnitaryK n I d, harrisFactorKProjection n d k = 1 →
        harrisCoefficientPartK ρ M k t = t :=
      fun k hk => harrisCoefficientPartK_eq_of_mem_harrisCoefficientHom M hT k hk
    exact ⟨hK, fun Y hY => harrisCoefficientPartLie_eq_zero M hξ hGK hK hY⟩

/-- **`(V ⊗ M)₀ ≅ Hom_{K'}(M^*, V)`.** For a `(𝔤, K₀,∞)`-module `V`, the vectors of `V ⊗ M` on
which the factors away from `d` act trivially correspond, under `v ⊗ m ↦ (φ ↦ φ(m) v)`, to the
linear maps `M^* → V` intertwining the compact factors. -/
def harrisCoefficientVectorsEquiv (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π) :
    harrisFactorVectors n d (harrisCoefficientPartK ρ M) (harrisCoefficientPartLie π M hξ) ≃ₗ[ℂ]
      harrisCoefficientHom ρ M :=
  (tensorDualHomEquiv V M.toSubmodule).ofSubmodules _ _ (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext T
    rw [Submodule.mem_comap, LinearEquiv.coe_coe,
      mem_harrisFactorVectors_iff_mem_harrisCoefficientHom hξ M hGK, LinearEquiv.apply_symm_apply])

@[simp] theorem harrisCoefficientVectorsEquiv_apply_coe
    (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (t : harrisFactorVectors n d (harrisCoefficientPartK ρ M) (harrisCoefficientPartLie π M hξ)) :
    (harrisCoefficientVectorsEquiv hξ M hGK t : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] V) =
      tensorDualHomEquiv V M.toSubmodule t := rfl

omit [Fintype I] [FiniteDimensional ℂ W] in
/-- The factor at `d` acts trivially on `M`. -/
theorem harrisCoefficientPartRep_inclusion (h : harrisUnitaryK n Unit ()) :
    harrisCoefficientPartRep M (harrisFactorKInclusion n d h) = 1 :=
  harrisFactorPartK_inclusion M (h : (harrisArchimedeanInvolution n Unit ()).unitary)

/-- The identification commutes with the compact group of the factor at `d`. -/
theorem harrisCoefficientVectorsEquiv_unitK (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (h : harrisUnitaryK n Unit ())
    (t : harrisFactorVectors n d (harrisCoefficientPartK ρ M) (harrisCoefficientPartLie π M hξ)) :
    harrisCoefficientVectorsEquiv hξ M hGK
        (harrisFactorVectorsUnitK n d (harrisCoefficientPart_hcov M hξ hGK.2.2.2) h t) =
      harrisCoefficientHomK ρ M h (harrisCoefficientVectorsEquiv hξ M hGK t) := by
  apply Subtype.ext
  simp only [harrisCoefficientVectorsEquiv_apply_coe, harrisCoefficientHomK_apply_coe]
  change tensorDualHomEquiv V M.toSubmodule
      (harrisCoefficientPartK ρ M (harrisFactorKInclusion n d h) (t : V ⊗[ℂ] M.toSubmodule)) =
    ρ (harrisFactorKInclusion n d h) ∘ₗ tensorDualHomEquiv V M.toSubmodule t
  rw [tensorDualHomEquiv_harrisCoefficientPartK, harrisCoefficientPartRep_inclusion,
    Module.End.one_eq_id, LinearMap.dualMap_id, LinearMap.comp_id]

/-- The identification commutes with the Lie algebra of the factor at `d`. -/
theorem harrisCoefficientVectorsEquiv_unitLie (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (X : HarrisUnitaryLieAlgebra n Unit)
    (t : harrisFactorVectors n d (harrisCoefficientPartK ρ M) (harrisCoefficientPartLie π M hξ)) :
    harrisCoefficientVectorsEquiv hξ M hGK
        (harrisFactorVectorsUnitLie n d (harrisCoefficientPart_hcov M hξ hGK.2.2.2) X t) =
      harrisCoefficientHomLie M hGK.2.2.2 X (harrisCoefficientVectorsEquiv hξ M hGK t) := by
  apply Subtype.ext
  simp only [harrisCoefficientVectorsEquiv_apply_coe, harrisCoefficientHomLie_apply_coe]
  change tensorDualHomEquiv V M.toSubmodule
      (harrisCoefficientPartLie π M hξ (harrisFactorLieInclusion n d X)
        (t : V ⊗[ℂ] M.toSubmodule)) =
    π (harrisFactorLieInclusion n d X) ∘ₗ tensorDualHomEquiv V M.toSubmodule t
  rw [tensorDualHomEquiv_harrisCoefficientPartLie, harrisFactorPartLie_inclusion M hξ X]
  have hz : LinearMap.dualMap (0 : Module.End ℂ M.toSubmodule) = 0 :=
    LinearMap.ext fun φ => LinearMap.ext fun m => by simp [LinearMap.dualMap_apply]
  rw [hz, LinearMap.comp_zero, add_zero]

/-- The identification intertwines the actions of the factor at `d`. -/
def harrisCoefficientVectorsIntertwiner (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π) :
    coefficientIntertwiners
      (harrisFactorVectorsUnitK n d (harrisCoefficientPart_hcov M hξ hGK.2.2.2))
      (harrisFactorVectorsUnitLie n d (harrisCoefficientPart_hcov M hξ hGK.2.2.2))
      (harrisCoefficientHomK ρ M) (harrisCoefficientHomLie M hGK.2.2.2) :=
  ⟨(harrisCoefficientVectorsEquiv hξ M hGK).toLinearMap, mem_coefficientIntertwiners.mpr
    ⟨harrisCoefficientVectorsEquiv_unitK hξ M hGK, harrisCoefficientVectorsEquiv_unitLie hξ M hGK⟩⟩

end Equiv

/-! ## The cohomology equivalence -/

section Cohomology

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π)
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
  (M : Subrepresentation (harrisFactorComplementRep ξK)) (hM : IsAtom M)

/-- **Cohomology through the intertwiners from `M^*`.** For a `(𝔤, K₀,∞)`-module `V`, a
finite-dimensional coefficient system `W` with an irreducible differential, and an irreducible
subrepresentation `M` of the compact factors in `W` with multiplicity space `S`, the relative
cohomology of the product pair with coefficients in `V ⊗ W` is isomorphic to that of the
one-factor pair with coefficients in `Hom_{K'}(M^*, V) ⊗ S`. -/
def harrisCoefficientHomCohomologyEquiv (q : ℕ) :
    (harrisUnitaryPair n Unit ()).tensorCohomology (harrisCoefficientHomK ρ M)
        (harrisCoefficientHomLie M hGK.2.2.2)
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
        (harrisFactorMultiplicityLie M hξ) q ≃ₗ[ℂ]
      harrisUnitaryTensorCohomology ρ π ξK ξ q :=
  ((harrisUnitaryPair n Unit ()).cohomologyEquivOfBijective
      (tensorRightCoefficientIntertwiners _ _ (harrisCoefficientVectorsIntertwiner hξ M hGK))
      ((harrisCoefficientVectorsEquiv hξ M hGK).rTensor _).bijective q).symm.trans
    (harrisCoefficientCohomologyEquiv hGK.2.2.2 hξ hirr M hM q)

include hGK hirr hM in
/-- The cohomology of `V ⊗ W` is nonzero in degree `q` exactly when that of the one-factor pair
with coefficients in `Hom_{K'}(M^*, V) ⊗ S` is. -/
theorem nontrivial_harrisUnitaryTensorCohomology_iff_hom (q : ℕ) :
    Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ q) ↔
      Nontrivial ((harrisUnitaryPair n Unit ()).tensorCohomology (harrisCoefficientHomK ρ M)
        (harrisCoefficientHomLie M hGK.2.2.2)
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
        (harrisFactorMultiplicityLie M hξ) q) :=
  ⟨fun _ => (harrisCoefficientHomCohomologyEquiv hGK hξ hirr M hM q).symm.injective.nontrivial,
    fun _ => (harrisCoefficientHomCohomologyEquiv hGK hξ hirr M hM q).injective.nontrivial⟩

end Cohomology

end Langlands.Shimura
