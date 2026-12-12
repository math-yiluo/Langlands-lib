import Langlands.Representation.Archimedean.ComplexGenericLargeReduction
import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.FiniteVectors
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.TwistedConjugacyInKProof
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignGroup
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The `(𝔤𝔩_n(ℂ), U(n))`-module of a unitary representation of `GL_n(ℂ)`

For a unitary irreducible representation `P : ComplexGroupRepresentation n`, the `U(n)`-finite
vectors carry the action `kRep P` of `U(n)` and the action `gkLie P` of
`ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)` with `gkLie P (z ⊗ X) = z • P.lie (X, X̄)`. They form a
`(𝔤𝔩_n(ℂ), U(n))`-module (`isComplexGKModule`), and `P.lie (X, X̄)` is skew-Hermitian.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct Matrix InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The real reductive group -/

variable (n) in
/-- `GL_n(ℂ)` as the unit group of `Unit → M_n(ℂ)`, a linear real reductive group with the
conjugate transpose as positive involution. -/
def complexMatrixGroup : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n) where
  dagger := piConjTranspose n Unit
  dagger_isPositive := piConjTranspose_isPositive n Unit
  toUnits := MonoidHom.id _
  isEmbedding := Topology.IsEmbedding.id
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr ⟨u.1, rfl⟩
  dagger_mem_range g := ⟨(piConjTranspose n Unit).units g, rfl⟩

theorem complexMatrixGroup_toUnits (g : ComplexGroup n) : (complexMatrixGroup n).toUnits g = g :=
  rfl

theorem complexMatrixGroup_dagger (a : MatrixAlgebra n) :
    (complexMatrixGroup n).dagger a = compactInvolution n a := by
  rw [compactInvolution_apply_eq_star]
  rfl

/-! ## The complexified Lie algebra -/

variable (n) in
/-- `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` indexed by `Fin 2` and by `Bool`: the factor `0` is `false` and the
factor `1` is `true`. -/
def pairEquiv : (Fin 2 → Matrix (Fin n) (Fin n) ℂ) ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool where
  toFun Y := HarrisUnitaryLieAlgebra.mk fun b => Y (if b then 1 else 0)
  invFun X := ![X.matrices false, X.matrices true]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {Y Y'} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    rw [HarrisUnitaryLieAlgebra.matrices_lie]
    rfl
  left_inv Y := by
    funext i
    fin_cases i <;> rfl
  right_inv X := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    cases b <;> rfl

variable (n) in
/-- The isomorphism `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ) ≃ 𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, `z ⊗ X ↦ z • (X, X̄)`. -/
def lieEquiv : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool :=
  ComplexGenericLarge.tensorLieEquiv.trans (pairEquiv n)

theorem lieEquiv_tmul (z : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    lieEquiv n (z ⊗ₜ[ℝ] X) = z • complexification (fun _ : Unit => X) := by
  change pairEquiv n (ComplexGenericLarge.tensorEquiv (z ⊗ₜ[ℝ] X)) = _
  rw [ComplexGenericLarge.tensorEquiv_tmul]
  apply HarrisUnitaryLieAlgebra.ext
  funext b
  cases b
  · rfl
  · change z • ComplexGenericLarge.conjMat X = z • X.map (starRingEnd ℂ)
    rfl

/-! ## `U(n)` inside `GL_n(ℂ)` -/

/-- A unitary matrix as a point of `GL_n(ℂ)`. -/
def unitaryUnit : Matrix.unitaryGroup (Fin n) ℂ →* ComplexGroup n where
  toFun k :=
    ⟨fun _ => (k : Matrix (Fin n) (Fin n) ℂ), fun _ => star (k : Matrix (Fin n) (Fin n) ℂ),
      funext fun _ => Matrix.mem_unitaryGroup_iff.mp k.2,
      funext fun _ => Matrix.mem_unitaryGroup_iff'.mp k.2⟩
  map_one' := Units.ext (funext fun _ => rfl)
  map_mul' _ _ := Units.ext (funext fun _ => rfl)

@[simp] theorem matrixOf_unitaryUnit (k : Matrix.unitaryGroup (Fin n) ℂ) :
    matrixOf (unitaryUnit k) = (k : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

theorem unitaryUnit_mem (k : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryUnit k ∈ (compactInvolution n).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff, compactInvolution_apply_eq_star]
  funext _
  exact Matrix.mem_unitaryGroup_iff.mp k.2

theorem continuous_unitaryUnit : Continuous (unitaryUnit (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun _ => continuous_subtype_val, continuous_pi fun _ => ?_⟩
  exact continuous_star.comp continuous_subtype_val

/-- `unitaryUnit` with values in the compact unitary group. -/
def toCompact : Matrix.unitaryGroup (Fin n) ℂ →* (compactInvolution n).unitary :=
  unitaryUnit.codRestrict _ unitaryUnit_mem

theorem toCompact_surjective : Function.Surjective (toCompact (n := n)) := by
  intro u
  have hu := ((compactInvolution n).mem_unitary_iff (u : ComplexGroup n)).mp u.2
  change ((u : ComplexGroup n) : MatrixAlgebra n) * compactInvolution n (u : ComplexGroup n) = 1
    at hu
  rw [compactInvolution_apply_eq_star] at hu
  have hk : matrixOf (u : ComplexGroup n) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (congrFun hu ())
  refine ⟨⟨_, hk⟩, Subtype.ext (Units.ext (funext fun _ => rfl))⟩

/-! ## The `(𝔤𝔩_n(ℂ), U(n))`-module -/

variable (P : ComplexGroupRepresentation n)

/-- The action of `U(n)` on the `U(n)`-finite vectors of `P`. -/
def kRep : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ)
    (complexFinite n P.action).toSubmodule :=
  (complexFinite n P.action).toRepresentation.comp toCompact

theorem kRep_apply_coe (k : Matrix.unitaryGroup (Fin n) ℂ)
    (x : (complexFinite n P.action).toSubmodule) :
    (kRep P k x : P.Space) = P.action (unitaryUnit k) x :=
  rfl

/-- The action of `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)` on the `U(n)`-finite vectors of `P`. -/
def gkLie : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆
    Module.End ℂ (complexFinite n P.action).toSubmodule :=
  P.lie.comp (lieEquiv n).toLieHom

theorem gkLie_tmul (z : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    gkLie P (z ⊗ₜ[ℝ] X) = z • P.lie (complexification (fun _ : Unit => X)) := by
  change P.lie (lieEquiv n (z ⊗ₜ[ℝ] X)) = _
  rw [lieEquiv_tmul, map_smul]

/-! ## Linear forms on finite-dimensional subspaces -/

section Functional

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {F : Submodule ℂ H}

omit P in
/-- On a finite-dimensional subspace `T` of `F ≤ H`, every linear form on `F` is the
restriction of a continuous linear form on `H` (Hahn–Banach). -/
theorem exists_clm_eqOn (T : Submodule ℂ F) [FiniteDimensional ℂ T] (ℓ : F →ₗ[ℂ] ℂ) :
    ∃ L : H →L[ℂ] ℂ, ∀ x ∈ T, L (x : H) = ℓ x := by
  let S : Submodule ℂ H := T.map F.subtype
  let e : T ≃ₗ[ℂ] S := Submodule.equivMapOfInjective F.subtype Subtype.val_injective T
  have : FiniteDimensional ℂ S := LinearEquiv.finiteDimensional e
  let ℓS : S →ₗ[ℂ] ℂ := (ℓ ∘ₗ T.subtype) ∘ₗ e.symm.toLinearMap
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq S (LinearMap.toContinuousLinearMap ℓS)
  refine ⟨L, fun x hx => ?_⟩
  have h := hL (e ⟨x, hx⟩)
  have he : ((e ⟨x, hx⟩ : S) : H) = (x : H) := rfl
  rw [he] at h
  rw [h]
  change ℓ (T.subtype (e.symm (e ⟨x, hx⟩))) = ℓ x
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit P in
/-- The derivative of a curve in a finite-dimensional subspace lies in it. -/
theorem mem_of_hasDerivAt (T : Submodule ℂ F) [FiniteDimensional ℂ T] {f : ℝ → F}
    (hf : ∀ t, f t ∈ T) {y : F} (hd : HasDerivAt (fun t => (f t : H)) (y : H) 0) : y ∈ T := by
  let S : Submodule ℂ H := T.map F.subtype
  let e : T ≃ₗ[ℂ] S := Submodule.equivMapOfInjective F.subtype Subtype.val_injective T
  have : FiniteDimensional ℂ S := LinearEquiv.finiteDimensional e
  have hS : IsClosed (S : Set H) := S.closed_of_finiteDimensional
  have hmem : (y : H) ∈ S := hS.mem_of_tendsto hd.tendsto_slope_zero
    (Filter.Eventually.of_forall fun t => S.smul_mem _
      (S.sub_mem (Submodule.mem_map_of_mem (hf _)) (Submodule.mem_map_of_mem (hf _))))
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hmem
  rwa [show y = x from Subtype.ext hxy.symm]

omit P in
/-- A linear form applied to a curve in a finite-dimensional subspace, differentiable in `H`. -/
theorem hasDerivAt_linear (T : Submodule ℂ F) [FiniteDimensional ℂ T] {f : ℝ → F}
    (hf : ∀ t, f t ∈ T) {y : F} (hd : HasDerivAt (fun t => (f t : H)) (y : H) 0)
    (ℓ : F →ₗ[ℂ] ℂ) : HasDerivAt (fun t => ℓ (f t)) (ℓ y) 0 := by
  obtain ⟨L, hL⟩ := exists_clm_eqOn T ℓ
  have hy := mem_of_hasDerivAt T hf hd
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hfun : (fun t => ℓ (f t)) = fun t => L (f t : H) := funext fun t => (hL _ (hf t)).symm
  rw [hfun, ← hL y hy]
  exact h

omit P in
/-- A linear form applied to a continuous map into a finite-dimensional subspace. -/
theorem continuous_linear {X : Type*} [TopologicalSpace X] (T : Submodule ℂ F)
    [FiniteDimensional ℂ T] {f : X → F} (hf : ∀ x, f x ∈ T)
    (hc : Continuous fun x => (f x : H)) (ℓ : F →ₗ[ℂ] ℂ) : Continuous fun x => ℓ (f x) := by
  obtain ⟨L, hL⟩ := exists_clm_eqOn T ℓ
  have hfun : (fun x => ℓ (f x)) = fun x => L (f x : H) := funext fun x => (hL _ (hf x)).symm
  rw [hfun]
  exact L.continuous.comp hc

end Functional

/-! ## Tangent curves -/

omit P in
/-- Conjugating a tangent curve by `g` conjugates its tangent vector. -/
theorem isComplexTangent_conj {c : ℝ → ComplexGroup n} {X : MatrixAlgebra n}
    (hc : IsComplexTangent c X) (g : ComplexGroup n) :
    IsComplexTangent (fun t => g * c t * g⁻¹)
      (fun _ => matrixOf g * X () * matrixOf g⁻¹) := by
  refine ⟨by show g * c 0 * g⁻¹ = 1; rw [hc.1, mul_one, mul_inv_cancel], fun a b => ?_⟩
  have hfun : (fun t => matrixOf (g * c t * g⁻¹) a b) = fun t =>
      ∑ j, (∑ i, matrixOf g a i * matrixOf (c t) i j) * matrixOf g⁻¹ j b := by
    funext t
    change (matrixOf g * matrixOf (c t) * matrixOf g⁻¹) a b = _
    simp only [Matrix.mul_apply]
  have hval : (matrixOf g * X () * matrixOf g⁻¹) a b =
      ∑ j, (∑ i, matrixOf g a i * X () i j) * matrixOf g⁻¹ j b := by
    simp only [Matrix.mul_apply]
  change HasDerivAt (fun t => matrixOf (g * c t * g⁻¹) a b)
    ((matrixOf g * X () * matrixOf g⁻¹) a b) 0
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun j _ =>
    (HasDerivAt.fun_sum fun i _ => (hc.2 i j).const_mul _).mul_const _

omit P in
/-- Every `X` is the tangent vector of a curve through `1`. -/
theorem exists_isComplexTangent (X : MatrixAlgebra n) :
    ∃ c : ℝ → ComplexGroup n, IsComplexTangent c X :=
  ⟨_, UnitaryEulerPoincare.isComplexTangent_expG ⟨X, Submodule.mem_top⟩⟩

/-! ## The `(𝔤𝔩_n(ℂ), U(n))`-module conditions -/

theorem isFiniteVector_kRep (v : (complexFinite n P.action).toSubmodule) :
    FiniteVectors.IsFiniteVector (kRep P) v := by
  have h1 : FiniteVectors.orbitSpan (kRep P) v =
      FiniteVectors.orbitSpan (complexFinite n P.action).toRepresentation v := by
    unfold FiniteVectors.orbitSpan
    congr 1
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨toCompact k, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨k, rfl⟩ := toCompact_surjective u
      exact ⟨k, rfl⟩
  have h2 := (FiniteVectors.isFiniteVector_map_iff (FiniteVectors.inclusion _)
    (FiniteVectors.inclusion_injective _) v).mp v.2
  change Module.Finite ℂ (FiniteVectors.orbitSpan (kRep P) v)
  rw [h1]
  exact h2

theorem continuous_kRep_coe (v : (complexFinite n P.action).toSubmodule) :
    Continuous fun k => (kRep P k v : P.Space) :=
  P.continuous_action.comp (continuous_unitaryUnit.prodMk continuous_const)

theorem hasDerivAt_kRep (γ : ℝ → Matrix.unitaryGroup (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (h0 : γ 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => (γ t : Matrix (Fin n) (Fin n) ℂ) i j) (X i j) 0)
    (v : (complexFinite n P.action).toSubmodule) :
    HasDerivAt (fun t => (kRep P (γ t) v : P.Space))
      (P.lie (complexification (fun _ : Unit => X)) v : P.Space) 0 :=
  P.differentiates (fun t => unitaryUnit (γ t)) (fun _ => X)
    ⟨by show unitaryUnit (γ 0) = 1; rw [h0, map_one], fun a b => hd a b⟩ v

/-- **The `U(n)`-finite vectors of `P` form a `(𝔤𝔩_n(ℂ), U(n))`-module.** -/
theorem isComplexGKModule : IsComplexGKModule n (kRep P) (gkLie P) := by
  refine ⟨isFiniteVector_kRep P, fun v ℓ => ?_, fun γ X h0 hd v ℓ => ?_, fun k X v => ?_⟩
  · have : FiniteDimensional ℂ (FiniteVectors.orbitSpan (kRep P) v) := isFiniteVector_kRep P v
    exact continuous_linear (FiniteVectors.orbitSpan (kRep P) v)
      (fun k => FiniteVectors.action_mem_orbitSpan _ k v) (continuous_kRep_coe P v) ℓ
  · have : FiniteDimensional ℂ (FiniteVectors.orbitSpan (kRep P) v) := isFiniteVector_kRep P v
    rw [gkLie_tmul, one_smul]
    exact hasDerivAt_linear _ (fun t => FiniteVectors.action_mem_orbitSpan _ (γ t) v)
      (hasDerivAt_kRep P γ X h0 hd v) ℓ
  · apply Subtype.ext
    rw [kRep_apply_coe, gkLie_tmul, one_smul, gkLie_tmul, one_smul]
    obtain ⟨c, hc⟩ := exists_isComplexTangent (fun _ : Unit => X)
    have h1 := P.differentiates c _ hc v
    have h2 := ((P.action (unitaryUnit k)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
    have h3 := P.differentiates _ _ (isComplexTangent_conj hc (unitaryUnit k)) (kRep P k v)
    have hfun : (⇑((P.action (unitaryUnit k)).restrictScalars ℝ) ∘
        fun t => (P.action (c t) (v : P.Space))) =
        fun t => P.action (unitaryUnit k * c t * (unitaryUnit k)⁻¹) (kRep P k v : P.Space) := by
      funext t
      change P.action (unitaryUnit k) (P.action (c t) (v : P.Space)) =
        P.action (unitaryUnit k * c t * (unitaryUnit k)⁻¹) (P.action (unitaryUnit k) (v : P.Space))
      have e1 : P.action (unitaryUnit k * c t * (unitaryUnit k)⁻¹)
          (P.action (unitaryUnit k) (v : P.Space)) =
          P.action (unitaryUnit k * c t * (unitaryUnit k)⁻¹ * unitaryUnit k) (v : P.Space) := by
        rw [map_mul P.action _ (unitaryUnit k)]
        rfl
      rw [e1, inv_mul_cancel_right, map_mul]
      rfl
    rw [hfun] at h2
    exact h2.unique h3

/-- **Skewness.** `P.lie (X, X̄)` is skew-Hermitian on the `U(n)`-finite vectors. -/
theorem inner_lie_complexification (X : MatrixAlgebra n)
    (v w : (complexFinite n P.action).toSubmodule) :
    ⟪P.lie (complexification X) v, w⟫_ℂ = -⟪v, P.lie (complexification X) w⟫_ℂ := by
  obtain ⟨c, hc⟩ := exists_isComplexTangent X
  have hv := P.differentiates c X hc v
  have hw := P.differentiates c X hc w
  have hprod := hv.inner ℂ hw
  have hconst : (fun t => ⟪P.action (c t) (v : P.Space), P.action (c t) (w : P.Space)⟫_ℂ) =
      fun _ => ⟪(v : P.Space), (w : P.Space)⟫_ℂ := funext fun t => P.unitary _ _ _
  rw [hconst] at hprod
  have h0 := hprod.unique (hasDerivAt_const (0 : ℝ) _)
  rw [hc.1, map_one] at h0
  change ⟪(v : P.Space), _⟫_ℂ + ⟪_, (w : P.Space)⟫_ℂ = 0 at h0
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
  exact h0

end Langlands.RealReductive.ComplexGroupGK
