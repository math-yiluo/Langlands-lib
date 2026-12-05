import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter

/-!
# Smooth functions on `GG(ℚ)\GG(𝔸)` as a `(𝔤_ℂ, K_∞) × GG(𝔸_f)`-module

For the Harris similitude group `GG` of `D.rationalInvolution`, `D.rationalSmoothFunctions` is
the space of complex functions on `GG(ℝ) × GG(𝔸_f)` that are smooth in the archimedean variable
and left invariant under `GG(ℚ)`. It is stable under the right derivatives `R(x)` (`x ∈ 𝔤_ℂ`), under right
translation by `K_∞` and under right translation by `GG(𝔸_f)`, so it carries a Lie algebra action
(`rationalLie`), a representation of `K_∞` (`rationalKAction`) and a representation of `GG(𝔸_f)`
(`rationalFiniteAction`), with `k R(x) k⁻¹ = R(Ad(k) x)` and the `GG(𝔸_f)`-action commuting with
the other two. Automorphic forms are such functions (`automorphicToRational`), compatibly with
the three actions.

For a group `Z` mapping to central elements of `K_∞` with trivial adjoint action and a character
`χ` of `Z`, `rationalCharacterFunctions` is the subspace on which `Z` acts by `χ`, with the
restricted actions, and `automorphicToRationalCharacter` maps the automorphic forms of central
character `χ` into it. See `SimilitudeRationalSmoothFunctions.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### The space and its operators -/

/-- **The smooth `GG(ℚ)`-invariant functions** on `GG(ℝ) × GG(𝔸_f)`: the complex functions that
are smooth in the archimedean variable and satisfy `φ(γ p) = φ(p)` for `γ ∈ GG(ℚ)`. -/
def rationalSmoothFunctions : Submodule ℂ (D.AdelicPoints → ℂ) :=
  D.rationalInvariants.map D.smoothFunctions.subtype

theorem mem_rationalSmoothFunctions_iff (f : D.AdelicPoints → ℂ) :
    f ∈ D.rationalSmoothFunctions ↔
      ∃ hf : f ∈ D.smoothFunctions, (⟨f, hf⟩ : D.smoothFunctions) ∈ D.rationalInvariants := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ.2, hψ⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf⟩, h, rfl⟩

/-- A smooth `GG(ℚ)`-invariant function as a smooth function. -/
def rationalToSmooth : D.rationalSmoothFunctions →ₗ[ℂ] D.smoothFunctions where
  toFun φ := ⟨φ, ((D.mem_rationalSmoothFunctions_iff φ).mp φ.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rationalToSmooth_coe (φ : D.rationalSmoothFunctions) :
    ((D.rationalToSmooth φ : D.smoothFunctions) : D.AdelicPoints → ℂ) = φ :=
  rfl

theorem rationalToSmooth_mem (φ : D.rationalSmoothFunctions) :
    D.rationalToSmooth φ ∈ D.rationalInvariants :=
  ((D.mem_rationalSmoothFunctions_iff φ).mp φ.2).2

theorem rationalToSmooth_injective : Function.Injective D.rationalToSmooth :=
  fun _ _ h => Subtype.ext (congrArg (fun ψ : D.smoothFunctions => (ψ : D.AdelicPoints → ℂ)) h)

theorem coe_mem_rationalSmoothFunctions {φ : D.smoothFunctions} (hφ : φ ∈ D.rationalInvariants) :
    (φ : D.AdelicPoints → ℂ) ∈ D.rationalSmoothFunctions :=
  ⟨φ, hφ, rfl⟩

/-- An endomorphism of the smooth functions preserving left `GG(ℚ)`-invariance, restricted to
the smooth `GG(ℚ)`-invariant functions. -/
def rationalOperator (T : Module.End ℂ D.smoothFunctions)
    (hT : ∀ φ ∈ D.rationalInvariants, T φ ∈ D.rationalInvariants) :
    Module.End ℂ D.rationalSmoothFunctions where
  toFun φ := ⟨(T (D.rationalToSmooth φ) : D.AdelicPoints → ℂ),
    D.coe_mem_rationalSmoothFunctions (hT _ (D.rationalToSmooth_mem φ))⟩
  map_add' φ ψ := Subtype.ext (by
    change ((T (D.rationalToSmooth (φ + ψ)) : D.smoothFunctions) : D.AdelicPoints → ℂ) =
      ((T (D.rationalToSmooth φ) + T (D.rationalToSmooth ψ) : D.smoothFunctions) :
        D.AdelicPoints → ℂ)
    rw [map_add, map_add])
  map_smul' a φ := Subtype.ext (by
    change ((T (D.rationalToSmooth (a • φ)) : D.smoothFunctions) : D.AdelicPoints → ℂ) =
      ((a • T (D.rationalToSmooth φ) : D.smoothFunctions) : D.AdelicPoints → ℂ)
    rw [map_smul, map_smul])

@[simp] theorem rationalToSmooth_rationalOperator (T : Module.End ℂ D.smoothFunctions)
    (hT : ∀ φ ∈ D.rationalInvariants, T φ ∈ D.rationalInvariants)
    (φ : D.rationalSmoothFunctions) :
    D.rationalToSmooth (D.rationalOperator T hT φ) = T (D.rationalToSmooth φ) :=
  rfl

/-! ### The three actions -/

variable [IsScalarTower E F A]

/-- The action of `𝔤_ℂ` on the smooth `GG(ℚ)`-invariant functions as a linear map. -/
def rationalLinear : D.complexLieAlgebra →ₗ[ℂ] Module.End ℂ D.rationalSmoothFunctions where
  toFun x := D.rationalOperator (D.smoothLie C x)
    fun _ hφ => D.smoothLie_mem_rationalInvariants C x hφ
  map_add' x y := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, LinearMap.add_apply, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, LinearMap.smul_apply, map_smul,
      RingHom.id_apply]

/-- **The action of `𝔤_ℂ`** on the smooth `GG(ℚ)`-invariant functions, by the right derivatives
`R(x)`. -/
def rationalLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ D.rationalSmoothFunctions :=
  { D.rationalLinear C with
    map_lie' := by
      intro x y
      apply LinearMap.ext
      intro φ
      apply D.rationalToSmooth_injective
      have h := LinearMap.congr_fun ((D.smoothLie C).map_lie x y) (D.rationalToSmooth φ)
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply] at h ⊢
      simp only [map_sub, rationalLinear, rationalToSmooth_rationalOperator]
      exact h }

@[simp] theorem rationalToSmooth_rationalLie (x : D.complexLieAlgebra)
    (φ : D.rationalSmoothFunctions) :
    D.rationalToSmooth (D.rationalLie C x φ) = D.smoothLie C x (D.rationalToSmooth φ) :=
  rfl

/-- **The representation of `K_∞`** on the smooth `GG(ℚ)`-invariant functions, by right
translation. -/
def rationalKAction :
    Representation ℂ (D.archimedeanCentralizer C) D.rationalSmoothFunctions where
  toFun k := D.rationalOperator (D.realTranslation k)
    fun _ hφ => D.realTranslation_mem_rationalInvariants k hφ
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, OneMemClass.coe_one, _root_.map_one,
      Module.End.one_apply]
  map_mul' k k' := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, Subgroup.coe_mul, _root_.map_mul,
      Module.End.mul_apply]

@[simp] theorem rationalToSmooth_rationalKAction (k : D.archimedeanCentralizer C)
    (φ : D.rationalSmoothFunctions) :
    D.rationalToSmooth (D.rationalKAction C k φ) = D.realTranslation k (D.rationalToSmooth φ) :=
  rfl

/-- **The representation of `GG(𝔸_f)`** on the smooth `GG(ℚ)`-invariant functions, by right
translation. -/
def rationalFiniteAction :
    Representation ℂ D.rationalInvolution.FiniteAdelicPoints D.rationalSmoothFunctions where
  toFun h := D.rationalOperator (D.finiteTranslation h)
    fun _ hφ => D.finiteTranslation_mem_rationalInvariants h hφ
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, _root_.map_one, Module.End.one_apply]
  map_mul' h h' := by
    apply LinearMap.ext
    intro φ
    apply D.rationalToSmooth_injective
    simp only [rationalToSmooth_rationalOperator, _root_.map_mul, Module.End.mul_apply]

@[simp] theorem rationalToSmooth_rationalFiniteAction
    (h : D.rationalInvolution.FiniteAdelicPoints) (φ : D.rationalSmoothFunctions) :
    D.rationalToSmooth (D.rationalFiniteAction h φ) =
      D.finiteTranslation h (D.rationalToSmooth φ) :=
  rfl

/-- `k R(x) = R(Ad(k) x) k` on smooth `GG(ℚ)`-invariant functions, for `k ∈ K_∞`. -/
theorem rationalKAction_rationalLie (k : D.archimedeanCentralizer C) (x : D.complexLieAlgebra) :
    D.rationalKAction C k * D.rationalLie C x =
      D.rationalLie C (D.complexAdjoint (k : D.rationalInvolution.Points ℝ) x) *
        D.rationalKAction C k := by
  apply LinearMap.ext
  intro φ
  apply D.rationalToSmooth_injective
  simp only [Module.End.mul_apply, rationalToSmooth_rationalKAction,
    rationalToSmooth_rationalLie]
  exact LinearMap.congr_fun (D.realTranslation_smoothLie C k x) (D.rationalToSmooth φ)

/-- The `GG(𝔸_f)`-action commutes with the action of `𝔤_ℂ`. -/
theorem rationalFiniteAction_rationalLie (h : D.rationalInvolution.FiniteAdelicPoints)
    (x : D.complexLieAlgebra) :
    D.rationalFiniteAction h * D.rationalLie C x =
      D.rationalLie C x * D.rationalFiniteAction h := by
  apply LinearMap.ext
  intro φ
  apply D.rationalToSmooth_injective
  simp only [Module.End.mul_apply, rationalToSmooth_rationalFiniteAction,
    rationalToSmooth_rationalLie]
  exact LinearMap.congr_fun (D.finiteTranslation_smoothLie C h x) (D.rationalToSmooth φ)

/-- The `GG(𝔸_f)`-action commutes with the `K_∞`-action. -/
theorem rationalFiniteAction_rationalKAction (h : D.rationalInvolution.FiniteAdelicPoints)
    (k : D.archimedeanCentralizer C) :
    D.rationalFiniteAction h * D.rationalKAction C k =
      D.rationalKAction C k * D.rationalFiniteAction h := by
  apply LinearMap.ext
  intro φ
  apply D.rationalToSmooth_injective
  simp only [Module.End.mul_apply, rationalToSmooth_rationalFiniteAction,
    rationalToSmooth_rationalKAction]
  exact LinearMap.congr_fun (D.finiteTranslation_mul_realTranslation h k) (D.rationalToSmooth φ)

/-! ### Automorphic forms as smooth `GG(ℚ)`-invariant functions -/

/-- Automorphic forms are smooth `GG(ℚ)`-invariant functions. -/
theorem automorphicForms_le_rationalSmoothFunctions :
    D.automorphicForms C ≤ D.rationalSmoothFunctions := by
  rintro f ⟨ψ, hψ, rfl⟩
  exact ⟨ψ, hψ.1.1.1, rfl⟩

/-- An automorphic form as a smooth `GG(ℚ)`-invariant function. -/
def automorphicToRational : D.automorphicForms C →ₗ[ℂ] D.rationalSmoothFunctions :=
  Submodule.inclusion (D.automorphicForms_le_rationalSmoothFunctions C)

@[simp] theorem automorphicToRational_coe (φ : D.automorphicForms C) :
    (D.automorphicToRational C φ : D.AdelicPoints → ℂ) = φ :=
  rfl

theorem automorphicToRational_injective : Function.Injective (D.automorphicToRational C) :=
  Submodule.inclusion_injective _

theorem automorphicToRational_automorphicKAction (k : D.archimedeanCentralizer C)
    (φ : D.automorphicForms C) :
    D.automorphicToRational C (D.automorphicKAction C k φ) =
      D.rationalKAction C k (D.automorphicToRational C φ) :=
  rfl

theorem automorphicToRational_automorphicLie (x : D.complexLieAlgebra)
    (φ : D.automorphicForms C) :
    D.automorphicToRational C (D.automorphicLie C x φ) =
      D.rationalLie C x (D.automorphicToRational C φ) :=
  rfl

theorem automorphicToRational_automorphicFiniteAction
    (h : D.rationalInvolution.FiniteAdelicPoints) (φ : D.automorphicForms C) :
    D.automorphicToRational C (D.automorphicFiniteAction C h φ) =
      D.rationalFiniteAction h (D.automorphicToRational C φ) :=
  rfl

/-! ### Central character spaces -/

variable {Z : Type*} [Group Z] (z : Z →* D.archimedeanCentralizer C) (χ : Z →* ℂˣ)
  (hz : ∀ a k, Commute (z a) k) (had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x)

/-- The smooth `GG(ℚ)`-invariant functions on which `z` acts by `χ`. -/
abbrev rationalCharacterFunctions : Submodule ℂ D.rationalSmoothFunctions :=
  characterVectors ((D.rationalKAction C).comp z) χ

private theorem action_mul_comm {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {g k : G} (h : Commute g k) : ρ g * ρ k = ρ k * ρ g := by
  rw [← map_mul, ← map_mul, h.eq]

/-- The `K_∞`-action on the central character space. -/
abbrev rationalCharacterKAction :
    Representation ℂ (D.archimedeanCentralizer C) (D.rationalCharacterFunctions C z χ) :=
  characterVectorsGroupAction _ χ (D.rationalKAction C)
    (fun a k => action_mul_comm (D.rationalKAction C) (hz a k))

include had in
private theorem rationalCentralKAction_commute_lie (a : Z) (x : D.complexLieAlgebra) :
    D.rationalKAction C (z a) * D.rationalLie C x =
      D.rationalLie C x * D.rationalKAction C (z a) := by
  have h := D.rationalKAction_rationalLie C (z a) x
  change D.rationalKAction C (z a) * D.rationalLie C x =
    D.rationalLie C ((D.archimedeanPair C).ad (z a) x) * D.rationalKAction C (z a) at h
  rw [had] at h
  exact h

/-- The action of `𝔤_ℂ` on the central character space. -/
abbrev rationalCharacterLieAction :=
  characterVectorsLieAction ((D.rationalKAction C).comp z) χ (D.rationalLie C)
    (rationalCentralKAction_commute_lie D C z had)

/-- The `GG(𝔸_f)`-action on the central character space. -/
abbrev rationalCharacterFiniteAction :
    Representation ℂ D.rationalInvolution.FiniteAdelicPoints
      (D.rationalCharacterFunctions C z χ) :=
  characterVectorsGroupAction _ χ D.rationalFiniteAction
    (fun a h => (D.rationalFiniteAction_rationalKAction C h (z a)).symm)

local notation "ρS" => D.rationalCharacterKAction C z χ hz
local notation "πS" => D.rationalCharacterLieAction C z χ had
local notation "σS" => D.rationalCharacterFiniteAction C z χ

theorem rationalCharacterFiniteAction_commute_k
    (h : D.rationalInvolution.FiniteAdelicPoints) (k : D.archimedeanCentralizer C) :
    σS h * ρS k = ρS k * σS h := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun (D.rationalFiniteAction_rationalKAction C h k) v.1)

theorem rationalCharacterFiniteAction_commute_lie
    (h : D.rationalInvolution.FiniteAdelicPoints) (x : D.complexLieAlgebra) :
    σS h * πS x = πS x * σS h := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun (D.rationalFiniteAction_rationalLie C h x) v.1)

/-- An automorphic form of central character `χ` as a smooth `GG(ℚ)`-invariant function of
central character `χ`. -/
def automorphicToRationalCharacter :
    D.automorphicCharacterForms C z χ →ₗ[ℂ] D.rationalCharacterFunctions C z χ :=
  ((D.automorphicToRational C).comp (D.automorphicCharacterForms C z χ).subtype).codRestrict
    (D.rationalCharacterFunctions C z χ) (by
      intro φ a
      change D.rationalKAction C (z a) (D.automorphicToRational C φ.1) =
        (χ a : ℂ) • D.automorphicToRational C φ.1
      rw [← automorphicToRational_automorphicKAction]
      change D.automorphicToRational C ((D.automorphicKAction C).comp z a φ.1) = _
      rw [φ.2 a, map_smul])

@[simp] theorem automorphicToRationalCharacter_coe (φ : D.automorphicCharacterForms C z χ) :
    (D.automorphicToRationalCharacter C z χ φ : D.rationalSmoothFunctions) =
      D.automorphicToRational C φ :=
  rfl

theorem automorphicToRationalCharacter_injective :
    Function.Injective (D.automorphicToRationalCharacter C z χ) :=
  fun _ _ h => Subtype.ext (D.automorphicToRational_injective C (congrArg Subtype.val h))

/-- The inclusion of the automorphic forms of central character `χ` intertwines the
`GG(𝔸_f)`-actions. -/
theorem automorphicToRationalCharacter_finiteAction
    (h : D.rationalInvolution.FiniteAdelicPoints) (φ : D.automorphicCharacterForms C z χ) :
    D.automorphicToRationalCharacter C z χ (D.automorphicCharacterFiniteAction C z χ h φ) =
      σS h (D.automorphicToRationalCharacter C z χ φ) :=
  rfl

/-- The inclusion of the automorphic forms of central character `χ` intertwines the
`K_∞`-actions. -/
theorem automorphicToRationalCharacter_kAction (k : D.archimedeanCentralizer C)
    (φ : D.automorphicCharacterForms C z χ) :
    D.automorphicToRationalCharacter C z χ (D.automorphicCharacterKAction C z χ hz k φ) =
      ρS k (D.automorphicToRationalCharacter C z χ φ) :=
  rfl

/-- The inclusion of the automorphic forms of central character `χ` intertwines the actions
of `𝔤_ℂ`. -/
theorem automorphicToRationalCharacter_lieAction (x : D.complexLieAlgebra)
    (φ : D.automorphicCharacterForms C z χ) :
    D.automorphicToRationalCharacter C z χ (D.automorphicCharacterLieAction C z χ had x φ) =
      πS x (D.automorphicToRationalCharacter C z χ φ) :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData
