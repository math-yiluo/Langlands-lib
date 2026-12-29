import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLPairing
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorUniqueness

/-! # Transport of Hilbert GL blocks by pullback and scalar twist -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open scoped Matrix.Norms.Operator InnerProductSpace Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {F : Type} [RCLike F] {n : ℕ}

local notation "I" => matrixModel F n
local notation "K" => unitaryCompact F n
local notation "U" => Matrix.unitaryGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "G" => GeneralLinear n F

/-- A smooth surjective substitution in the group argument preserving the compact
subgroup, followed by a smooth unitary character trivial there. -/
structure BlockChange (F : Type) [RCLike F] (n : ℕ) where
  α : GeneralLinear n F →* GeneralLinear n F
  surj : Function.Surjective α
  smooth : ContMDiff (matrixModel F n) (matrixModel F n) ∞ α
  compact : ∀ {k}, k ∈ unitaryCompact F n → α k ∈ unitaryCompact F n
  χ : GeneralLinear n F →* ℂ
  smoothχ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ χ
  norm : ∀ g, ‖χ g‖ = 1
  trivial : ∀ {k}, k ∈ unitaryCompact F n → χ k = 1

namespace BlockChange

variable (D : BlockChange F n) (π : HilbertRepresentation.{0,w} (GeneralLinear n F))

/-- Realize the changed action on the given Hilbert space. -/
def change : HilbertRepresentation.{0,w} (GeneralLinear n F) where
  Space := π.Space
  action := {
    toFun := fun g => D.χ g • π.action (D.α g)
    map_one' := by simp
    map_mul' := fun g h => by rw [map_mul, map_mul, map_mul, smul_mul_smul_comm] }
  continuous_action := by
    change Continuous fun p : G × π.Space => D.χ p.1 • π.action (D.α p.1) p.2
    exact (D.smoothχ.continuous.comp continuous_fst).smul
      (π.continuous_action.comp ((D.smooth.continuous.comp continuous_fst).prodMk continuous_snd))

theorem action (g : G) (v : π.Space) :
    (D.change π).action g v = D.χ g • π.action (D.α g) v := rfl

theorem unitary (hu : π.IsUnitary) : (D.change π).IsUnitary := by
  intro g x y
  change ⟪D.χ g • π.action (D.α g) x, D.χ g • π.action (D.α g) y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hu, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, D.norm]
  simp

theorem irreducible (hi : π.IsIrreducible) : (D.change π).IsIrreducible := by
  refine ⟨hi.1, fun W hW hw => hi.2 W hW ?_⟩
  intro g v hv
  obtain ⟨h, rfl⟩ := D.surj g
  have hn : D.χ h ≠ 0 := fun e => one_ne_zero ((D.norm h).symm.trans (e ▸ norm_zero))
  exact (Submodule.smul_mem_iff (W : Submodule ℂ π.Space) hn).mp (hw h v hv)

/-- The induced substitution on compact matrices. -/
def onK (k : U) : U :=
  ⟨(D.α (Unitary.toUnits k)).val, D.compact (k := Unitary.toUnits k) k.property⟩

theorem onK_units (k : U) : Unitary.toUnits (D.onK k) = D.α (Unitary.toUnits k) :=
  Units.ext rfl

theorem smoothVector {v : π.Space} (hv : Langlands.Archimedean.IsSmoothVector I π.action v) :
    Langlands.Archimedean.IsSmoothVector I (D.change π).action v := by
  have hs : ContDiff ℝ ∞ (fun p : ℂ × π.Space => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  exact hs.contMDiff.comp (D.smoothχ.prodMk_space (hv.comp D.smooth))

theorem compactFinite {v : π.Space} (hv : v ∈ kFiniteSmoothVectors I π.action K) :
    v ∈ kFiniteSmoothVectors I (D.change π).action K := by
  obtain ⟨hs, hf⟩ := (mem_kFiniteSmoothVectors_iff I π.action K v).1 hv
  refine (mem_kFiniteSmoothVectors_iff I (D.change π).action K v).2
    ⟨D.smoothVector π hs, ?_⟩
  apply Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ (Set.range fun k : K => π.action (k : G) v))
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨D.α k, D.compact k.property⟩, ?_⟩
  change π.action (D.α k) v = D.χ k • π.action (D.α k) v
  rw [D.trivial k.property, one_smul]

private theorem exp_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : ContMDiff I 𝓘(ℝ, E) ∞ f) (X : M) :
    HasDerivAt (fun t : ℝ => f (generalLinearRealExp F n X t))
      (mfderiv I 𝓘(ℝ, E) f 1 X) 0 := by
  have hd : HasMFDerivAt I 𝓘(ℝ, E) f (generalLinearRealExp F n X 0)
      (mfderiv I 𝓘(ℝ, E) f 1) := by
    rw [generalLinearRealExp_zero]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := HasMFDerivAt.comp (f := generalLinearRealExp F n X) 0 hd
    (hasMFDerivAt_generalLinearRealExp F n X)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  apply h.hasDerivAt.congr_deriv
  change mfderiv I 𝓘(ℝ, E) f 1 ((1 : ℝ) • X) = _
  rw [one_smul]

theorem lie {v : π.Space} (hv : Langlands.Archimedean.IsSmoothVector I π.action v) (X : M) :
    lieDerivative I (D.change π).action X v =
      lieDerivative I π.action (mfderiv I I D.α 1 X) v +
        rightDerivative I X D.χ 1 • v := by
  have h := (exp_deriv D.smoothχ X).smul (exp_deriv (hv.comp D.smooth) X)
  have h' : mfderiv I 𝓘(ℝ, π.Space) (orbitMap π.action v ∘ D.α) 1 X =
      lieDerivative I π.action (mfderiv I I D.α 1 X) v := by
    rw [mfderiv_comp 1 (hv.mdifferentiableAt (by simp)) (D.smooth.mdifferentiableAt (by simp)),
      map_one]
    rfl
  apply (exp_deriv (D.smoothVector π hv) X).unique
  apply h.congr_deriv
  rw [h']
  simp [generalLinearRealExp_zero, orbitMap, Archimedean.rightDerivative]
  rw [show (fun h : G => D.χ (1 * h)) = D.χ by funext h; rw [one_mul]]
  rfl

/-- Compare the two function blocks through their actual Hilbert realizations.
The source vectors are carried to the same underlying Hilbert vectors. -/
theorem exists_map {b b' : Block F n}
    (he : IsInfinitesimallyEquivalent I π.action K b.space)
    (he' : IsInfinitesimallyEquivalent I (D.change π).action K b'.space) :
    ∃ m : b.KFinite →ₗ[ℂ] b'.KFinite, Function.Injective m ∧
      (∀ (k : U) v, b'.gkRep k (m v) = m (b.gkRep (D.onK k) v)) ∧
      ∀ (X : M) v, b'.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) (m v) =
        m (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I D.α 1 X)) v) +
          Archimedean.rightDerivative I X D.χ 1 • m v := by
  obtain ⟨T⟩ := nonempty_blockEmbedding (b := b) he
  obtain ⟨e, heK, heX⟩ := he'
  let L : b.KFinite →ₗ[ℂ] kFiniteSmoothVectors I (D.change π).action K :=
    T.toLinearMap.codRestrict _ (fun v => D.compactFinite π (T.mem v))
  have hL : Function.Injective L := fun _ _ h => T.injective (congrArg Subtype.val h)
  refine ⟨e.toLinearMap.comp L, e.injective.comp hL, ?_, ?_⟩
  · intro k v
    let k' : K := ⟨Unitary.toUnits k, k.property⟩
    obtain ⟨hk, h⟩ := heK k' (L v)
    have h1 : e ⟨(D.change π).action k'.val (L v), hk⟩ = b'.gkRep k (e (L v)) :=
      Subtype.ext h
    change b'.gkRep k (e (L v)) = e (L (b.gkRep (D.onK k) v))
    rw [← h1]
    apply congrArg e
    apply Subtype.ext
    change D.χ k'.val • π.action (D.α k'.val) (T.toLinearMap v) =
      T.toLinearMap (b.gkRep (D.onK k) v)
    rw [D.trivial k'.property, one_smul, T.mapK, D.onK_units]
  · intro X v
    obtain ⟨hx, h⟩ := heX X (L v)
    have h1 : e ⟨lieDerivative I (D.change π).action X (L v), hx⟩ =
        b'.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) (e (L v)) := by
      exact Subtype.ext (h.trans (kFiniteLie_one_tmul_apply_coe _ b'.smooth
        (fun k _ f hf => b'.translate k f hf) b'.derivative X (e (L v))).symm)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← h1, ← map_smul, ← map_add]
    apply congrArg e
    rw [map_add, map_smul]
    apply Subtype.ext
    change lieDerivative I (D.change π).action X (T.toLinearMap v) =
      T.toLinearMap (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I D.α 1 X)) v) +
        Archimedean.rightDerivative I X D.χ 1 • T.toLinearMap v
    rw [T.mapLie]
    exact D.lie π ((mem_kFiniteSmoothVectors_iff I π.action K _).1 (T.mem v)).1 X

end BlockChange
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
