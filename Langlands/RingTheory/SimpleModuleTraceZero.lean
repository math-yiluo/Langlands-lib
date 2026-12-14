import Langlands.LocalFactor.BrauerKernel.Trace
import Mathlib.RingTheory.FiniteLength

/-! # Matrix tests from simple modules -/

namespace Langlands

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The element acts with zero trace on every finite-dimensional simple module
in the indicated universe. -/
def SimpleModuleTraceZero (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A] (a : A) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [Module.Finite k V] [IsSimpleModule A V],
    LinearMap.trace k V (DistribSMul.toLinearMap k V a) = 0

variable {a : A}

theorem SimpleModuleTraceZero.trace_eq_zero (h : SimpleModuleTraceZero k a)
    (V : Type) [AddCommGroup V] [Module A V] [kv : Module k V] [IsScalarTower k A V]
    [Module.Finite k V] : LinearMap.trace k V (DistribSMul.toLinearMap k V a) = 0 := by
  have hl : IsFiniteLength A V := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
  revert kv
  induction hl with
  | @of_subsingleton M _ _ _ =>
    intro _ _ _
    rw [Subsingleton.elim (DistribSMul.toLinearMap k M a) 0, map_zero]
  | @of_simple_quotient M _ _ N _ _ ih =>
    intro _ _ _
    let T := DistribSMul.toLinearMap k M a
    have ht : N.restrictScalars k ≤ (N.restrictScalars k).comap T := fun _ hx => N.smul_mem a hx
    rw [LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ _ T ht]
    have : Module.Finite k N := inferInstanceAs (Module.Finite k (N.restrictScalars k))
    have : Module.Finite k (M ⧸ N) := inferInstanceAs (Module.Finite k (M ⧸ N.restrictScalars k))
    have hn : LinearMap.trace k N (DistribSMul.toLinearMap k N a) = 0 := ih
    exact (congrArg₂ (· + ·) hn (h (M ⧸ N))).trans (add_zero _)

variable {K : Type} [Field K] [Algebra K A]

theorem SimpleModuleTraceZero.matrix_trace (h : SimpleModuleTraceZero K a)
    {n : ℕ} (φ : A →ₐ[K] Matrix (Fin n) (Fin n) K) : (φ a).trace = 0 := by
  let V := Fin n → K
  let ρ : A →ₐ[K] Module.End K V := Matrix.toLinAlgEquiv'.toAlgHom.comp φ
  let : Module A V := Module.compHom V ρ.toRingHom
  have : IsScalarTower K A V := ⟨fun c b v => by
    change ρ (c • b) v = c • ρ b v
    rw [map_smul, LinearMap.smul_apply]⟩
  rw [← Matrix.trace_toLin'_eq]
  exact h.trace_eq_zero V

open Module Cardinal

/-- A common rank bound for simple modules with compatible scalar action. -/
def SimpleModuleRankBound (k : Type*) [Field k] (A : Type) [Ring A] [Algebra k A] (d : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [IsSimpleModule A V], Module.rank k V ≤ d

/-- Testing matrices up to the rank bound detects elements modulo the Jacobson radical. -/
theorem SimpleModuleRankBound.mem_jacobson {B : Type} [Ring B] [Algebra k B]
    {d : ℕ} (h : SimpleModuleRankBound k B d) {b : B}
    (hb : ∀ m ≤ d, ∀ φ : B →ₐ[k] Matrix (Fin m) (Fin m) k, φ b = 0) :
    b ∈ Ring.jacobson B := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  have : IsSimpleModule B (B ⧸ I) :=
    isSimpleModule_iff_isCoatom.mpr (show Ideal.IsMaximal I from hI).out
  have hr := h (B ⧸ I)
  have : Module.Finite k (B ⧸ I) := rank_lt_aleph0_iff.mp (hr.trans_lt natCast_lt_aleph0)
  rw [← finrank_eq_rank] at hr
  have hm : finrank k (B ⧸ I) ≤ d := by exact_mod_cast hr
  let e := LinearMap.toMatrixAlgEquiv (finBasis k (B ⧸ I))
  let ρ : B →ₐ[k] Module.End k (B ⧸ I) := Algebra.lsmul k k _
  have he : e (ρ b) = 0 := hb _ hm (e.toAlgHom.comp ρ)
  have hz : ρ b = 0 := e.injective (he.trans (map_zero e).symm)
  have hv : b • I.mkQ 1 = 0 := DFunLike.congr_fun hz (I.mkQ 1)
  rw [← map_smul, smul_eq_mul, mul_one] at hv
  exact (Submodule.Quotient.mk_eq_zero I).mp hv

end Langlands
