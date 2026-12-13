import Langlands.RingTheory.CountableResolvent
import Langlands.RingTheory.CocentreTraceDetection
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Simple modules for countable-dimensional algebras with a Capelli identity -/

noncomputable section

namespace Langlands

open Cardinal Function Module Finset TwistedCocentre

/-- The alternating product with `n` slots vanishes for all inputs and multipliers. -/
def HasCapelliIdentity (K A : Type*) [Field K] [Ring A] [Algebra K A] (n : ℕ) : Prop :=
  ∀ l r x : Fin n → A, capelli K l r x = 0

variable {K A B V : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {n d : ℕ}

theorem HasCapelliIdentity.of_surjective (h : HasCapelliIdentity K A n)
    (φ : A →ₐ[K] B) (hφ : Surjective φ) : HasCapelliIdentity K B n := by
  choose v hv using hφ
  have hcomp (z : Fin n → B) : φ ∘ v ∘ z = z := funext fun _ => hv _
  intro l r x
  have he := congrArg φ (h (v ∘ l) (v ∘ r) (v ∘ x))
  rwa [map_capelli, hcomp, hcomp, hcomp, map_zero] at he

variable [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [IsSimpleModule A V] [IsAlgClosed K] [Uncountable K]

/-- Interpolate arbitrary values on an independent tuple in a countable-dimensional
simple module. -/
theorem simple_interpolate_of_countable (hd : Module.rank K V ≤ ℵ₀)
    {v : Fin n → V} (hv : LinearIndependent K v) (w : Fin n → V) :
    ∃ a : A, ∀ i, a • v i = w i := by
  classical
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span hv).constr K w)
  let g : Module.End (Module.End A V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a z
        obtain ⟨c, rfl⟩ := endomorphism_scalar_of_countable hd a
        change f (c • z) = c • f z
        exact f.map_smul c z }
  obtain ⟨a, ha⟩ := jacobson_density g (Finset.univ.image v)
  refine ⟨a, fun i => ?_⟩
  refine (ha (v i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm.trans ?_
  have he := DFunLike.congr_fun hf (Basis.span hv i)
  rw [Basis.constr_basis, LinearMap.comp_apply, Basis.span_apply] at he
  exact he

omit [IsSimpleModule A V] in
private theorem tuple_prod_smul (u : V) (a : Fin n → A) (p : Fin n → Prop)
    [DecidablePred p] (h : ∀ i, a i • u = if p i then u else 0) :
    (List.ofFn a).prod • u = if ∀ i, p i then u else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_smul,
      ih (fun i => a i.succ) (fun i => p i.succ) (fun i => h i.succ)]
    by_cases hp : ∀ i : Fin n, p i.succ <;> simp [hp, h, Fin.forall_fin_succ]

/-- A tuple of `d+1` independent vectors would let the identity term in a
Capelli polynomial survive on the first vector while every other term kills it. -/
theorem HasCapelliIdentity.rank_lt (h : HasCapelliIdentity K A (d+1))
    (hd : Module.rank K V ≤ ℵ₀) : Module.rank K V < ↑(d+1 : ℕ) := by
  classical
  by_contra! hle
  obtain ⟨s, hs, hs'⟩ := le_rank_iff_exists_linearIndependent_finset.mp hle
  let e : ↥(s : Set V) ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hs)
  let v : Fin (d+1) → V := fun i => e.symm i
  have hv : LinearIndependent K v := hs'.comp _ e.symm.injective
  let u := v 0
  choose x hx using fun i => simple_interpolate_of_countable (A := A) hd hv (fun _ => v i)
  choose l hl using fun i => simple_interpolate_of_countable (A := A) hd hv
    (fun j => if i = j then u else 0)
  have he (σ : Equiv.Perm (Fin (d+1))) :
      (List.ofFn fun i => l i * x (σ i) * 1).prod • u = if σ = 1 then u else 0 := by
    have hi : (∀ i, i = σ i) ↔ σ = 1 :=
      ⟨fun hσ => Equiv.ext fun i => (hσ i).symm, by rintro rfl; exact fun _ => rfl⟩
    simp only [← hi]
    apply tuple_prod_smul u _ (fun i => i = σ i)
    intro i
    rw [mul_one, mul_smul, show x (σ i) • u = v (σ i) from hx _ 0, hl]
  have heq := congrArg (fun a : A => a • u) (h l (fun _ => 1) x)
  simp only [capelli_apply, sum_smul, smul_assoc, he, zero_smul] at heq
  exact hv.ne_zero 0 (by simpa [u] using heq)

/-- Each simple module of countable dimension is killed by the bounded matrix kernel. -/
theorem HasCapelliIdentity.smul_eq_zero (h : HasCapelliIdentity K A (d+1))
    (hd : Module.rank K V ≤ ℵ₀) {a : A} (ha : a ∈ boundedMatrixKernel K A d)
    (v : V) : a • v = 0 := by
  have hr := h.rank_lt hd
  have : Module.Finite K V := rank_lt_aleph0_iff.mp (hr.trans natCast_lt_aleph0)
  rw [← finrank_eq_rank] at hr
  have hm : finrank K V ≤ d := Nat.le_of_lt_succ (by exact_mod_cast hr)
  let b := finBasis K V
  let e := LinearMap.toMatrixAlgEquiv b
  let ρ : A →ₐ[K] Module.End K V := Algebra.lsmul K K V
  have hρ : Surjective ρ := by
    intro f
    obtain ⟨x, hx⟩ := simple_interpolate_of_countable (A := A) hd b.linearIndependent (f ∘ b)
    exact ⟨x, b.ext hx⟩
  have he : e (ρ a) = 0 := ha _ hm (e.toAlgHom.comp ρ) (e.surjective.comp hρ)
  have hz : ρ a = 0 := e.injective (he.trans (map_zero e).symm)
  exact DFunLike.congr_fun hz v

theorem HasCapelliIdentity.kernel_le_jacobson (h : HasCapelliIdentity K A (d+1))
    (hd : Module.rank K A ≤ ℵ₀) : boundedMatrixKernel K A d ≤ Ring.jacobson A := by
  intro a ha
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  have : IsSimpleModule A (A ⧸ I) := isSimpleModule_iff_isCoatom.mpr (show Ideal.IsMaximal I from hI).out
  have hr := (LinearMap.rank_le_of_surjective (I.mkQ.restrictScalars K) I.mkQ_surjective).trans hd
  have he := h.smul_eq_zero hr ha (I.mkQ 1)
  rw [← map_smul, smul_eq_mul, mul_one] at he
  exact (Submodule.Quotient.mk_eq_zero I).mp he

/-- For a countable-dimensional algebra satisfying a Capelli identity over an
uncountable algebraically closed field, traces of bounded-size matrix quotients
detect the ordinary cocentre up to Frobenius powers in large characteristic. -/
theorem HasCapelliIdentity.exists_pow_mk_eq_zero {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : HasCapelliIdentity K A (d+1)) (hd : Module.rank K A ≤ ℵ₀) (hp : d < p)
    (a : A) (ha : ∀ m ≤ d, ∀ φ : A →ₐ[K] Matrix (Fin m) (Fin m) K,
      Surjective φ → (φ a).trace = 0) : ∃ n : ℕ, TwistedCocentre.mk id (a ^ p ^ n) = 0 := by
  refine exists_pow_mk_eq_zero_of_trace_eq_zero hp ?_ a ha
  intro I _ _ z hz
  let q := Ideal.Quotient.mkₐ K I
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have hr := (LinearMap.rank_le_of_surjective q.toLinearMap hq).trans hd
  exact isNilpotent_of_mem_jacobson hr ((h.of_surjective q hq).kernel_le_jacobson hr hz)

end Langlands
