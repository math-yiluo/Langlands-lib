import Langlands.Algebra.NilpotentArtinReesStatement
import Langlands.Algebra.EnvelopingNoetherian
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.Coeff

/-! # The Artin–Rees property for a nilpotent Lie algebra

`nilpotentArtinRees` proves `NilpotentArtinReesStatement` by Wallach's Rees-module argument
(Wallach 1988, §0.6.3–0.6.4, printed pp. 14–15), realized inside the current algebra
`k[X] ⊗ L` and its module `k[X] ⊗ M`. -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open Polynomial TensorProduct

universe u v w

section Noetherian

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- A Lie submodule is stable under the action of the universal enveloping algebra. -/
theorem lift_toEnd_mem (N : LieSubmodule k L M) (a : UniversalEnvelopingAlgebra k L) {m : M}
    (hm : m ∈ N) : UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L M) a m ∈ N := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom k L) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs a
  induction t using TensorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact N.smul_mem r hm
  | ι x =>
    have hx : UniversalEnvelopingAlgebra.mkAlgHom k L (TensorAlgebra.ι k x) =
        UniversalEnvelopingAlgebra.ι k x := rfl
    rw [hx, UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply]
    exact N.lie_mem hm
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha (hb hm)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact N.add_mem (ha hm) (hb hm)

variable [FiniteDimensional k L]

/-- An increasing sequence of Lie submodules inside the Lie span of a finite set stabilizes:
the span is finitely generated over the Noetherian ring `U(L)`. -/
theorem exists_stabilizes_of_le_lieSpan (S : Finset M) (f : ℕ →o LieSubmodule k L M)
    (hf : ∀ p, f p ≤ LieSubmodule.lieSpan k L (S : Set M)) :
    ∃ p, ∀ q, p ≤ q → f p = f q := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra k L) := envelopingNoetherian k L
  let _ : Module (UniversalEnvelopingAlgebra k L) M :=
    Module.compHom M (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L M)).toRingHom
  have hsmul (a : UniversalEnvelopingAlgebra k L) (m : M) :
      a • m = UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L M) a m := rfl
  let φ : LieSubmodule k L M → Submodule (UniversalEnvelopingAlgebra k L) M := fun N =>
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a m hm => by
        rw [hsmul]
        exact lift_toEnd_mem N a hm }
  let K := Submodule.span (UniversalEnvelopingAlgebra k L) (S : Set M)
  have hK : K.FG := ⟨S, rfl⟩
  have : IsNoetherian (UniversalEnvelopingAlgebra k L) K := isNoetherian_of_fg_of_noetherian K hK
  let KL : LieSubmodule k L M :=
    { carrier := K
      add_mem' := K.add_mem
      zero_mem' := K.zero_mem
      smul_mem' := fun c m hm => by
        have h := K.smul_mem (algebraMap k (UniversalEnvelopingAlgebra k L) c) hm
        rwa [hsmul, AlgHom.commutes, Module.algebraMap_end_apply] at h
      lie_mem := fun {x m} hm => by
        have h := K.smul_mem (UniversalEnvelopingAlgebra.ι k x) hm
        rwa [hsmul, UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply] at h }
  have hle (p : ℕ) : f p ≤ KL :=
    (hf p).trans (LieSubmodule.lieSpan_le.mpr Submodule.subset_span)
  let g : ℕ →o Submodule (UniversalEnvelopingAlgebra k L) K :=
    ⟨fun p => (φ (f p)).comap K.subtype, fun p q hpq m hm => f.monotone hpq hm⟩
  obtain ⟨p, hp⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  refine ⟨p, fun q hpq => le_antisymm (f.monotone hpq) fun m hm => ?_⟩
  have hmK : m ∈ K := hle q hm
  have hmg : (⟨m, hmK⟩ : K) ∈ g q := hm
  rw [← hp q hpq] at hmg
  exact hmg

end Noetherian

section Rees

variable (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L]
  (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- The current module `k[X] ⊗ M` is a Lie module over the current algebra `k[X] ⊗ L` for the
scalars `k`. -/
instance currentLieModule : LieModule k (k[X] ⊗[k] L) (k[X] ⊗[k] M) where
  smul_lie t x m := by
    rw [← algebraMap_smul (k[X]) t x, smul_lie, algebraMap_smul]
  lie_smul t x m := by
    rw [← algebraMap_smul (k[X]) t m, lie_smul, algebraMap_smul]

/-- The coefficient of `X ^ c` in an element of `k[X] ⊗ M`. -/
def currentCoeff (c : ℕ) : k[X] ⊗[k] M →ₗ[k] M :=
  TensorProduct.lid k M ∘ₗ TensorProduct.map (Polynomial.lcoeff k c) LinearMap.id

variable {k L M}

theorem currentCoeff_tmul (c : ℕ) (f : k[X]) (m : M) :
    currentCoeff k M c (f ⊗ₜ m) = f.coeff c • m := by
  simp [currentCoeff]

theorem currentCoeff_lie_one (c : ℕ) (x : L) (z : k[X] ⊗[k] M) :
    currentCoeff k M c ⁅(1 : k[X]) ⊗ₜ[k] x, z⁆ = ⁅x, currentCoeff k M c z⁆ := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, currentCoeff_tmul, currentCoeff_tmul,
      lie_smul]
  | add z z' hz hz' =>
    rw [lie_add ((1 : k[X]) ⊗ₜ[k] x) z z', map_add, map_add, hz, hz', lie_add]

theorem currentCoeff_lie_X_succ (c : ℕ) (x : L) (z : k[X] ⊗[k] M) :
    currentCoeff k M (c + 1) ⁅(X : k[X]) ⊗ₜ[k] x, z⁆ = ⁅x, currentCoeff k M c z⁆ := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, currentCoeff_tmul, currentCoeff_tmul,
      Polynomial.coeff_X_mul, lie_smul]
  | add z z' hz hz' =>
    rw [lie_add ((X : k[X]) ⊗ₜ[k] x) z z', map_add, map_add, hz, hz', lie_add]

theorem currentCoeff_lie_X_zero (x : L) (z : k[X] ⊗[k] M) :
    currentCoeff k M 0 ⁅(X : k[X]) ⊗ₜ[k] x, z⁆ = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul f m =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, currentCoeff_tmul, Polynomial.coeff_X_mul_zero,
      zero_smul]
  | add z z' hz hz' =>
    rw [lie_add ((X : k[X]) ⊗ₜ[k] x) z z', map_add, hz, hz', add_zero]

/-- The Lie subalgebra of elements `y` with `⁅y, Q⁆ ⊆ Q`, for a subspace `Q` of a Lie module. -/
def stabilizerSubalgebra {𝔏 : Type*} [LieRing 𝔏] [LieAlgebra k 𝔏] {𝔐 : Type*} [AddCommGroup 𝔐]
    [Module k 𝔐] [LieRingModule 𝔏 𝔐] [LieModule k 𝔏 𝔐] (Q : Submodule k 𝔐) :
    LieSubalgebra k 𝔏 where
  carrier := {y | ∀ z ∈ Q, ⁅y, z⁆ ∈ Q}
  add_mem' := fun {y y'} hy hy' z hz => by
    rw [add_lie]
    exact Q.add_mem (hy z hz) (hy' z hz)
  zero_mem' := fun z _ => by
    rw [zero_lie]
    exact Q.zero_mem
  smul_mem' := fun c y hy z hz => by
    rw [smul_lie]
    exact Q.smul_mem c (hy z hz)
  lie_mem' := fun {y y'} hy hy' z hz => by
    rw [lie_lie]
    exact Q.sub_mem (hy _ (hy' z hz)) (hy' _ (hy z hz))

theorem mem_stabilizerSubalgebra {𝔏 : Type*} [LieRing 𝔏] [LieAlgebra k 𝔏] {𝔐 : Type*}
    [AddCommGroup 𝔐] [Module k 𝔐] [LieRingModule 𝔏 𝔐] [LieModule k 𝔏 𝔐] (Q : Submodule k 𝔐)
    {y : 𝔏} : y ∈ stabilizerSubalgebra Q ↔ ∀ z ∈ Q, ⁅y, z⁆ ∈ Q :=
  Iff.rfl

variable (k L)

/-- The generators `1 ⊗ x` and `X ⊗ x` of the Rees Lie algebra. -/
def reesGenerators : Set (k[X] ⊗[k] L) :=
  Set.range (fun x : L => (1 : k[X]) ⊗ₜ[k] x) ∪ Set.range (fun x : L => (X : k[X]) ⊗ₜ[k] x)

/-- The Rees Lie algebra `L + X L + X² [L, L] + ⋯` inside `k[X] ⊗ L`. -/
def reesAlgebra : LieSubalgebra k (k[X] ⊗[k] L) :=
  LieSubalgebra.lieSpan k (k[X] ⊗[k] L) (reesGenerators k L)

variable {k L}

theorem one_tmul_mem_reesAlgebra (x : L) : (1 : k[X]) ⊗ₜ[k] x ∈ reesAlgebra k L :=
  LieSubalgebra.subset_lieSpan (Or.inl ⟨x, rfl⟩)

theorem X_tmul_mem_reesAlgebra (x : L) : (X : k[X]) ⊗ₜ[k] x ∈ reesAlgebra k L :=
  LieSubalgebra.subset_lieSpan (Or.inr ⟨x, rfl⟩)

/-- The `c`-th graded piece of the Rees Lie algebra: `L` for `c = 0` and the `(c - 1)`-th term
of the lower central series of `L` otherwise. -/
def reesPiece : ℕ → Submodule k L
  | 0 => ⊤
  | c + 1 => (LieModule.lowerCentralSeries k L L c).toSubmodule

theorem lie_mem_reesPiece_succ (c : ℕ) (x : L) {u : L} (hu : u ∈ reesPiece (k := k) c) :
    ⁅x, u⁆ ∈ reesPiece (k := k) (c + 1) := by
  cases c with
  | zero => exact Submodule.mem_top
  | succ c =>
    change ⁅x, u⁆ ∈ LieModule.lowerCentralSeries k L L (c + 1)
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hu

theorem lie_mem_reesPiece (c : ℕ) (x : L) {u : L} (hu : u ∈ reesPiece (k := k) c) :
    ⁅x, u⁆ ∈ reesPiece (k := k) c := by
  cases c with
  | zero => exact Submodule.mem_top
  | succ c => exact (LieModule.lowerCentralSeries k L L c).lie_mem hu

variable [FiniteDimensional k L]

theorem finiteDimensional_reesAlgebra [LieRing.IsNilpotent L] :
    FiniteDimensional k (reesAlgebra k L) := by
  obtain ⟨n₀, hn₀⟩ := LieModule.IsNilpotent.nilpotent k L L
  let n := n₀ + 1
  have hn : LieModule.lowerCentralSeries k L L n = ⊥ :=
    eq_bot_iff.mpr (hn₀ ▸ LieModule.antitone_lowerCentralSeries k L L (Nat.le_succ n₀))
  let Q : Submodule k (k[X] ⊗[k] L) :=
    ⨆ c : Fin (n + 1), (reesPiece (k := k) (L := L) c).map (TensorProduct.mk k k[X] L (X ^ (c : ℕ)))
  have hmemQ (c : ℕ) (hc : c ≤ n) {u : L} (hu : u ∈ reesPiece c) :
      (X ^ c : k[X]) ⊗ₜ[k] u ∈ Q :=
    (le_iSup (fun c : Fin (n + 1) =>
      (reesPiece (k := k) (L := L) c).map (TensorProduct.mk k k[X] L (X ^ (c : ℕ))))
      ⟨c, Nat.lt_succ_of_le hc⟩) ⟨u, hu, rfl⟩
  have hstab (y : k[X] ⊗[k] L) (hy : y ∈ reesGenerators k L) : ∀ z ∈ Q, ⁅y, z⁆ ∈ Q := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem c z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      change ⁅y, (X ^ (c : ℕ) : k[X]) ⊗ₜ[k] u⁆ ∈ Q
      rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
        exact hmemQ c (Nat.lt_succ_iff.mp c.2) (lie_mem_reesPiece c x hu)
      · rw [LieAlgebra.ExtendScalars.bracket_tmul, ← pow_succ']
        by_cases hc : (c : ℕ) + 1 ≤ n
        · exact hmemQ _ hc (lie_mem_reesPiece_succ c x hu)
        · have hcn : (c : ℕ) = n := by omega
          have h0 : ⁅x, u⁆ = 0 := by
            have h := lie_mem_reesPiece_succ (k := k) (L := L) c x hu
            change ⁅x, u⁆ ∈ LieModule.lowerCentralSeries k L L c at h
            rw [hcn, hn] at h
            exact (LieSubmodule.mem_bot _).mp h
          rw [h0, TensorProduct.tmul_zero]
          exact Q.zero_mem
    | zero => rw [lie_zero (M := k[X] ⊗[k] L) y]; exact Q.zero_mem
    | add z z' _ _ hz hz' => rw [lie_add y z z']; exact Q.add_mem hz hz'
  let B : LieSubalgebra k (k[X] ⊗[k] L) :=
    { carrier := {y | y ∈ Q ∧ ∀ z ∈ Q, ⁅y, z⁆ ∈ Q}
      add_mem' := fun {y y'} hy hy' => ⟨Q.add_mem hy.1 hy'.1, fun z hz => by
        rw [add_lie y y' z]
        exact Q.add_mem (hy.2 z hz) (hy'.2 z hz)⟩
      zero_mem' := ⟨Q.zero_mem, fun z _ => by
        rw [zero_lie (L := k[X] ⊗[k] L) z]; exact Q.zero_mem⟩
      smul_mem' := fun c y hy => ⟨Q.smul_mem c hy.1, fun z hz => by
        rw [smul_lie c y z]
        exact Q.smul_mem c (hy.2 z hz)⟩
      lie_mem' := fun {y y'} hy hy' => ⟨hy.2 y' hy'.1, fun z hz => by
        rw [lie_lie y y' z]
        exact Q.sub_mem (hy.2 _ (hy'.2 z hz)) (hy'.2 _ (hy.2 z hz))⟩ }
  have hgen : reesGenerators k L ⊆ B := by
    intro y hy
    refine ⟨?_, hstab y hy⟩
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simpa using hmemQ 0 (Nat.zero_le n) (Submodule.mem_top : x ∈ reesPiece 0)
    · simpa using hmemQ 1 (Nat.succ_le_succ (Nat.zero_le n₀))
        (by change x ∈ LieModule.lowerCentralSeries k L L 0
            rw [LieModule.lowerCentralSeries_zero]
            exact LieSubmodule.mem_top x)
  have hle : (reesAlgebra k L).toSubmodule ≤ Q := fun y hy =>
    (LieSubalgebra.lieSpan_le.mpr hgen hy).1
  have : FiniteDimensional k Q := by
    unfold Q
    infer_instance
  have : FiniteDimensional k (reesAlgebra k L).toSubmodule := Submodule.finiteDimensional_of_le hle
  exact this

end Rees

section ArtinRees

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M]

/-- The bracket of a pure tensor of the Rees Lie algebra with a pure tensor of `k[X] ⊗ M`. -/
theorem reesAlgebra_bracket_tmul [LieModule k L M] (y : k[X]) (x : L) (hy : y ⊗ₜ[k] x ∈ reesAlgebra k L)
    (f : k[X]) (m : M) :
    ⁅(⟨y ⊗ₜ[k] x, hy⟩ : reesAlgebra k L), f ⊗ₜ[k] m⁆ = (y * f) ⊗ₜ[k] ⁅x, m⁆ :=
  rfl

/-- `⁅x, P.lcs j⁆ ⊆ P.lcs (j + 1)`. -/
theorem lie_mem_lcs_succ (P : LieSubmodule k L M) (j : ℕ) (x : L) {m : M} (hm : m ∈ P.lcs j) :
    ⁅x, m⁆ ∈ P.lcs (j + 1) := by
  rw [LieSubmodule.lcs_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hm

/-- The easy inclusion `𝔫^j (𝔫^p M ∩ N) ⊆ 𝔫^{p+j} M ∩ N`. -/
theorem lcs_inf_le (N : LieSubmodule k L M) (p : ℕ) : ∀ j : ℕ,
    ((⊤ : LieSubmodule k L M).lcs p ⊓ N).lcs j ≤ (⊤ : LieSubmodule k L M).lcs (p + j) ⊓ N
  | 0 => by rw [LieSubmodule.lcs_zero, Nat.add_zero]
  | j + 1 => by
    rw [LieSubmodule.lcs_succ, LieSubmodule.lie_le_iff]
    intro x _ m hm
    have h := (LieSubmodule.mem_inf _ _ _).mp (lcs_inf_le N p j hm)
    exact (LieSubmodule.mem_inf _ _ _).mpr ⟨lie_mem_lcs_succ _ (p + j) x h.1, N.lie_mem h.2⟩

/-- The filtration `c ↦ 𝔫^c M ∩ N` for `c ≤ p`, continued by `c ↦ 𝔫^{c-p} (𝔫^p M ∩ N)` for
`c ≥ p`. -/
def artinReesPiece (N : LieSubmodule k L M) (p c : ℕ) : LieSubmodule k L M :=
  ((⊤ : LieSubmodule k L M).lcs (min c p) ⊓ N).lcs (c - p)

theorem artinReesPiece_of_le (N : LieSubmodule k L M) {p c : ℕ} (h : c ≤ p) :
    artinReesPiece N p c = (⊤ : LieSubmodule k L M).lcs c ⊓ N := by
  rw [artinReesPiece, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h, LieSubmodule.lcs_zero]

theorem artinReesPiece_add (N : LieSubmodule k L M) (p j : ℕ) :
    artinReesPiece N p (p + j) = ((⊤ : LieSubmodule k L M).lcs p ⊓ N).lcs j := by
  rw [artinReesPiece, Nat.min_eq_right (Nat.le_add_right p j), Nat.add_sub_cancel_left]

theorem lie_mem_artinReesPiece_succ (N : LieSubmodule k L M) {p c : ℕ} (x : L) {m : M}
    (hm : m ∈ artinReesPiece N p c) : ⁅x, m⁆ ∈ artinReesPiece N p (c + 1) := by
  by_cases hc : c + 1 ≤ p
  · rw [artinReesPiece_of_le N (by omega)] at hm
    rw [artinReesPiece_of_le N hc]
    have h := (LieSubmodule.mem_inf _ _ _).mp hm
    exact (LieSubmodule.mem_inf _ _ _).mpr ⟨lie_mem_lcs_succ _ c x h.1, N.lie_mem h.2⟩
  · obtain ⟨j, rfl⟩ : ∃ j, c = p + j := ⟨c - p, by omega⟩
    rw [artinReesPiece_add] at hm
    rw [show p + j + 1 = p + (j + 1) from rfl, artinReesPiece_add]
    exact lie_mem_lcs_succ _ j x hm

end ArtinRees

/-- **Artin–Rees for a nilpotent Lie algebra** (Wallach 1988, 0.6.3–0.6.4). -/
theorem nilpotentArtinRees (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] :
    NilpotentArtinReesStatement.{u, v, w} k L := by
  classical
  intro M _ _ _ _ hfg N
  obtain ⟨S, hS⟩ := hfg
  have := finiteDimensional_reesAlgebra (k := k) (L := L)
  let T : Finset (k[X] ⊗[k] M) := S.image (fun m => (1 : k[X]) ⊗ₜ[k] m)
  let Mstar : LieSubmodule k (reesAlgebra k L) (k[X] ⊗[k] M) :=
    LieSubmodule.lieSpan k (reesAlgebra k L) (T : Set (k[X] ⊗[k] M))
  -- (i) `X ^ a ⊗ 𝔫^a M ⊆ M*`.
  let Z : ℕ → LieSubmodule k L M := fun a =>
    { carrier := {m | ((X : k[X]) ^ a) ⊗ₜ[k] m ∈ Mstar}
      add_mem' := fun {m m'} hm hm' => by
        show _ ∈ Mstar
        rw [TensorProduct.tmul_add]
        exact Mstar.add_mem hm hm'
      zero_mem' := by
        show _ ∈ Mstar
        rw [TensorProduct.tmul_zero]
        exact Mstar.zero_mem
      smul_mem' := fun c m hm => by
        show _ ∈ Mstar
        rw [TensorProduct.tmul_smul]
        exact Mstar.smul_mem c hm
      lie_mem := fun {x m} hm => by
        have h := Mstar.lie_mem (x := ⟨(1 : k[X]) ⊗ₜ[k] x, one_tmul_mem_reesAlgebra x⟩) hm
        rw [reesAlgebra_bracket_tmul, one_mul] at h
        exact h }
  have hi : ∀ a, (⊤ : LieSubmodule k L M).lcs a ≤ Z a := by
    intro a
    induction a with
    | zero =>
      rw [LieSubmodule.lcs_zero, ← hS, LieSubmodule.lieSpan_le]
      intro s hs
      show ((X : k[X]) ^ 0) ⊗ₜ[k] s ∈ Mstar
      rw [pow_zero]
      exact LieSubmodule.subset_lieSpan (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    | succ a ih =>
      rw [LieSubmodule.lcs_succ, LieSubmodule.lie_le_iff]
      intro x _ m hm
      have h := Mstar.lie_mem (x := ⟨(X : k[X]) ⊗ₜ[k] x, X_tmul_mem_reesAlgebra x⟩) (ih hm)
      rw [reesAlgebra_bracket_tmul, ← pow_succ'] at h
      exact h
  -- (ii) the increasing chain `N' q` of Rees submodules generated by `X ^ a ⊗ (𝔫^a M ∩ N)`,
  -- `a ≤ q`, stabilizes.
  let G : ℕ → Set (k[X] ⊗[k] M) := fun q =>
    {z | ∃ a ≤ q, ∃ n ∈ (⊤ : LieSubmodule k L M).lcs a ⊓ N, z = ((X : k[X]) ^ a) ⊗ₜ[k] n}
  let N' : ℕ →o LieSubmodule k (reesAlgebra k L) (k[X] ⊗[k] M) :=
    ⟨fun q => LieSubmodule.lieSpan k (reesAlgebra k L) (G q), fun q q' hqq' =>
      LieSubmodule.lieSpan_mono fun _ ⟨a, ha, n, hn, hz⟩ => ⟨a, ha.trans hqq', n, hn, hz⟩⟩
  have hN'le (q : ℕ) : N' q ≤ LieSubmodule.lieSpan k (reesAlgebra k L) (T : Set _) := by
    show LieSubmodule.lieSpan k (reesAlgebra k L) (G q) ≤ _
    rw [LieSubmodule.lieSpan_le]
    rintro z ⟨a, -, n, hn, rfl⟩
    exact hi a ((LieSubmodule.mem_inf _ _ _).mp hn).1
  obtain ⟨p, hp⟩ := exists_stabilizes_of_le_lieSpan T N' hN'le
  -- (iii) the elements whose `c`-th coefficient lies in `artinReesPiece N p c` for every `c`
  -- form a Rees submodule containing `N' p`.
  let Q : Submodule k (k[X] ⊗[k] M) :=
    ⨅ c : ℕ, (artinReesPiece N p c).toSubmodule.comap (currentCoeff k M c)
  have hmemQ (z : k[X] ⊗[k] M) : z ∈ Q ↔ ∀ c, currentCoeff k M c z ∈ artinReesPiece N p c := by
    simp only [Q, Submodule.mem_iInf, Submodule.mem_comap, LieSubmodule.mem_toSubmodule]
  have hgen : reesGenerators k L ⊆ stabilizerSubalgebra (𝔏 := k[X] ⊗[k] L) Q := by
    intro y hy
    rw [SetLike.mem_coe, mem_stabilizerSubalgebra]
    intro z hz
    rw [hmemQ] at hz ⊢
    intro c
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [currentCoeff_lie_one]
      exact (artinReesPiece N p c).lie_mem (hz c)
    · cases c with
      | zero =>
        rw [currentCoeff_lie_X_zero]
        exact (artinReesPiece N p 0).zero_mem
      | succ c =>
        rw [currentCoeff_lie_X_succ]
        exact lie_mem_artinReesPiece_succ N x (hz c)
  have hstab : reesAlgebra k L ≤ stabilizerSubalgebra Q := LieSubalgebra.lieSpan_le.mpr hgen
  let QL : LieSubmodule k (reesAlgebra k L) (k[X] ⊗[k] M) :=
    { Q with lie_mem := fun {y z} hz => hstab y.2 z hz }
  have hN'Q : N' p ≤ QL := by
    show LieSubmodule.lieSpan k (reesAlgebra k L) (G p) ≤ QL
    rw [LieSubmodule.lieSpan_le]
    rintro z ⟨a, ha, n, hn, rfl⟩
    show _ ∈ Q
    rw [hmemQ]
    intro c
    rw [currentCoeff_tmul, Polynomial.coeff_X_pow]
    split_ifs with hc
    · subst hc
      rw [one_smul, artinReesPiece_of_le N ha]
      exact hn
    · rw [zero_smul]
      exact (artinReesPiece N p c).zero_mem
  -- (iv) conclusion.
  refine ⟨p, fun j => le_antisymm ?_ (lcs_inf_le N p j)⟩
  intro n hn
  have hz : ((X : k[X]) ^ (p + j)) ⊗ₜ[k] n ∈ N' (p + j) :=
    LieSubmodule.subset_lieSpan ⟨p + j, le_rfl, n, hn, rfl⟩
  rw [← hp (p + j) (Nat.le_add_right p j)] at hz
  have hzQ := (hmemQ _).mp (hN'Q hz) (p + j)
  rw [currentCoeff_tmul, Polynomial.coeff_X_pow_self, one_smul, artinReesPiece_add] at hzQ
  exact hzQ

end Langlands.Algebra.UniversalEnveloping
