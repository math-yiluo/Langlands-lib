import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traces on a coset of an open normal subgroup with cyclic quotient

Let `H` be a topological group, `N` an open normal subgroup and `g ∈ H` an element whose
class generates `H / N`, a cyclic group of order `m`. For a continuous finite-dimensional
complex representation `ρ` of `H` such that `ρ(N)` has a basis of common eigenvectors, the
function equal to `tr ρ(x)` on the coset `g N` and to `0` elsewhere is a finite complex
combination of continuous characters `H → ℂˣ`.

The proof extends each eigencharacter `χ` of `N` that occurs in `tr ρ(g a)` (such a `χ` is
invariant under conjugation by `g`) to a continuous character of `H`, and writes the
indicator of `g N` as `m⁻¹ ∑_{j < m} ζ^{-j} ε^j` for the character `ε` of `H / N` with
`ε(g) = ζ` a primitive `m`-th root of unity. The basis of common eigenvectors exists when
`N` acts semisimply through commuting operators
(`exists_linearIndependent_commonEigenvectors`).
-/

noncomputable section

open Module

namespace Langlands.Representation.Character

universe uM uH uV

section Eigenbasis

variable {M : Type uM} [Group M] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- A semisimple finite-dimensional complex representation of a group whose elements
commute has a basis of common eigenvectors. -/
theorem exists_linearIndependent_commonEigenvectors (σ : Representation ℂ M V)
    (hcomm : ∀ a b : M, a * b = b * a) (hσ : σ.IsSemisimpleRepresentation) :
    ∃ s : Set V, LinearIndependent ℂ (Subtype.val : s → V) ∧ Submodule.span ℂ s = ⊤ ∧
      ∀ v ∈ s, ∀ a : M, ∃ μ : ℂ, σ a v = μ • v := by
  classical
  let T : Set V := {v | ∀ a : M, ∃ μ : ℂ, σ a v = μ • v}
  let E : Subrepresentation σ :=
    { toSubmodule := Submodule.span ℂ T
      apply_mem_toSubmodule := by
        intro g v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨μ, hμ⟩ := hx g
          rw [hμ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx }
  have hE : Submodule.span ℂ T = ⊤ := by
    obtain ⟨C, hC⟩ := exists_isCompl E
    by_contra hne
    have hCne : C.toSubmodule ≠ ⊥ := by
      intro hC0
      apply hne
      have hC' : C = ⊥ := Subrepresentation.toSubmodule_injective hC0
      have h1 := hC.sup_eq_top
      rw [hC', sup_bot_eq] at h1
      exact congrArg Subrepresentation.toSubmodule h1
    let P : ℕ → Prop := fun n => ∃ W : Submodule ℂ V, W ≤ C.toSubmodule ∧ W ≠ ⊥ ∧
      (∀ g : M, ∀ v ∈ W, σ g v ∈ W) ∧ finrank ℂ W = n
    have hP : ∃ n, P n :=
      ⟨_, C.toSubmodule, le_rfl, hCne, fun g v hv => C.apply_mem_toSubmodule g hv, rfl⟩
    obtain ⟨W, hWC, hW0, hWinv, hWn⟩ := Nat.find_spec hP
    have hmin : ∀ W' : Submodule ℂ V, W' ≤ W → W' ≠ ⊥ →
        (∀ g : M, ∀ v ∈ W', σ g v ∈ W') → W' = W := by
      intro W' hle hne' hinv'
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [hWn]
      exact Nat.find_min' hP ⟨W', hle.trans hWC, hne', hinv', rfl⟩
    have hWT : W ≤ Submodule.span ℂ T := by
      intro v hv
      apply Submodule.subset_span
      intro a
      let f : Module.End ℂ W := (σ a).restrict (fun x hx => hWinv a x hx)
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      let W' : Submodule ℂ V := W ⊓ Module.End.eigenspace (σ a) μ
      have hW'ne : W' ≠ ⊥ := by
        obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
        rw [Submodule.ne_bot_iff]
        refine ⟨x, Submodule.mem_inf.mpr ⟨x.2, ?_⟩, fun h0 => hx.2 (Subtype.ext h0)⟩
        rw [Module.End.mem_eigenspace_iff]
        have h := Module.End.mem_eigenspace_iff.mp hx.1
        exact congrArg Subtype.val h
      have hW'inv : ∀ g : M, ∀ x ∈ W', σ g x ∈ W' := by
        intro g x hx
        obtain ⟨hxW, hxe⟩ := Submodule.mem_inf.mp hx
        rw [Module.End.mem_eigenspace_iff] at hxe
        refine Submodule.mem_inf.mpr ⟨hWinv g x hxW, ?_⟩
        rw [Module.End.mem_eigenspace_iff]
        have hc : σ a (σ g x) = σ g (σ a x) := by
          change (σ a * σ g) x = (σ g * σ a) x
          rw [← map_mul, ← map_mul, hcomm]
        rw [hc, hxe, map_smul]
      have hEq := hmin W' inf_le_left hW'ne hW'inv
      have hvW' : v ∈ W' := hEq ▸ hv
      exact ⟨μ, Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hvW').2⟩
    have h2 : E.toSubmodule ⊓ C.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
    exact hW0 (le_bot_iff.mp (h2 ▸ le_inf hWT hWC))
  obtain ⟨s, hsT, hspan, hli⟩ := exists_linearIndependent ℂ T
  exact ⟨s, hli, hspan.trans hE, fun v hv => hsT hv⟩

end Eigenbasis

section Extension

variable {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : Subgroup H} {g : H} {m : ℕ}

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- A function multiplicative on `N` with value `1` at `1` takes inverse values at inverses. -/
private theorem map_inv_of_mulOn {φ : H → ℂ} (hφ1 : φ 1 = 1)
    (hφmul : ∀ a ∈ N, ∀ b ∈ N, φ (a * b) = φ a * φ b) {a : H} (ha : a ∈ N) :
    φ a⁻¹ = (φ a)⁻¹ := by
  have h := hφmul a ha a⁻¹ (N.inv_mem ha)
  rw [mul_inv_cancel, hφ1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem map_zpow_of_mulOn {φ : H → ℂ} (hφ1 : φ 1 = 1)
    (hφmul : ∀ a ∈ N, ∀ b ∈ N, φ (a * b) = φ a * φ b) {a : H} (ha : a ∈ N) (j : ℤ) :
    φ (a ^ j) = φ a ^ j := by
  have hne : φ a ≠ 0 := by
    intro h0
    have h := hφmul a ha a⁻¹ (N.inv_mem ha)
    rw [mul_inv_cancel, hφ1, h0, zero_mul] at h
    exact one_ne_zero h
  induction j using Int.induction_on with
  | zero => simp [hφ1]
  | succ k ih =>
    rw [zpow_add_one, hφmul _ (N.zpow_mem ha _) _ ha, ih, zpow_add_one₀ hne]
  | pred k ih =>
    rw [zpow_sub_one, hφmul _ (N.zpow_mem ha _) _ (N.inv_mem ha), ih,
      map_inv_of_mulOn hφ1 hφmul ha, zpow_sub_one₀ hne]

/-- Extension of a conjugation-invariant continuous character of an open normal subgroup
`N` to `H` when `H / N` is cyclic generated by the class of `g`: for any `ω` with
`ω ^ m = χ(g ^ m)`, where `g ^ k ∈ N ↔ m ∣ k`, the function `g ^ k a ↦ ω ^ k χ(a)` is a
well-defined continuous character. -/
theorem exists_continuousCharacter_extension [hN : N.Normal] (hNo : IsOpen (N : Set H))
    (hgm : ∀ k : ℤ, g ^ k ∈ N ↔ (m : ℤ) ∣ k) (hgen : ∀ x : H, ∃ k : ℤ, (g ^ k)⁻¹ * x ∈ N)
    (φ : H → ℂ) (hφ1 : φ 1 = 1) (hφmul : ∀ a ∈ N, ∀ b ∈ N, φ (a * b) = φ a * φ b)
    (hφconj : ∀ a ∈ N, φ (g⁻¹ * a * g) = φ a) (hφc : ContinuousOn φ N)
    (ω : ℂˣ) (hω : (ω : ℂ) ^ m = φ (g ^ m)) :
    ∃ χ : H →ₜ* ℂˣ, ∀ (k : ℤ) (x : H), (g ^ k)⁻¹ * x ∈ N →
      (χ x : ℂ) = ((ω ^ k : ℂˣ) : ℂ) * φ ((g ^ k)⁻¹ * x) := by
  classical
  have hconjMem : ∀ y : H, ∀ a ∈ N, y⁻¹ * a * y ∈ N := by
    intro y a ha
    simpa using hN.conj_mem a ha y⁻¹
  have hgmN : g ^ (m : ℤ) ∈ N := (hgm m).mpr dvd_rfl
  -- invariance under conjugation by all powers of `g`
  have hconjPow : ∀ l : ℤ, ∀ a ∈ N, φ ((g ^ l)⁻¹ * a * g ^ l) = φ a := by
    intro l
    induction l using Int.induction_on with
    | zero => intro a _; simp
    | succ k ih =>
      intro a ha
      have h := hφconj _ (hconjMem (g ^ (k : ℤ)) a ha)
      have he : (g ^ ((k : ℤ) + 1))⁻¹ * a * g ^ ((k : ℤ) + 1) =
          g⁻¹ * ((g ^ (k : ℤ))⁻¹ * a * g ^ (k : ℤ)) * g := by group
      rw [he, h, ih a ha]
    | pred k ih =>
      intro a ha
      have hmem : g * ((g ^ (-(k : ℤ)))⁻¹ * a * g ^ (-(k : ℤ))) * g⁻¹ ∈ N := by
        have h' := hconjMem g⁻¹ _ (hconjMem (g ^ (-(k : ℤ))) a ha)
        rwa [inv_inv] at h'
      have h := hφconj _ hmem
      have he : (g ^ (-(k : ℤ) - 1))⁻¹ * a * g ^ (-(k : ℤ) - 1) =
          g * ((g ^ (-(k : ℤ)))⁻¹ * a * g ^ (-(k : ℤ))) * g⁻¹ := by group
      have he2 : g⁻¹ * (g * ((g ^ (-(k : ℤ)))⁻¹ * a * g ^ (-(k : ℤ))) * g⁻¹) * g =
          (g ^ (-(k : ℤ)))⁻¹ * a * g ^ (-(k : ℤ)) := by group
      rw [he2] at h
      rw [he, ← h, ih a ha]
  -- independence of the chosen power
  have hkey : ∀ (x : H) (k l : ℤ), (g ^ k)⁻¹ * x ∈ N → (g ^ l)⁻¹ * x ∈ N →
      ((ω ^ k : ℂˣ) : ℂ) * φ ((g ^ k)⁻¹ * x) = ((ω ^ l : ℂˣ) : ℂ) * φ ((g ^ l)⁻¹ * x) := by
    intro x k l hk hl
    have hdiff : g ^ (l - k) ∈ N := by
      have h := N.mul_mem hk (N.inv_mem hl)
      have he : (g ^ k)⁻¹ * x * ((g ^ l)⁻¹ * x)⁻¹ = g ^ (l - k) := by group
      rwa [he] at h
    obtain ⟨j, hj⟩ := (hgm _).mp hdiff
    have hl' : l = k + m * j := by omega
    have hsplit : (g ^ k)⁻¹ * x = (g ^ (m : ℤ)) ^ j * ((g ^ l)⁻¹ * x) := by
      rw [hl', ← zpow_mul]
      group
    have hωl : ((ω ^ l : ℂˣ) : ℂ) = ((ω ^ k : ℂˣ) : ℂ) * φ (g ^ (m : ℤ)) ^ j := by
      have hω' : φ (g ^ (m : ℤ)) = ((ω ^ (m : ℤ) : ℂˣ) : ℂ) := by
        rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hω]
      rw [hω', hl', zpow_add, Units.val_mul, zpow_mul, Units.val_zpow_eq_zpow_val (ω ^ (m : ℤ))]
    rw [hsplit, hφmul _ (N.zpow_mem hgmN j) _ hl, map_zpow_of_mulOn hφ1 hφmul hgmN j, hωl]
    ring
  let kx : H → ℤ := fun x => (hgen x).choose
  have hkx : ∀ x, (g ^ kx x)⁻¹ * x ∈ N := fun x => (hgen x).choose_spec
  let val : H → ℂ := fun x => ((ω ^ kx x : ℂˣ) : ℂ) * φ ((g ^ kx x)⁻¹ * x)
  have hval : ∀ (k : ℤ) (x : H), (g ^ k)⁻¹ * x ∈ N →
      val x = ((ω ^ k : ℂˣ) : ℂ) * φ ((g ^ k)⁻¹ * x) :=
    fun k x hk => hkey x (kx x) k (hkx x) hk
  have hvalN : ∀ a ∈ N, val a = φ a := by
    intro a ha
    rw [hval 0 a (by simpa using ha)]
    simp
  have hval1 : val 1 = 1 := by rw [hvalN 1 N.one_mem, hφ1]
  have hvalmul : ∀ x y, val (x * y) = val x * val y := by
    intro x y
    set k := kx x
    set l := kx y
    have ha := hkx x
    have hb := hkx y
    have hc : (g ^ (k + l))⁻¹ * (x * y) =
        ((g ^ l)⁻¹ * ((g ^ k)⁻¹ * x) * g ^ l) * ((g ^ l)⁻¹ * y) := by group
    have hmem : (g ^ (k + l))⁻¹ * (x * y) ∈ N := by
      rw [hc]
      exact N.mul_mem (hconjMem _ _ ha) hb
    rw [hval (k + l) (x * y) hmem, hc, hφmul _ (hconjMem _ _ ha) _ hb, hconjPow l _ ha,
      zpow_add, Units.val_mul]
    change _ = (((ω ^ k : ℂˣ) : ℂ) * φ ((g ^ k)⁻¹ * x)) *
      (((ω ^ l : ℂˣ) : ℂ) * φ ((g ^ l)⁻¹ * y))
    ring
  let valHom : H →* ℂ := { toFun := val, map_one' := hval1, map_mul' := hvalmul }
  let χ0 : H →* ℂˣ := valHom.toHomUnits
  have hχ0 : ∀ x, (χ0 x : ℂ) = val x := fun x => rfl
  have hcont : Continuous χ0 := by
    apply continuous_of_continuousAt_one χ0
    rw [ContinuousAt, Units.isEmbedding_val₀.tendsto_nhds_iff]
    have hcv : ContinuousAt val 1 := by
      refine (hφc.congr fun a ha => hvalN a ha).continuousAt ?_
      exact hNo.mem_nhds N.one_mem
    have : (Units.val ∘ χ0) = val := funext hχ0
    rw [this, map_one, Units.val_one, ← hval1]
    exact hcv.tendsto
  exact ⟨⟨χ0, hcont⟩, fun k x hk => (hχ0 x).trans (hval k x hk)⟩

end Extension

section Span

variable (H : Type uH) [Group H] [TopologicalSpace H]

/-- The complex span, inside the functions `H → ℂ`, of the continuous characters
`H → ℂˣ`. -/
def continuousCharacterSpan : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ (Set.range fun χ : H →ₜ* ℂˣ => fun x => (χ x : ℂ))

variable {H}

theorem character_mem_continuousCharacterSpan (χ : H →ₜ* ℂˣ) :
    (fun x => (χ x : ℂ)) ∈ continuousCharacterSpan H :=
  Submodule.subset_span ⟨χ, rfl⟩

/-- The span of the continuous characters is closed under pointwise multiplication. -/
theorem mul_mem_continuousCharacterSpan {f₁ f₂ : H → ℂ} (h₁ : f₁ ∈ continuousCharacterSpan H)
    (h₂ : f₂ ∈ continuousCharacterSpan H) : f₁ * f₂ ∈ continuousCharacterSpan H := by
  have h := Submodule.mul_mem_mul h₁ h₂
  rw [continuousCharacterSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨χ, rfl⟩, _, ⟨ψ, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨χ * ψ, ?_⟩
  funext x
  simp

theorem one_mem_continuousCharacterSpan : (1 : H → ℂ) ∈ continuousCharacterSpan H := by
  convert character_mem_continuousCharacterSpan (1 : H →ₜ* ℂˣ) using 1

theorem pow_mem_continuousCharacterSpan {f : H → ℂ} (hf : f ∈ continuousCharacterSpan H)
    (n : ℕ) : f ^ n ∈ continuousCharacterSpan H := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_continuousCharacterSpan
  | succ n ih => rw [pow_succ]; exact mul_mem_continuousCharacterSpan ih hf

variable [IsTopologicalGroup H] {N : Subgroup H} {g : H} {m : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open scoped Classical in
/-- Let `N` be an open normal subgroup of `H` and `g ∈ H` with `g ^ k ∈ N ↔ m ∣ k` whose
powers meet every coset of `N`. If `ρ` is a continuous finite-dimensional complex
representation of `H` and `ρ(N)` has a basis of common eigenvectors, the function equal to
`tr ρ(x)` for `x ∈ g N` and to `0` elsewhere is a complex combination of continuous
characters of `H`. -/
theorem cosetTrace_mem_continuousCharacterSpan [hN : N.Normal] (hNo : IsOpen (N : Set H))
    (hm : 0 < m) (hgm : ∀ k : ℤ, g ^ k ∈ N ↔ (m : ℤ) ∣ k)
    (hgen : ∀ x : H, ∃ k : ℤ, (g ^ k)⁻¹ * x ∈ N) (ρ : Representation ℂ H V)
    (hρ : letI : TopologicalSpace (Module.End ℂ V) := moduleTopology ℂ (Module.End ℂ V)
      Continuous ρ)
    (s : Set V) (hs : LinearIndependent ℂ (Subtype.val : s → V))
    (hspan : Submodule.span ℂ s = ⊤) (heig : ∀ v ∈ s, ∀ a ∈ N, ∃ μ : ℂ, ρ a v = μ • v) :
    (fun x => if g⁻¹ * x ∈ N then LinearMap.trace ℂ V (ρ x) else 0) ∈
      continuousCharacterSpan H := by
  classical
  let : TopologicalSpace (Module.End ℂ V) := moduleTopology ℂ (Module.End ℂ V)
  have : IsModuleTopology ℂ (Module.End ℂ V) := ⟨rfl⟩
  let b : Basis s ℂ V := Basis.mk hs (by rw [Subtype.range_coe, hspan])
  let : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ i, b i = (i : V) := fun i => Basis.mk_apply hs _ i
  -- the eigencharacters of `N`
  let μ : s → H → ℂ := fun i a => b.repr (ρ a (b i)) i
  have hμ : ∀ i, ∀ a ∈ N, ρ a (b i) = μ i a • b i := by
    intro i a ha
    obtain ⟨c, hc⟩ := heig i i.2 a ha
    rw [← hb] at hc
    have hci : μ i a = c := by simp [μ, hc]
    rw [hci, hc]
  have hrepr : ∀ i, ∀ a ∈ N, ∀ w : V, b.repr (ρ a w) i = μ i a * b.repr w i := by
    intro i a ha w
    have hlin : (b.coord i).comp (ρ a) = μ i a • b.coord i := by
      refine b.ext fun j => ?_
      simp only [LinearMap.comp_apply, hμ j a ha, map_smul, LinearMap.smul_apply,
        Basis.coord_apply, Basis.repr_self, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; rfl
      · simp [hij]
    simpa using LinearMap.congr_fun hlin w
  have hμ1 : ∀ i, μ i 1 = 1 := by intro i; simp [μ]
  have hμmul : ∀ i, ∀ a ∈ N, ∀ a' ∈ N, μ i (a * a') = μ i a * μ i a' := by
    intro i a ha a' _
    change b.repr (ρ (a * a') (b i)) i = _
    rw [map_mul, Module.End.mul_apply, hrepr i a ha]
  have hμc : ∀ i, Continuous (μ i) := by
    intro i
    let L : Module.End ℂ V →ₗ[ℂ] ℂ := (b.coord i).comp (LinearMap.applyₗ (b i))
    exact (IsModuleTopology.continuous_of_linearMap L).comp hρ
  -- the diagonal coefficients of `ρ g`
  let d : s → ℂ := fun i => b.repr (ρ g (b i)) i
  have hconj : ∀ i, d i ≠ 0 → ∀ a ∈ N, μ i (g⁻¹ * a * g) = μ i a := by
    intro i hd a ha
    have hmem : g⁻¹ * a * g ∈ N := by simpa using hN.conj_mem a ha g⁻¹
    have e1 : ρ g * ρ (g⁻¹ * a * g) = ρ a * ρ g := by
      rw [← map_mul, ← map_mul]
      congr 1
      group
    have h1 : ρ g (ρ (g⁻¹ * a * g) (b i)) = ρ a (ρ g (b i)) := LinearMap.congr_fun e1 (b i)
    rw [hμ i _ hmem, map_smul] at h1
    have h2 := congrArg (fun w => b.repr w i) h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [hrepr i a ha] at h2
    exact mul_right_cancel₀ hd h2
  -- extensions of the eigencharacters occurring in `tr ρ(g a)`
  have hext : ∀ i, ∃ (ω : ℂˣ) (lam : H →ₜ* ℂˣ), d i ≠ 0 →
      ∀ x, g⁻¹ * x ∈ N → (lam x : ℂ) = ω * μ i (g⁻¹ * x) := by
    intro i
    by_cases hd : d i = 0
    · exact ⟨1, 1, fun h => absurd hd h⟩
    · have hgmN : g ^ m ∈ N := by
        rw [← zpow_natCast]
        exact (hgm m).mpr dvd_rfl
      have hne : μ i (g ^ m) ≠ 0 := by
        intro h0
        have h := hμmul i _ hgmN _ (N.inv_mem hgmN)
        rw [mul_inv_cancel, hμ1, h0, zero_mul] at h
        exact one_ne_zero h
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (μ i (g ^ m)) hm
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hm.ne'] at hz
        exact hne hz.symm
      obtain ⟨χ, hχ⟩ := exists_continuousCharacter_extension hNo hgm hgen (μ i) (hμ1 i)
        (hμmul i) (hconj i hd) (hμc i).continuousOn (Units.mk0 z hz0) hz
      refine ⟨Units.mk0 z hz0, χ, fun _ x hx => ?_⟩
      have h := hχ 1 x (by simpa using hx)
      simpa using h
  choose ω lam hlam using hext
  -- the character of `H / N` sending `g` to a primitive `m`-th root of unity
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m) with hζdef
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  obtain ⟨ε, hε⟩ := exists_continuousCharacter_extension hNo hgm hgen (fun _ => (1 : ℂ)) rfl
    (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) continuousOn_const (Units.mk0 ζ hζ0)
    (by simpa using hζ.pow_eq_one)
  -- the indicator of `g N`
  let E : H → ℂ := fun x => ζ⁻¹ * (ε x : ℂ)
  have hE : E ∈ continuousCharacterSpan H :=
    Submodule.smul_mem _ ζ⁻¹ (character_mem_continuousCharacterSpan ε)
  let I : H → ℂ := (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, E ^ j
  have hI : I ∈ continuousCharacterSpan H :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => pow_mem_continuousCharacterSpan hE j)
  have hIx : ∀ x, I x = if g⁻¹ * x ∈ N then 1 else 0 := by
    intro x
    obtain ⟨k, hk⟩ := hgen x
    have hεx : (ε x : ℂ) = ζ ^ k := by
      rw [hε k x hk, mul_one, Units.val_zpow_eq_zpow_val]
      rfl
    have hEx : E x = ζ ^ (k - 1) := by
      change ζ⁻¹ * (ε x : ℂ) = _
      rw [hεx, zpow_sub_one₀ hζ0, mul_comm]
    have hIsum : I x = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, (ζ ^ (k - 1)) ^ j := by
      change (m : ℂ)⁻¹ * (∑ j ∈ Finset.range m, E ^ j) x = _
      rw [Finset.sum_apply]
      simp only [Pi.pow_apply, hEx]
    have hmem_iff : g⁻¹ * x ∈ N ↔ (m : ℤ) ∣ (k - 1) := by
      rw [← hgm]
      constructor
      · intro hx
        have h := N.mul_mem hx (N.inv_mem hk)
        have he : g⁻¹ * x * ((g ^ k)⁻¹ * x)⁻¹ = g ^ (k - 1) := by group
        rwa [he] at h
      · intro hx
        have h := N.mul_mem hx hk
        have he : g ^ (k - 1) * ((g ^ k)⁻¹ * x) = g⁻¹ * x := by group
        rwa [he] at h
    rw [hIsum]
    by_cases hx : g⁻¹ * x ∈ N
    · rw [ite_eq_left hx]
      have h1 : ζ ^ (k - 1) = 1 := (hζ.zpow_eq_one_iff_dvd _).mpr (hmem_iff.mp hx)
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
    · rw [ite_eq_right hx]
      have h1 : ζ ^ (k - 1) ≠ 1 := fun h => hx (hmem_iff.mpr ((hζ.zpow_eq_one_iff_dvd _).mp h))
      have h2 : (ζ ^ (k - 1)) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
          one_zpow]
      rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]
  -- the combination of extended eigencharacters
  let T : H → ℂ := ∑ i, (d i * ((ω i : ℂ))⁻¹) • fun x => (lam i x : ℂ)
  have hT : T ∈ continuousCharacterSpan H :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (character_mem_continuousCharacterSpan (lam i))
  have htrace : ∀ x, g⁻¹ * x ∈ N → LinearMap.trace ℂ V (ρ x) = T x := by
    intro x hx
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    change _ = (∑ i, (d i * ((ω i : ℂ))⁻¹) • fun x => (lam i x : ℂ)) x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hxg : ρ x (b i) = μ i (g⁻¹ * x) • ρ g (b i) := by
      have e1 : ρ x = ρ g * ρ (g⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
      rw [e1, Module.End.mul_apply, hμ i _ hx, map_smul]
    rw [hxg, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hd : d i = 0
    · change μ i (g⁻¹ * x) * d i = d i * _ * _
      rw [hd]
      ring
    · rw [hlam i hd x hx]
      change μ i (g⁻¹ * x) * d i = d i * _ * _
      field_simp
  have hΦ : (fun x => if g⁻¹ * x ∈ N then LinearMap.trace ℂ V (ρ x) else 0) = I * T := by
    funext x
    rw [Pi.mul_apply, hIx x]
    by_cases hx : g⁻¹ * x ∈ N
    · rw [ite_eq_left hx, ite_eq_left hx, one_mul, htrace x hx]
    · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]
  rw [hΦ]
  exact mul_mem_continuousCharacterSpan hI hT

end Span

end Langlands.Representation.Character
