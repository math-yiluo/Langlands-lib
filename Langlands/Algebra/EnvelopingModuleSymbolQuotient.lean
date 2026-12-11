import Langlands.Algebra.EnvelopingModuleSymbolVanishing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Central elements, symbol quotients and generation over a subalgebra -/

open Function Langlands.Algebra

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (ρ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V) (W : Submodule k V)

local notation "F" => moduleFiltration L ρ W
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "ιS" => SymmetricAlgebra.ι k L
local notation "Φ" => moduleSymmetricAction (L := L) ρ W
local notation "P" => FilteredModule.Graded F

/-! ## Central elements preserving the generating subspace -/

/-- A central element of `U(L)` that preserves the generating subspace preserves every
filtration piece. -/
theorem central_mem_moduleFiltration {z : UniversalEnvelopingAlgebra k L}
    (hz : ∀ a, z * a = a * z) (hW : ∀ w ∈ W, ρ z w ∈ W) (n : ℕ) {v : V} (hv : v ∈ F n) :
    ρ z v ∈ F n := by
  rw [moduleFiltration_eq_span] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, w, hw, rfl⟩ := hv
    refine Submodule.subset_span ⟨a, ha, ρ z w, hW w hw, ?_⟩
    rw [← Module.End.mul_apply (ρ a), ← map_mul, ← hz a, map_mul, Module.End.mul_apply]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

/-- If the trace of the `m`-th power of a matrix of generators, `m ≥ 1`, preserves every
filtration piece, then the trace of the `m`-th power of the symbol matrix acts by zero on the
associated graded. -/
theorem moduleSymmetricAction_trace_pow_eq_zero_of_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) L)
    {m : ℕ} (hm : 1 ≤ m)
    (hc : ∀ n v, v ∈ F n → ρ (Matrix.trace (A.map ι ^ m)) v ∈ F n) :
    Φ (Matrix.trace (A.map ιS ^ m)) = 0 := by
  refine FilteredModule.linearMap_ext (N := FilteredModule.Graded F) F fun n v => ?_
  rw [LinearMap.zero_apply]
  have hv : ∀ p, ρ ((A.map ι ^ m) p p) v ∈ F (n + m) := fun p => by
    have h := action_moduleFiltration_le (L := L) ρ W (matrix_pow_mem_degreeFiltration A m p p)
      v.property
    rwa [Nat.add_comm] at h
  simp only [Matrix.trace, Matrix.diag, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun p _ =>
    moduleSymmetricAction_matrix_pow ρ W A m p p n v (n + m) rfl (hv p), ← map_sum,
    FilteredModule.of_eq_zero]
  have hsum : ((∑ p, (⟨ρ ((A.map ι ^ m) p p) v, hv p⟩ : F (n + m)) : F (n + m)) : V) =
      ρ (Matrix.trace (A.map ι ^ m)) v := by
    rw [Submodule.coe_sum]
    simp only
    rw [← LinearMap.sum_apply, ← map_sum]
    rfl
  rw [hsum]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  change _ ∈ F (n + m')
  exact moduleFiltration_mono (L := L) ρ W (by omega) (hc n v v.property)

/-! ## The quotient of the associated graded by the symbols of a subspace -/

/-- The span of the vectors `ŷ · g`, `y ∈ N`, `g` in the associated graded, where `ŷ` acts by
the degree-one symbol of `y`. -/
def symbolSpan (N : Submodule k L) : Submodule k P :=
  Submodule.span k {g | ∃ y ∈ N, ∃ g' : P, g = Φ (ιS y) g'}

/-- The span `symbolSpan` is stable under the symmetric algebra action. -/
theorem moduleSymmetricAction_mem_symbolSpan (N : Submodule k L) (b : SymmetricAlgebra k L)
    {g : P} (hg : g ∈ symbolSpan ρ W N) : Φ b g ∈ symbolSpan ρ W N := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, g', rfl⟩ := hg
    refine Submodule.subset_span ⟨y, hy, Φ b g', ?_⟩
    rw [← Module.End.mul_apply (Φ b), ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  | zero => rw [map_zero]; exact zero_mem _
  | add g g' _ _ hg hg' => rw [map_add]; exact add_mem hg hg'
  | smul c g _ hg => rw [map_smul]; exact Submodule.smul_mem _ c hg

/-- The span of `F j` below degree `j` and of the vectors `y · u`, `y ∈ N`, `u` below degree
`j`. -/
def symbolLevel (N : Submodule k L) (j : ℕ) : Submodule k V :=
  FilteredModule.previous F j ⊔
    Submodule.span k {v | ∃ y ∈ N, ∃ u ∈ FilteredModule.previous F j, v = ρ (ι y) u}

private theorem previous_le_symbolLevel (N : Submodule k L) (j : ℕ) :
    (FilteredModule.previous F j).comap (F j).subtype ≤
      (symbolLevel ρ W N j).comap (F j).subtype :=
  Submodule.comap_mono le_sup_left

/-- The `j`-th component of the associated graded, followed by the quotient by
`symbolLevel N j`. -/
def symbolComponent (N : Submodule k L) (j : ℕ) :
    P →ₗ[k] F j ⧸ (symbolLevel ρ W N j).comap (F j).subtype :=
  (Submodule.factor (previous_le_symbolLevel ρ W N j)).comp
    (DirectSum.component k ℕ (FilteredModule.Piece F) j)

theorem symbolComponent_of_self (N : Submodule k L) (j : ℕ) (v : F j) :
    symbolComponent ρ W N j (FilteredModule.of F j v) = Submodule.Quotient.mk v := by
  simp only [symbolComponent, FilteredModule.of, LinearMap.comp_apply,
    DirectSum.component.lof_self]
  rfl

theorem symbolComponent_of_ne (N : Submodule k L) {i j : ℕ} (h : i ≠ j) (v : F i) :
    symbolComponent ρ W N j (FilteredModule.of F i v) = 0 := by
  simp only [symbolComponent, FilteredModule.of, LinearMap.comp_apply,
    DirectSum.component.of, h, ↓reduceDIte, map_zero]

/-- `symbolComponent` vanishes on `symbolSpan`. -/
theorem symbolComponent_eq_zero (N : Submodule k L) (j : ℕ) {g : P}
    (hg : g ∈ symbolSpan ρ W N) : symbolComponent ρ W N j g = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, g', rfl⟩ := hg
    have h : (symbolComponent ρ W N j).comp (Φ (ιS y)) = 0 := by
      refine FilteredModule.linearMap_ext F fun i v => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, moduleSymmetricAction_ι,
        moduleLieSymbol_of]
      by_cases hij : i + 1 = j
      · subst hij
        rw [symbolComponent_of_self, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, hy, v, v.property, rfl⟩)
      · exact symbolComponent_of_ne ρ W N hij _
    exact LinearMap.congr_fun h g'
  | zero => exact map_zero _
  | add g g' _ _ hg hg' => rw [map_add, hg, hg', add_zero]
  | smul c g _ hg => rw [map_smul, hg, smul_zero]

/-- **Eventual generation from a finite symbol quotient.** If a linear map `q` from the associated
graded to a finite-dimensional space vanishes only on `symbolSpan N` (for instance, the quotient
map by `symbolSpan N` when this quotient is finite-dimensional), then from some degree on,
`F (m + 1)` is spanned by `F m` and the vectors `y · u`, `y ∈ N`, `u ∈ F m`. -/
theorem exists_moduleFiltration_succ_le (N : Submodule k L) {Q : Type*} [AddCommGroup Q]
    [Module k Q] [FiniteDimensional k Q] (q : P →ₗ[k] Q)
    (hq : ∀ g, q g = 0 → g ∈ symbolSpan ρ W N) :
    ∃ d, ∀ m, d ≤ m → F (m + 1) ≤ F m ⊔
      Submodule.span k {v | ∃ y ∈ N, ∃ u ∈ F m, v = ρ (ι y) u} := by
  classical
  let B : Set ℕ := {j | ¬ F j ≤ symbolLevel ρ W N j}
  have hex : ∀ j : B, ∃ v : F j, (v : V) ∉ symbolLevel ρ W N j := fun j => by
    obtain ⟨v, hv, hv'⟩ := IsConcreteLE.not_le_iff_exists.mp j.property
    exact ⟨⟨v, hv⟩, hv'⟩
  choose v hv using hex
  let f : B → Q := fun j => q (FilteredModule.of F j (v j))
  have hli : LinearIndependent k f := by
    rw [linearIndependent_iff']
    intro s c hs j hj
    have hmem : ∑ i ∈ s, c i • FilteredModule.of F i (v i) ∈ symbolSpan ρ W N := by
      refine hq _ ?_
      simpa only [f, map_sum, map_smul] using hs
    have h0 := symbolComponent_eq_zero ρ W N j hmem
    rw [map_sum, Finset.sum_eq_single j] at h0
    · rw [map_smul, symbolComponent_of_self, smul_eq_zero] at h0
      refine h0.resolve_right fun h => hv j ?_
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply] at h
      exact h
    · intro i _ hij
      rw [map_smul, symbolComponent_of_ne ρ W N (fun h => hij (Subtype.ext h)), smul_zero]
    · intro hj'
      exact absurd hj hj'
  have hfin : B.Finite := Set.finite_coe_iff.mp hli.finite_of_isNoetherian
  obtain ⟨d, hd⟩ := hfin.bddAbove
  refine ⟨d, fun m hm => ?_⟩
  have hnot : m + 1 ∉ B := fun h => by have := hd h; omega
  have hle : F (m + 1) ≤ symbolLevel ρ W N (m + 1) := not_not.mp hnot
  exact hle

/-! ## Finite generation over the enveloping algebra of a subalgebra -/

/-- **Finite generation over a subalgebra.** Let `π` be a representation of a finite-dimensional
Lie algebra `L`, generated over `U(L)` by a finite-dimensional subspace `W`. If from degree `d` on,
`F (m + 1)` is spanned by `F m` and the vectors `y · u`, `y ∈ N`, `u ∈ F m`, then the module is
finitely generated over `U(N)`, generated by `F d`. -/
theorem finite_of_moduleFiltration_succ_le [Module.Finite k L] (π : L →ₗ⁅k⁆ Module.End k V)
    (N : LieSubalgebra k L) [FiniteDimensional k W]
    (hgen : letI : Module (UniversalEnvelopingAlgebra k L) V :=
        Module.compHom V (UniversalEnvelopingAlgebra.lift k π).toRingHom
      Submodule.span (UniversalEnvelopingAlgebra k L) (↑W : Set V) = ⊤) {d : ℕ}
    (hd : ∀ m, d ≤ m → moduleFiltration L (UniversalEnvelopingAlgebra.lift k π) W (m + 1) ≤
      moduleFiltration L (UniversalEnvelopingAlgebra.lift k π) W m ⊔
        Submodule.span k {v | ∃ y ∈ N.toSubmodule, ∃ u ∈ moduleFiltration L
          (UniversalEnvelopingAlgebra.lift k π) W m,
            v = UniversalEnvelopingAlgebra.lift k π (UniversalEnvelopingAlgebra.ι k y) u}) :
    letI : Module (UniversalEnvelopingAlgebra k N) V :=
      Module.compHom V (UniversalEnvelopingAlgebra.lift k (π.comp N.incl)).toRingHom
    Module.Finite (UniversalEnvelopingAlgebra k N) V := by
  let : Module (UniversalEnvelopingAlgebra k N) V :=
    Module.compHom V (UniversalEnvelopingAlgebra.lift k (π.comp N.incl)).toRingHom
  have htower : IsScalarTower k (UniversalEnvelopingAlgebra k N) V :=
    ⟨fun c a v => by
      change UniversalEnvelopingAlgebra.lift k (π.comp N.incl) (c • a) v =
        c • UniversalEnvelopingAlgebra.lift k (π.comp N.incl) a v
      rw [map_smul]
      rfl⟩
  set ρ := UniversalEnvelopingAlgebra.lift k π with hρ
  have hfin : Module.Finite k (moduleFiltration L ρ W d) := by
    unfold moduleFiltration
    infer_instance
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfin
  let M := Submodule.span (UniversalEnvelopingAlgebra k N) (s : Set V)
  have hd' : moduleFiltration L ρ W d ≤ M.restrictScalars k := by
    rw [← hs]
    exact Submodule.span_le_restrictScalars k _ _
  have hact : ∀ y ∈ N.toSubmodule, ∀ u ∈ M, ρ (UniversalEnvelopingAlgebra.ι k y) u ∈ M := by
    intro y hy u hu
    have h := M.smul_mem (UniversalEnvelopingAlgebra.ι k (⟨y, hy⟩ : N)) hu
    have he : (UniversalEnvelopingAlgebra.ι k (⟨y, hy⟩ : N) : UniversalEnvelopingAlgebra k N) • u =
        ρ (UniversalEnvelopingAlgebra.ι k y) u := by
      change UniversalEnvelopingAlgebra.lift k (π.comp N.incl)
        (UniversalEnvelopingAlgebra.ι k (⟨y, hy⟩ : N)) u = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, hρ, UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    rwa [he] at h
  have hall : ∀ m, moduleFiltration L ρ W m ≤ M.restrictScalars k := by
    intro m
    induction m with
    | zero => exact le_trans (moduleFiltration_mono ρ W (Nat.zero_le d)) hd'
    | succ m ih =>
      by_cases hm : d ≤ m
      · refine le_trans (hd m hm) (sup_le ih ?_)
        rw [Submodule.span_le]
        rintro v ⟨y, hy, u, hu, rfl⟩
        exact hact y hy u (ih hu)
      · exact le_trans (moduleFiltration_mono ρ W (by omega)) hd'
  refine ⟨⟨s, eq_top_iff.mpr fun v _ => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_mem_moduleFiltration ρ W v hgen
  exact hall n hn

end Langlands.Algebra.UniversalEnveloping
