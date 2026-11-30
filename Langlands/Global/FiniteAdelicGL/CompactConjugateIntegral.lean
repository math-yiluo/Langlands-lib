import Langlands.Global.FiniteAdelicGL.LocalFactor
import Mathlib.Algebra.Module.Lattice
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Compact subgroups of a local general linear group are conjugate into the integral subgroup

Let `K_v` be the completion of a number field at a finite place `v`, with valuation ring `𝒪_v`.
Every compact subgroup `H` of `GL_n(K_v)` is conjugate into `GL_n(𝒪_v)`: there is
`g ∈ GL_n(K_v)` with `g⁻¹ H g ⊆ GL_n(𝒪_v)` (`exists_conj_mem_localIntegral`).

The proof is the standard lattice argument. The subgroup `H ∩ GL_n(𝒪_v)` is open in the compact
group `H`, so it has finite index. Hence the `𝒪_v`-span `Λ` of the columns of the elements of `H`
is spanned by the columns of finitely many coset representatives: `Λ` is a finitely generated
`𝒪_v`-submodule of `K_v^n` containing the standard basis, that is, a lattice, and `H Λ = Λ`.
Since `𝒪_v` is a principal ideal domain, `Λ` has an `𝒪_v`-basis of `n` vectors, which is also a
`K_v`-basis of `K_v^n`. The matrix `g` with these columns conjugates every element of `H` into
a matrix with entries in `𝒪_v`, and so does the inverse of every element of `H`. -/

noncomputable section

set_option autoImplicit false

open scoped Matrix

namespace Langlands.Global.FiniteAdelicGL

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {v : FinitePlace K}

/-- The `𝒪_v`-span of the columns of the elements of a subgroup `H` of `GL_n(K_v)`. -/
def orbitLattice (H : Subgroup (FiniteLocalGL K n v)) :
    Submodule (v.adicCompletionIntegers K) (Fin n → FiniteCompletion K v) :=
  Submodule.span (v.adicCompletionIntegers K)
    {w | ∃ k ∈ H, ∃ j : Fin n, w = (k : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ
      Pi.single j 1}

theorem single_mem_orbitLattice (H : Subgroup (FiniteLocalGL K n v)) (j : Fin n) :
    (Pi.single j 1 : Fin n → FiniteCompletion K v) ∈ orbitLattice H :=
  Submodule.subset_span ⟨1, H.one_mem, j, by rw [Units.val_one, Matrix.one_mulVec]⟩

/-- The orbit lattice of `H` is stable under every element of `H`. -/
theorem mulVec_mem_orbitLattice (H : Subgroup (FiniteLocalGL K n v))
    {k : FiniteLocalGL K n v} (hk : k ∈ H) {w : Fin n → FiniteCompletion K v}
    (hw : w ∈ orbitLattice H) :
    (k : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ w ∈ orbitLattice H := by
  let f : (Fin n → FiniteCompletion K v) →ₗ[v.adicCompletionIntegers K]
      (Fin n → FiniteCompletion K v) :=
    (Matrix.mulVecLin (k : Matrix (Fin n) (Fin n) (FiniteCompletion K v))).restrictScalars _
  have hle : orbitLattice H ≤ (orbitLattice H).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k', hk', j, rfl⟩
    refine Submodule.subset_span ⟨k * k', H.mul_mem hk hk', j, ?_⟩
    change (k : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ
        ((k' : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ Pi.single j 1) = _
    rw [Matrix.mulVec_mulVec, Units.val_mul]
  exact hle hw

/-- A column of a matrix whose entries are integral is an integral combination of the standard
basis vectors. -/
theorem mulVec_single_eq_sum (M : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) (j : Fin n) :
    M *ᵥ Pi.single j 1 = ∑ l, M l j • (Pi.single l 1 : Fin n → FiniteCompletion K v) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- For a compact subgroup `H`, the orbit lattice is spanned by the columns of finitely many
elements of `H`. -/
theorem orbitLattice_fg (H : Subgroup (FiniteLocalGL K n v))
    (hH : IsCompact (H : Set (FiniteLocalGL K n v))) : (orbitLattice H).FG := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let U : Subgroup H := (localIntegral K n v).toSubgroup.subgroupOf H
  have hU : IsOpen (U : Set H) :=
    (localIntegral K n v).isOpen.preimage continuous_subtype_val
  have : Finite (H ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : Fintype (H ⧸ U) := Fintype.ofFinite _
  let rep : H ⧸ U → FiniteLocalGL K n v := fun c => ((Quotient.out c : H) : FiniteLocalGL K n v)
  let S : Set (Fin n → FiniteCompletion K v) :=
    Set.range fun p : (H ⧸ U) × Fin n =>
      (rep p.1 : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ Pi.single p.2 1
  have hS : S.Finite := Set.finite_range _
  have heq : orbitLattice H = Submodule.span (v.adicCompletionIntegers K) S := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, j, rfl⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U ⟨k, hk⟩
      -- `k = rep c * h⁻¹` with `h⁻¹` integral
      let c : H ⧸ U := QuotientGroup.mk ⟨k, hk⟩
      have hkr : k = rep c * ((h⁻¹ : U) : H) := by
        have h' := congrArg (fun z : H => (z : FiniteLocalGL K n v)) hh
        simp only [Subgroup.coe_mul] at h'
        change k = rep c * (((h : H) : FiniteLocalGL K n v))⁻¹
        rw [show rep c = k * ((h : H) : FiniteLocalGL K n v) from h', mul_inv_cancel_right]
      set u : FiniteLocalGL K n v := (((h⁻¹ : U) : H) : FiniteLocalGL K n v) with hu_def
      have hu : u ∈ localIntegral K n v := (h⁻¹ : U).2
      have hcol := mulVec_single_eq_sum (u : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) j
      change _ ∈ _
      rw [hkr, Units.val_mul, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [Matrix.mulVec_smul]
      have hint : (u : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) l j ∈
          v.adicCompletionIntegers K := ((mem_localIntegral K n v u).mp hu).1 l j
      exact Submodule.smul_mem _ (⟨_, hint⟩ : v.adicCompletionIntegers K)
        (Submodule.subset_span ⟨(c, l), rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨c, l⟩, rfl⟩
      exact Submodule.subset_span ⟨rep c, (Quotient.out c : H).2, l, rfl⟩
  rw [heq]
  exact Submodule.fg_span hS

/-- For a compact subgroup `H`, the orbit lattice is an `𝒪_v`-lattice in `K_v^n`. -/
theorem isLattice_orbitLattice (H : Subgroup (FiniteLocalGL K n v))
    (hH : IsCompact (H : Set (FiniteLocalGL K n v))) :
    Submodule.IsLattice (FiniteCompletion K v) (orbitLattice H) where
  fg := orbitLattice_fg H hH
  span_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun (FiniteCompletion K v) (Fin n)).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (by simpa using single_mem_orbitLattice H j)

/-- **Compact subgroups are conjugate into the integral subgroup.** For every compact subgroup
`H` of `GL_n(K_v)` there is `g ∈ GL_n(K_v)` with `g⁻¹ k g ∈ GL_n(𝒪_v)` for all `k ∈ H`. -/
theorem exists_conj_mem_localIntegral (H : Subgroup (FiniteLocalGL K n v))
    (hH : IsCompact (H : Set (FiniteLocalGL K n v))) :
    ∃ g : FiniteLocalGL K n v, ∀ k ∈ H, g⁻¹ * k * g ∈ localIntegral K n v := by
  classical
  have := isLattice_orbitLattice H hH
  have hrank : Module.finrank (v.adicCompletionIntegers K) (orbitLattice H) = n := by
    rw [Submodule.IsLattice.finrank_of_pi (FiniteCompletion K v) (orbitLattice H),
      Fintype.card_fin]
  let b : Module.Basis (Fin n) (v.adicCompletionIntegers K) (orbitLattice H) :=
    Module.finBasisOfFinrankEq _ _ hrank
  let bF : Module.Basis (Fin n) (FiniteCompletion K v) (Fin n → FiniteCompletion K v) :=
    b.extendOfIsLattice (FiniteCompletion K v)
  let e := Pi.basisFun (FiniteCompletion K v) (Fin n)
  let g : FiniteLocalGL K n v :=
    ⟨e.toMatrix bF, bF.toMatrix e, e.toMatrix_mul_toMatrix_flip bF,
      bF.toMatrix_mul_toMatrix_flip e⟩
  -- the coordinates of a lattice vector in the basis `bF` are integral
  have hcoord : ∀ w ∈ orbitLattice H, ∀ i, bF.repr w i ∈ v.adicCompletionIntegers K := by
    intro w hw i
    have hsum : w = ∑ l, algebraMap (v.adicCompletionIntegers K) (FiniteCompletion K v)
        (b.repr ⟨w, hw⟩ l) • bF l := by
      have h0 : ((∑ l, b.repr ⟨w, hw⟩ l • b l : orbitLattice H) :
          Fin n → FiniteCompletion K v) = w := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      calc w = ((∑ l, b.repr ⟨w, hw⟩ l • b l : orbitLattice H) :
            Fin n → FiniteCompletion K v) := h0.symm
        _ = _ := by
          rw [Submodule.coe_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Submodule.coe_smul_of_tower, algebraMap_smul,
            Module.Basis.extendOfIsLattice_apply]
    have h1 : bF.repr w i = algebraMap (v.adicCompletionIntegers K) (FiniteCompletion K v)
        (b.repr ⟨w, hw⟩ i) := by
      conv_lhs => rw [hsum]
      rw [bF.repr_sum_self]
    rw [h1]
    exact (b.repr ⟨w, hw⟩ i).2
  -- the entries of a conjugate are coordinates of lattice vectors
  have hentry : ∀ k ∈ H, ∀ i j,
      (g⁻¹ * k * g : FiniteLocalGL K n v) i j ∈ v.adicCompletionIntegers K := by
    intro k hk i j
    have hcol : (e.toMatrix bF) *ᵥ Pi.single j 1 = bF j := by
      ext l
      simp [Module.Basis.toMatrix_apply, e]
    have hrow : ∀ w : Fin n → FiniteCompletion K v, (bF.toMatrix e) *ᵥ w = bF.repr w := by
      intro w
      have h := e.toMatrix_mulVec_repr bF w
      have hw : ⇑(e.repr w) = w := funext fun i => by simp [e]
      rw [hw] at h
      exact h
    have hval : (g⁻¹ * k * g : FiniteLocalGL K n v) i j =
        bF.repr ((k : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) *ᵥ bF j) i := by
      have h := congrFun (Matrix.mulVec_single_one
        ((g⁻¹ * k * g : FiniteLocalGL K n v) : Matrix (Fin n) (Fin n) (FiniteCompletion K v)) j) i
      rw [← hrow, ← hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp [g, Units.val_mul, Matrix.mul_assoc]
    rw [hval]
    refine hcoord _ (mulVec_mem_orbitLattice H hk ?_) i
    rw [Module.Basis.extendOfIsLattice_apply]
    exact (b j).2
  refine ⟨g, fun k hk => ?_⟩
  refine (mem_localIntegral K n v _).mpr ⟨hentry k hk, ?_⟩
  have hinv : (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g := by group
  rw [hinv]
  exact hentry _ (H.inv_mem hk)

end Langlands.Global.FiniteAdelicGL
