import Langlands.Endoscopy.CoTempered.MixedInducing
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.TemperedSpecialization
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.BlockSum
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-!
# Proof: the smaller inducing A-parameter of case (c)

`mixedInducing` proves `MixedInducingStatement` (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §7.6). The presented class of the smaller residual key, transported to
the common Weil group, has the characters of the swapped residual blocks of the replacement;
it is conjugate to their block-diagonal sum by complete reducibility and character rigidity.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical Kronecker

universe u g r i o w t v k a l

/-- The swapped residual blocks of the case (c) replacement, read in natural numbers. -/
private theorem residual_shape {W : Type*} [DecidableEq W] {φ : Multiset (W × ℕ)}
    {p : W → ℕ → ℂ} (C : StarChain φ p) (dual : W → W) (gl : W × ℕ+)
    (hρ : dual C.ρ = C.ρ) (hg : dual gl.1 = gl.1) (hm : 1 < C.m)
    (hpos : ∀ z ∈ φ, 0 < z.2) :
    (swap (C.mixed dual gl hρ hg).blocks.residual).map
        (fun z => (z.1, (z.2.1 : ℕ), (z.2.2 : ℕ))) =
      ((MixedGamma.base C).filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) +
        {(C.ρ, 2, C.d - 1)} := by
  have hd := C.hd
  have hrem : (C.mixed dual gl hρ hg).removed = JacquetBlocks.removedA C.ρ C.d C.t C.m := by
    simp only [MixedReplacement.removed, StarChain.mixed, JacquetBlocks.removedA]
    congr 2
    omega
  have hlow : (C.mixed dual gl hρ hg).lower =
      (Multiset.replicate (C.m - 2) (C.ρ, C.d - 2)).filter fun z => 0 < z.2 := by
    simp only [MixedReplacement.lower, StarChain.mixed]
    by_cases h : 2 < C.d
    · simp only [h, ↓reduceIte]
      rw [eq_comm, Multiset.filter_eq_self]
      intro z hz
      obtain rfl := Multiset.eq_of_mem_replicate hz
      exact (by omega : 0 < C.d - 2)
    · simp only [h, ↓reduceIte]
      rw [eq_comm, Multiset.filter_eq_nil]
      intro z hz
      obtain rfl := Multiset.eq_of_mem_replicate hz
      exact (by omega : ¬ 0 < C.d - 2)
  have hbase : (MixedGamma.base C).filter (fun z => 0 < z.2) =
      (C.mixed dual gl hρ hg).φ - (C.mixed dual gl hρ hg).removed +
        (C.mixed dual gl hρ hg).lower := by
    rw [hrem, hlow, MixedGamma.base, Multiset.filter_add]
    congr 1
    exact Multiset.filter_eq_self.2 fun z hz =>
      hpos z (Multiset.mem_of_le tsub_le_self hz)
  have hposb : ∀ z ∈ (MixedGamma.base C).filter (fun z => 0 < z.2), 0 < z.2 :=
    fun z hz => (Multiset.mem_filter.1 hz).2
  rw [hbase] at hposb ⊢
  simp only [swap, MixedBlocks.residual, MixedReplacement.blocks, Multiset.map_add,
    Multiset.map_map, Multiset.map_singleton, Function.comp_def]
  congr 1
  · congr 1 <;> refine Multiset.map_congr rfl fun z hz => ?_
    · simp only [PNat.one_coe, Nat.toPNat'_coe,
        hposb z (Multiset.mem_add.2 (Or.inl hz)), ↓reduceIte]
    · simp only [PNat.one_coe, Nat.toPNat'_coe,
        hposb z (Multiset.mem_add.2 (Or.inr hz)), ↓reduceIte]
  · congr 1
    simp only [Prod.mk.injEq]
    refine ⟨rfl, rfl, ?_⟩
    show C.d - 2 + 1 = C.d - 1
    omega

/-- Every Weil class of a swapped residual block is the class of an original block. -/
private theorem residual_classes {W : Type*} [DecidableEq W] {φ : Multiset (W × ℕ)}
    {p : W → ℕ → ℂ} (C : StarChain φ p) (dual : W → W) (gl : W × ℕ+)
    (hρ : dual C.ρ = C.ρ) (hg : dual gl.1 = gl.1) (hm : 1 < C.m)
    (hpos : ∀ z ∈ φ, 0 < z.2) (z : W × ℕ+ × ℕ+)
    (hz : z ∈ swap (C.mixed dual gl hρ hg).blocks.residual) : ∃ n, (z.1, n) ∈ φ := by
  have hρmem : (C.ρ, C.d) ∈ φ := C.mem C.d le_rfl C.dt rfl
  have h := Multiset.mem_map_of_mem (fun z => (z.1, (z.2.1 : ℕ), (z.2.2 : ℕ))) hz
  rw [residual_shape C dual gl hρ hg hm hpos] at h
  rcases Multiset.mem_add.1 h with h | h
  · obtain ⟨y, hy, hyz⟩ := Multiset.mem_map.1 h
    have hz1 : y.1 = z.1 := congrArg Prod.fst hyz
    have hy' := (Multiset.mem_filter.1 hy).1
    rw [MixedGamma.base] at hy'
    rcases Multiset.mem_add.1 hy' with hy' | hy'
    · exact ⟨y.2, by rw [← hz1]; exact Multiset.mem_of_le tsub_le_self hy'⟩
    · rw [← hz1, Multiset.eq_of_mem_replicate hy']
      exact ⟨C.d, hρmem⟩
  · rw [Multiset.mem_singleton] at h
    rw [show z.1 = C.ρ from congrArg Prod.fst h]
    exact ⟨C.d, hρmem⟩

/-- A multiset listed by a function on a finite type. -/
private theorem enumerate {α : Type*} (s : Multiset α) :
    ∃ (r : ℕ) (f : Fin r → α), Finset.univ.val.map f = s :=
  ⟨s.toList.length, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

/-- An A-representation carried along an isomorphism of Weil groups. -/
private def move_A {V U : Type*} [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U]
    {n : ℕ} (e : V ≃ₜ* U) (ψ : ARep nonarchimedean V n) : ARep nonarchimedean U n := by
  let ι : ASource nonarchimedean U →* ASource nonarchimedean V :=
    { toFun := fun z => ((e.symm z.1.1, z.1.2), z.2)
      map_one' := by change ((e.symm 1, 1), 1) = ((1, 1), 1); rw [map_one]
      map_mul' := by
        intro x y
        change ((e.symm (x.1.1 * y.1.1), x.1.2 * y.1.2), x.2 * y.2) =
          ((e.symm x.1.1 * e.symm y.1.1, x.1.2 * y.1.2), x.2 * y.2)
        rw [map_mul] }
  refine ⟨ψ.val.comp ι, ⟨fun w => ψ.property.1.1 (e.symm w),
    ψ.property.1.2.1.comp e.symm.continuous, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨p, hp⟩ := ψ.property.1.2.2 i j
    refine ⟨p, fun d a => ?_⟩
    change (ψ.val ((e.symm 1, d), a)).val i j = _
    rw [map_one]
    exact hp d a
  · change IsCompact (closure (Set.range (aWeil ψ.val ∘ e.symm)))
    rw [e.symm.surjective.range_comp]
    exact ψ.property.2

private theorem move_A_apply {V U : Type*} [Group V] [TopologicalSpace V] [Group U]
    [TopologicalSpace U] {n : ℕ} (e : V ≃ₜ* U) (ψ : ARep nonarchimedean V n) (w : V)
    (d a : SL₂) : (move_A e ψ).val ((e w, d), a) = ψ.val ((w, d), a) := by
  change ψ.val ((e.symm (e w), d), a) = _
  rw [e.symm_apply_apply]

/-- The trace of a matrix read in other indices. -/
private theorem trace_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix m m ℂ) : Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact e.symm.sum_comp (fun i => M i i)

private theorem trace_arthurHom_one (y : SL₂) :
    Matrix.trace (GlobalGL.arthurHom 1 y).val = 1 := by
  rw [Matrix.trace]
  change ∑ i : Fin 1, GlobalGL.arthurEntry 1 y i i = 1
  rw [Fin.sum_univ_one]
  simp [GlobalGL.arthurEntry]

section Blocks
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The block `τ ⊠ S_a ⊠ S_b`, typed as a matrix. -/
private def blockMat {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+)
    (t : ASource nonarchimedean (weilSubgroup F E)) :
    Matrix ((Fin h × Fin a) × Fin b) ((Fin h × Fin a) × Fin b) ℂ :=
  arthurBlock τ a b t

/-- The block `τ ⊠ S_a ⊠ S_b` as a Kronecker product. -/
private theorem arthurBlock_eq {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (a b : ℕ+) (t : ASource nonarchimedean (weilSubgroup F E)) :
    blockMat τ a b t = ((τ.val (t.1.1, 1)).val ⊗ₖ
      (GlobalGL.arthurHom a t.1.2).val) ⊗ₖ (GlobalGL.arthurHom b t.2).val := by
  ext x y
  rfl

/-- The block `τ ⊠ S_a ⊠ S_b` is multiplicative. -/
private def arthurBlockHom {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (a b : ℕ+) : ASource nonarchimedean (weilSubgroup F E) →*
      Matrix ((Fin h × Fin a) × Fin b) ((Fin h × Fin a) × Fin b) ℂ where
  toFun := blockMat τ a b
  map_one' := by
    rw [arthurBlock_eq]
    change ((τ.val 1).val ⊗ₖ (GlobalGL.arthurHom a 1).val) ⊗ₖ
      (GlobalGL.arthurHom b 1).val = 1
    simp only [map_one, Units.val_one, Matrix.one_kronecker_one]
  map_mul' s t := by
    simp only [arthurBlock_eq]
    have hw : ((s * t).1.1, (1 : SL₂)) = (s.1.1, 1) * (t.1.1, 1) :=
      Prod.ext rfl (mul_one 1).symm
    rw [hw]
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- The block-diagonal sum of the blocks `τ j ⊠ S_(a j) ⊠ S_(b j)`, read through `σ`. -/
private def blockHom {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N) :
    AHom nonarchimedean (weilSubgroup F E) N :=
  (((Matrix.reindexAlgEquiv ℂ ℂ σ).toMonoidHom.comp
    (Matrix.blockDiagonal'RingHom _ ℂ).toMonoidHom).comp
      (MonoidHom.pi fun j => arthurBlockHom (τ j) (a j) (b j))).toHomUnits

private theorem blockHom_apply {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N)
    (t : ASource nonarchimedean (weilSubgroup F E)) :
    (blockHom τ a b σ t).val =
      Matrix.reindex σ σ (Matrix.blockDiagonal' fun j => blockMat (τ j) (a j) (b j) t) :=
  rfl

/-- The polynomial matrix entries of the Arthur factor. -/
private lemma algebraic_arthur (n : ℕ+) (i j : Fin n) :
    ∃ q : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ a : SL₂,
      GlobalGL.arthurEntry n a i j = MvPolynomial.eval (entries a) q := by
  let v (s : Fin 2) : Polynomial (MvPolynomial (Fin 2 × Fin 2) ℂ) :=
    Polynomial.C (MvPolynomial.X (0, s)) + Polynomial.C (MvPolynomial.X (1, s)) * Polynomial.X
  refine ⟨(v 0 ^ ((n : ℕ) - 1 - j.val) * v 1 ^ j.val).coeff i.val, fun a => ?_⟩
  rw [← Polynomial.coeff_map]
  simp [v, entries, GlobalGL.arthurEntry]

private theorem arthurEntry_one (n : ℕ+) (i j : Fin n) :
    GlobalGL.arthurEntry n 1 i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [← GlobalGL.arthurHom_apply, map_one, Units.val_one]

/-- The trivial representation, as an archimedean L-representation. -/
private def triv (X : Type*) [Group X] [TopologicalSpace X] (n : ℕ) :
    LRep archimedean X n := by
  refine ⟨1, fun _ => ?_, continuous_const, fun i j =>
    ⟨MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j), fun _ => ?_⟩⟩
  · change Module.End.IsSemisimple (Matrix.toLin' (1 : ComplexGL n).val)
    rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · rw [MvPolynomial.eval_C]
    rfl

/-- The Weil part of an L-representation, as an archimedean L-representation of the
same group. -/
private def weilPart {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) :
    LRep archimedean (weilSubgroup F E) h := by
  refine ⟨τ.val.comp (MonoidHom.inl _ SL₂), τ.property.1, τ.property.2.1, fun i j =>
    ⟨MvPolynomial.C ((1 : Matrix (Fin h) (Fin h) ℂ) i j), fun _ => ?_⟩⟩
  rw [MvPolynomial.eval_C]
  change (τ.val.comp (MonoidHom.inl _ SL₂) 1).val i j = _
  rw [map_one, Units.val_one]

private def blockEquiv (h a b : ℕ) : (Fin h × Fin a) × Fin b ≃ Fin (h * a * b) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The Weil part of the block `τ ⊠ S_a ⊠ S_b`. -/
private def weilBlock {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+) :
    LRep archimedean (weilSubgroup F E) (h * a * b) :=
  tensorL (tensorL (weilPart τ) (triv _ a)) (triv _ b)

private theorem weilBlock_apply {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (a b : ℕ+) (w : weilSubgroup F E) :
    ((weilBlock τ a b).val w).val = Matrix.reindex (blockEquiv h a b) (blockEquiv h a b)
      (blockMat τ a b ((w, 1), 1)) := by
  apply (Parameter.eq_reindex_iff _ _ _).2
  rintro ⟨⟨x₁, x₂⟩, x₃⟩ ⟨⟨y₁, y₂⟩, y₃⟩
  simp only [weilBlock, blockEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, id, Prod.map]
  rw [tensorL_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, tensorL_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (τ.val (w, 1)).val x₁ y₁ * (1 : Matrix (Fin a) (Fin a) ℂ) x₂ y₂ *
    (1 : Matrix (Fin b) (Fin b) ℂ) x₃ y₃ = (τ.val (w, 1)).val x₁ y₁ *
      GlobalGL.arthurEntry a 1 x₂ y₂ * GlobalGL.arthurEntry b 1 x₃ y₃
  rw [arthurEntry_one, arthurEntry_one]

private theorem blockDiagonal'_reindex {r : ℕ} {ι : Fin r → Type*} [∀ j, Fintype (ι j)]
    [∀ j, DecidableEq (ι j)] {n : Fin r → ℕ} (φ : ∀ j, ι j ≃ Fin (n j))
    (M : ∀ j, Matrix (ι j) (ι j) ℂ) :
    Matrix.blockDiagonal' (fun j => Matrix.reindex (φ j) (φ j) (M j)) =
      Matrix.reindex (Equiv.sigmaCongrRight φ) (Equiv.sigmaCongrRight φ)
        (Matrix.blockDiagonal' M) := by
  rw [Parameter.eq_reindex_iff]
  rintro ⟨j, x⟩ ⟨j', y⟩
  by_cases hj : j = j'
  · subst hj
    simp [Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

/-- On the Weil group the block-diagonal sum is an archimedean L-representation. -/
private theorem weil_blockHom {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N) :
    ∃ Φ : LRep archimedean (weilSubgroup F E) N,
      ∀ w, (Φ.val w).val = (blockHom τ a b σ ((w, 1), 1)).val := by
  obtain ⟨Φ, hΦ⟩ := directSumL (fun j => weilBlock (τ j) (a j) (b j))
    ((Equiv.sigmaCongrRight fun j => (blockEquiv (h j) (a j) (b j)).symm).trans σ)
  refine ⟨Φ, fun w => ?_⟩
  rw [hΦ, blockHom_apply]
  have hW : (Matrix.blockDiagonal' fun j => ((weilBlock (τ j) (a j) (b j)).val w).val) =
      Matrix.blockDiagonal' fun j => Matrix.reindex (blockEquiv (h j) (a j) (b j))
        (blockEquiv (h j) (a j) (b j)) (blockMat (τ j) (a j) (b j) ((w, 1), 1)) := by
    congr 1
    funext j
    exact weilBlock_apply _ _ _ w
  refine Eq.trans (congrArg (Matrix.reindex _ _) hW) ?_
  rw [blockDiagonal'_reindex, Parameter.reindex_reindex]
  congr 2 <;> ext ⟨j, x⟩ <;> simp

/-- The block-diagonal sum has polynomial entries on the special linear factors. -/
private theorem algebraic_blockHom {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N) :
    AlgebraicA (blockHom τ a b σ) := by
  intro i k
  obtain ⟨⟨j, x⟩, rfl⟩ := σ.surjective i
  obtain ⟨⟨j', y⟩, rfl⟩ := σ.surjective k
  by_cases hj : j = j'
  · subst hj
    obtain ⟨q₁, hq₁⟩ := algebraic_arthur (a j) x.1.2 y.1.2
    obtain ⟨q₂, hq₂⟩ := algebraic_arthur (b j) x.2 y.2
    refine ⟨MvPolynomial.C ((1 : Matrix (Fin (h j)) (Fin (h j)) ℂ) x.1.1 y.1.1) *
      MvPolynomial.rename (Prod.mk false) q₁ * MvPolynomial.rename (Prod.mk true) q₂,
      fun d a' => ?_⟩
    rw [blockHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply,
      σ.symm_apply_apply, Matrix.blockDiagonal'_apply_eq, map_mul, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    change ((τ j).val 1).val x.1.1 y.1.1 * GlobalGL.arthurEntry (a j) d x.1.2 y.1.2 *
      GlobalGL.arthurEntry (b j) a' x.2 y.2 =
        _ * MvPolynomial.eval (entries d) q₁ * MvPolynomial.eval (entries a') q₂
    rw [← hq₁, ← hq₂, map_one, Units.val_one]
  · refine ⟨0, fun d a' => ?_⟩
    rw [blockHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply,
      σ.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hj, map_zero]

/-- The block-diagonal sum of the blocks `τ j ⊠ S_(a j) ⊠ S_(b j)` as a representation. -/
private def blockPlus {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N) :
    GlobalGL.PlusRep nonarchimedean (weilSubgroup F E) N :=
  ⟨blockHom τ a b σ, by
    obtain ⟨Φ, hΦ⟩ := weil_blockHom τ a b σ
    have he : aWeil (blockHom τ a b σ) = lWeil Φ.val :=
      funext fun w => Units.ext (hΦ w).symm
    refine ⟨?_, ?_, algebraic_blockHom τ a b σ⟩
    · rw [he]
      exact Φ.property.1
    · rw [he]
      exact Φ.property.2.1⟩

private theorem trace_blockHom {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N)
    (t : ASource nonarchimedean (weilSubgroup F E)) :
    Matrix.trace (blockHom τ a b σ t).val =
      ∑ j, Matrix.trace (blockMat (τ j) (a j) (b j) t) := by
  rw [blockHom_apply, trace_reindex, Matrix.trace_blockDiagonal']

/-- The block-diagonal sum as a representation, with its matrices and its trace. -/
private theorem exists_blockPlus {r N : ℕ} {h : Fin r → ℕ}
    (τ : ∀ j, LRep nonarchimedean (weilSubgroup F E) (h j)) (a b : Fin r → ℕ+)
    (σ : (Σ j, (Fin (h j) × Fin (a j)) × Fin (b j)) ≃ Fin N) :
    ∃ P : GlobalGL.PlusRep nonarchimedean (weilSubgroup F E) N,
      (∀ t, (P.val t).val =
        Matrix.reindex σ σ (Matrix.blockDiagonal' fun j => blockMat (τ j) (a j) (b j) t)) ∧
      ∀ t, Matrix.trace (P.val t).val = ∑ j, Matrix.trace (blockMat (τ j) (a j) (b j) t) :=
  ⟨blockPlus τ a b σ, blockHom_apply τ a b σ, trace_blockHom τ a b σ⟩

/-- The Arthur factor `S_n` placed on the Deligne factor. -/
private def deligneFactor (n : ℕ+) : LRep nonarchimedean (weilSubgroup F E) n := by
  refine ⟨(GlobalGL.arthurHom n).comp (MonoidHom.snd _ SL₂), fun _ => ?_, ?_, fun i j => ?_⟩
  · change Module.End.IsSemisimple (Matrix.toLin' (GlobalGL.arthurHom n 1).val)
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · change Continuous fun _ : weilSubgroup F E => GlobalGL.arthurHom n 1
    exact continuous_const
  · obtain ⟨q, hq⟩ := algebraic_arthur n i j
    exact ⟨q, fun d => hq d⟩

private theorem bounded_const {X : Type*} {n : ℕ} (x : ComplexGL n) :
    BoundedOnWeil (fun _ : X => x) :=
  isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal Set.range_const_subset isClosed_singleton)

end Blocks

/-- Conjugation preserves relative compactness of the image. -/
private theorem bounded_of_conj {X : Type*} {N : ℕ} {r s : X → ComplexGL N} (g : ComplexGL N)
    (h : ∀ x, g * r x = s x * g) (hr : BoundedOnWeil r) : BoundedOnWeil s := by
  have hf : Continuous fun y : ComplexGL N => g * y * g⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hK := hr.image hf
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨x, rfl⟩
  refine ⟨r x, subset_closure ⟨x, rfl⟩, ?_⟩
  change g * r x * g⁻¹ = s x
  rw [h x, mul_inv_cancel_right]

section Conjugacy
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The restriction of a representation to the Weil-Deligne group. -/
private def restrictL {N : ℕ} (P : GlobalGL.PlusRep nonarchimedean (weilSubgroup F E) N) :
    LRep nonarchimedean (weilSubgroup F E) N :=
  ⟨restrictHom P.val, P.property.1, P.property.2.1, P.property.2.2.restrictHom⟩

/-- L-representations with equal traces are conjugate. -/
private theorem conjugateL {N : ℕ} (A B : LRep nonarchimedean (weilSubgroup F E) N)
    (h : ∀ t, Matrix.trace (A.val t).val = Matrix.trace (B.val t).val) :
    ∃ g : ComplexGL N, ∀ t, g.val * (A.val t).val = (B.val t).val * g.val := by
  have hs := (completeReducibility F E N).1
  have hc : (matrixObject A.val).representation.character =
      (matrixObject B.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (Matrix.toLin' (A.val t).val) =
      LinearMap.trace ℂ _ (Matrix.toLin' (B.val t).val)
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, h]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (hs A) (hs B) hc
  let L : LinearMap.GeneralLinearGroup ℂ (Fin N → ℂ) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let R : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ) := Matrix.toLinAlgEquiv'
  refine ⟨Units.map R.symm.toMonoidHom L, fun t => ?_⟩
  change R.symm L.val * _ = _ * R.symm L.val
  apply R.injective
  rw [map_mul, map_mul, R.apply_symm_apply]
  exact e.isIntertwining' t

/-- A-representations with equal traces are conjugate. -/
private theorem conjugateA {N : ℕ} (A B : ARep nonarchimedean (weilSubgroup F E) N)
    (h : ∀ t, Matrix.trace (A.val t).val = Matrix.trace (B.val t).val) :
    ∃ g : ComplexGL N, ∀ t, g.val * (A.val t).val = (B.val t).val * g.val := by
  have hs := (completeReducibility F E N).2
  have hc : (matrixObject A.val).representation.character =
      (matrixObject B.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (Matrix.toLin' (A.val t).val) =
      LinearMap.trace ℂ _ (Matrix.toLin' (B.val t).val)
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, h]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (hs A) (hs B) hc
  let L : LinearMap.GeneralLinearGroup ℂ (Fin N → ℂ) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let R : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ) := Matrix.toLinAlgEquiv'
  refine ⟨Units.map R.symm.toMonoidHom L, fun t => ?_⟩
  change R.symm L.val * _ = _ * R.symm L.val
  apply R.injective
  rw [map_mul, map_mul, R.apply_symm_apply]
  exact e.isIntertwining' t

/-- A representation with the traces of an A-representation is bounded on the Weil
group, hence conjugate to it. -/
private theorem conj_of_trace {N : ℕ} (ψ : ARep nonarchimedean (weilSubgroup F E) N)
    (P : GlobalGL.PlusRep nonarchimedean (weilSubgroup F E) N)
    (h : ∀ t, Matrix.trace (ψ.val t).val = Matrix.trace (P.val t).val) :
    ∃ g : ComplexGL N, ∀ t, g.val * (ψ.val t).val = (P.val t).val * g.val := by
  obtain ⟨g₁, hg₁⟩ := conjugateL (restrictL ⟨ψ.val, ψ.property.1⟩)
    (restrictL P) (fun t => h (t, 1))
  have hb : BoundedOnWeil (aWeil P.val) :=
    bounded_of_conj g₁ (fun w => Units.ext (hg₁ (weilIn nonarchimedean _ w))) ψ.property.2
  exact conjugateA ψ ⟨P.val, P.property, hb⟩ h

/-- An L-representation with the Weil-Deligne traces of an A-representation is bounded
on the Weil group. -/
private theorem bounded_of_trace {m n : ℕ} (hmn : m = n)
    (Z : ARep nonarchimedean (weilSubgroup F E) m) (τ : LRep nonarchimedean (weilSubgroup F E) n)
    (h : ∀ x, Matrix.trace (Z.val (x, 1)).val = Matrix.trace (τ.val x).val) :
    BoundedOnWeil (lWeil τ.val) := by
  subst hmn
  obtain ⟨g, hg⟩ := conjugateL (restrictL ⟨Z.val, Z.property.1⟩) τ h
  exact bounded_of_conj g (fun w => Units.ext (hg (weilIn nonarchimedean _ w))) Z.property.2

/-- An A-representation whose traces are the sums of the traces of the Arthur blocks of a
multiset `M` of labels is conjugate to the block-diagonal sum of these blocks, listed by an
enumeration of `M`. -/
private theorem blocks_of_trace {W : Type*} {N : ℕ} (dim : W → ℕ)
    (τ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (dim b)) (M : Multiset (W × ℕ+ × ℕ+))
    (ψ : ARep nonarchimedean (weilSubgroup F E) N)
    (hdeg : (M.map fun z => dim z.1 * (z.2.1 : ℕ) * (z.2.2 : ℕ)).sum = N)
    (htr : ∀ t, Matrix.trace (ψ.val t).val =
      (M.map fun z => Matrix.trace (blockMat (τ z.1) z.2.1 z.2.2 t)).sum) :
    ∃ (r : ℕ) (b : Fin r → W) (a e : Fin r → ℕ+)
      (σ : (Σ j, (Fin (dim (b j)) × Fin (a j)) × Fin (e j)) ≃ Fin N) (g : ComplexGL N),
      (∀ t, (g : Matrix (Fin N) (Fin N) ℂ) * (ψ.val t).val =
        Matrix.reindex σ σ (Matrix.blockDiagonal' fun j => blockMat (τ (b j)) (a j) (e j) t) *
          (g : Matrix (Fin N) (Fin N) ℂ)) ∧
      Finset.univ.val.map (fun j => (b j, (a j : ℕ), (e j : ℕ))) =
        M.map fun z => (z.1, (z.2.1 : ℕ), (z.2.2 : ℕ)) := by
  obtain ⟨r, f, hf⟩ := enumerate M
  have hcard : Fintype.card (Σ j : Fin r, (Fin (dim (f j).1) × Fin ((f j).2.1 : ℕ)) ×
      Fin ((f j).2.2 : ℕ)) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    rw [← hdeg, ← hf, Multiset.map_map]
    rfl
  obtain ⟨σ⟩ : Nonempty ((Σ j : Fin r, (Fin (dim (f j).1) × Fin ((f j).2.1 : ℕ)) ×
      Fin ((f j).2.2 : ℕ)) ≃ Fin N) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨blk, hblk₂⟩ :=
    exists_blockPlus (fun j => τ (f j).1) (fun j => (f j).2.1) (fun j => (f j).2.2) σ
  have htrace : ∀ t, Matrix.trace (ψ.val t).val = Matrix.trace (blk.val t).val := by
    intro t
    rw [htr t, hblk₂.2 t, Finset.sum_eq_multiset_sum, ← hf, Multiset.map_map]
    rfl
  obtain ⟨g, hg⟩ := conj_of_trace ψ blk htrace
  refine ⟨r, fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2, σ, g,
    fun t => ?_, ?_⟩
  · rw [hg t, hblk₂.1 t]
  · rw [← hf, Multiset.map_map]
    rfl

end Conjugacy

section Single
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem weil_only {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (htriv : ∀ y, τ.val (1, y) = 1) (x : weilSubgroup F E) (y : SL₂) :
    τ.val (x, y) = τ.val (x, 1) := by
  rw [show (x, y) = (x, (1 : SL₂)) * (1, y) from Prod.ext (mul_one x).symm (one_mul y).symm,
    map_mul, htriv, mul_one]

/-- An L-representation trivial on `SL₂` whose character on `W × SL₂ × {1}` is that of a
transported A-representation is bounded on the Weil group. -/
private theorem bounded_of_catalog {V' : Type*} [Group V'] [TopologicalSpace V'] {m h : ℕ}
    (hmh : m = h) (mv : V' ≃ₜ* weilSubgroup F E) (Z : ARep nonarchimedean V' m)
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (htriv : ∀ y, τ.val (1, y) = 1)
    (hZ : ∀ w d, Matrix.trace (Z.val ((w, d), 1)).val =
      Matrix.trace (arthurBlock τ 1 1 ((mv w, d), 1))) :
    BoundedOnWeil (lWeil τ.val) := by
  refine bounded_of_trace hmh (move_A mv Z) τ ?_
  rintro ⟨x, d⟩
  obtain ⟨w, rfl⟩ := mv.surjective x
  rw [move_A_apply, hZ w d]
  change Matrix.trace (blockMat τ 1 1 ((mv w, d), 1)) = _
  rw [arthurBlock_eq, Matrix.trace_kronecker, Matrix.trace_kronecker, trace_arthurHom_one,
    trace_arthurHom_one, mul_one, mul_one, weil_only τ htriv (mv w) d]

/-- A bounded block `τ ⊠ S_l ⊠ S₂` has a model as an A-representation. -/
private theorem single_block {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (htriv : ∀ y, τ.val (1, y) = 1) (hbd : BoundedOnWeil (lWeil τ.val)) (l : ℕ+) :
    ∃ (n : ℕ) (A : ARep nonarchimedean (weilSubgroup F E) n),
      SimConj (fun t => (A.val t).val) (arthurBlock τ l 2) := by
  let A₀ := GlobalGL.blockRep 2 (tensorL τ (deligneFactor (F := F) (E := E) l))
  have hA : BoundedOnWeil (aWeil A₀.val) :=
    boundedOnWeil_tensor (r := fun w => tensorGL (lWeil τ.val w, GlobalGL.arthurHom l 1))
      (s := fun _ => GlobalGL.arthurHom 2 1)
      (boundedOnWeil_tensor (r := lWeil τ.val) (s := fun _ => GlobalGL.arthurHom l 1)
        hbd (bounded_const _)) (bounded_const _)
  refine ⟨h * l * 2, ⟨A₀.val, A₀.property, hA⟩, blockEquiv _ _ _, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one]
  apply (Parameter.eq_reindex_iff _ _ _).2
  rintro ⟨⟨x₁, x₂⟩, x₃⟩ ⟨⟨y₁, y₂⟩, y₃⟩
  change (tensorGL ((tensorL τ (deligneFactor l)).val t.1,
    GlobalGL.arthurHom 2 t.2)).val (blockEquiv _ _ _ ((x₁, x₂), x₃))
      (blockEquiv _ _ _ ((y₁, y₂), y₃)) = arthurBlock τ l 2 t ((x₁, x₂), x₃) ((y₁, y₂), y₃)
  simp only [blockEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id,
    Prod.map]
  rw [tensorGL_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, tensorL_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (τ.val t.1).val x₁ y₁ * (GlobalGL.arthurHom l t.1.2).val x₂ y₂ *
    (GlobalGL.arthurHom 2 t.2).val x₃ y₃ = (τ.val (t.1.1, 1)).val x₁ y₁ *
      GlobalGL.arthurEntry l t.1.2 x₂ y₂ * GlobalGL.arthurEntry 2 t.2 x₃ y₃
  rw [← weil_only τ htriv t.1.1 t.1.2]
  rfl

end Single

theorem mixedInducing : MixedInducingStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J Λ S R W _ ok c C hC I dual hρ hg P hpres ρ htriv catalog
  obtain ⟨-, -, hm, -⟩ := hC
  have hpos : ∀ z ∈ c.X.φ₀, 0 < z.2 := fun z hz => c.blocks.length_pos hz
  have hρmem : (C.ρ, C.d) ∈ c.X.φ₀ := C.mem C.d le_rfl C.dt rfl
  have hshape : (swap (MixedShift.replacement c.X C dual hρ hg).blocks.residual).map
        (fun z => (z.1, (z.2.1 : ℕ), (z.2.2 : ℕ))) =
      ((MixedGamma.base C).filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) +
        {(C.ρ, 2, C.d - 1)} :=
    residual_shape C dual (c.X.block, c.X.D.factors.b) hρ hg hm hpos
  have hcls : ∀ z ∈ swap (MixedShift.replacement c.X C dual hρ hg).blocks.residual,
      ∃ n, (z.1, n) ∈ c.X.φ₀ :=
    residual_classes C dual (c.X.block, c.X.D.factors.b) hρ hg hm hpos
  obtain ⟨⟨ρ', hρ', htr⟩, -⟩ := hpres
  generalize ((c.T.field.atRank P.change.same).atRank P.p.same).move = mv at catalog ⊢
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : ARep nonarchimedean
      (weilSubgroup c.X.D.factors.F c.X.D.factors.E) P.p.residual.G.degree,
      ∀ w d a, ψ₀.val ((mv w, d), a) = ρ'.val ((w, d), a) :=
    ⟨move_A mv ρ', move_A_apply mv ρ'⟩
  have hdeg : ((swap (MixedShift.replacement c.X C dual hρ hg).blocks.residual).map
      fun z => c.X.dim z.1 * (z.2.1 : ℕ) * (z.2.2 : ℕ)).sum = P.p.residual.G.degree := by
    rw [swap, Multiset.map_map, P.degree, MixedReplacement.degree]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp_apply]
    ring
  have htrace : ∀ t, Matrix.trace (ψ₀.val t).val =
      ((swap (MixedShift.replacement c.X C dual hρ hg).blocks.residual).map
        fun z => Matrix.trace (blockMat (ρ z.1) z.2.1 z.2.2 t)).sum := by
    rintro ⟨⟨x, d⟩, a'⟩
    obtain ⟨w, rfl⟩ := mv.surjective x
    conv_lhs => rw [hψ₀ w d a', htr ((w, d), a'), P.inducing, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
    exact catalog z.1 (hcls z hz) z.2.1 z.2.2 w d a'
  obtain ⟨r, b, a, e, σ, g, hconj, hmap⟩ := blocks_of_trace c.X.dim ρ _ ψ₀ hdeg htrace
  refine ⟨ψ₀, ⟨ρ', hρ', fun w d a => by rw [hψ₀]⟩,
    ⟨r, b, a, e, σ, g, hconj, hmap.trans hshape⟩, ?_⟩
  have hdim : B.C.dim (I.block (C.ρ, 1, 1)) = c.X.dim C.ρ := by
    rw [I.dim C.ρ (Or.inr ⟨C.d, hρmem⟩) 1 1, PNat.one_coe, mul_one, mul_one]
  exact single_block (ρ C.ρ) (htriv C.ρ) (bounded_of_catalog hdim mv
    (B.block P.p.residual.G P.p.residual.field_eq (I.block (C.ρ, 1, 1))) (ρ C.ρ) (htriv C.ρ)
    fun w d => catalog C.ρ ⟨C.d, hρmem⟩ 1 1 w d 1) _

end Langlands.Endoscopy.CoTempered
