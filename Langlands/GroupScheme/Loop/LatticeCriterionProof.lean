import Langlands.GroupScheme.Loop.LatticeCriterion
import Langlands.GroupScheme.Loop.LatticeTruncationProof
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # The projectivity criterion in a finite window -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.GroupScheme.Loop
namespace Lattice

open PowerSeries

variable {r N : ℕ} {A : Type u} [CommRing A]

/-- Discard the first `d` coefficients in each column. -/
private def drop (d : ℕ) : (Fin r → PowerSeries A) →ₗ[A] (Fin r → PowerSeries A) where
  toFun x i := PowerSeries.mk fun n => coeff (n + d) (x i)
  map_add' x y := by ext i n; simp
  map_smul' a x := by ext i n; simp

private lemma drop_pow (d : ℕ) (x : Fin r → PowerSeries A) :
    drop d ((X ^ d : PowerSeries A) • x) = x := by
  ext i n
  simp [drop, smul_eq_mul, coeff_X_pow_mul]

private def first (d : ℕ) : (Fin r → PowerSeries A) →ₗ[A] (Fin r → Fin d → A) :=
  LinearMap.pi fun i => LinearMap.pi fun n => (coeff n.val).comp (LinearMap.proj i)

private def pad (d : ℕ) : (Fin r → Fin d → A) →ₗ[A] (Fin r → PowerSeries A) where
  toFun x i := PowerSeries.mk fun n => if h : n < d then x i ⟨n, h⟩ else 0
  map_add' x y := by ext i n; simp; split <;> simp
  map_smul' a x := by ext i n; simp

private lemma first_pow (d : ℕ) (x : Fin r → PowerSeries A) :
    first d ((X ^ d : PowerSeries A) • x) = 0 := by
  funext i n
  change coeff n.val (X ^ d * x i) = 0
  rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr n.isLt)]

private lemma pad_first (d : ℕ) (x : Fin r → PowerSeries A) :
    x - pad d (first d x) = (X ^ d : PowerSeries A) • drop d x := by
  ext i n
  by_cases h : n < d
  · simp [pad, first, h, smul_eq_mul, coeff_X_pow_mul', not_le.mpr h]
  · simp [pad, first, h, smul_eq_mul, coeff_X_pow_mul', le_of_not_gt h, drop]

/-- For a finite projective submodule containing a power of the parameter times
the free module, the quotient splits off a finite block of coefficients. -/
private lemma projective_quotient (M : Submodule (PowerSeries A) (Fin r → PowerSeries A))
    [Module.Finite (PowerSeries A) M] [Module.Projective (PowerSeries A) M]
    (d : ℕ) (h : ∀ x, (X ^ d : PowerSeries A) • x ∈ M) :
    Module.Projective A ((Fin r → PowerSeries A) ⧸ M) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (PowerSeries A) M
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  let j := (((X ^ d : PowerSeries A) •
    (LinearMap.id : (Fin r → PowerSeries A) →ₗ[PowerSeries A] _)).codRestrict M h)
  let l := (first (r := n) (A := A) d).comp ((i.comp j).restrictScalars A)
  have hl : M.restrictScalars A ≤ LinearMap.ker l := by
    intro x hx
    let y : M := ⟨x, hx⟩
    change first d (i ((X ^ d : PowerSeries A) • y)) = 0
    rw [map_smul, first_pow]
  let g := (M.mkQ.restrictScalars A).comp ((drop d).comp
    (((M.subtype.comp p).restrictScalars A).comp (pad d)))
  apply Module.Projective.of_split ((M.restrictScalars A).liftQ l hl) g
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := M.mkQ_surjective q
  change M.mkQ (drop d (p (pad d (first d (i (j x))))).val) = M.mkQ x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero M).mpr
  have hpj := congrArg p (pad_first d (i (j x)))
  rw [map_sub, map_smul, show p (i (j x)) = j x from DFunLike.congr_fun hi _] at hpj
  have he := congrArg (drop d ∘ M.subtype) hpj
  change drop d ((X ^ d : PowerSeries A) • x - (p _).val) =
    drop d ((X ^ d : PowerSeries A) • (p _).val) at he
  rw [map_sub, drop_pow, drop_pow] at he
  rw [← neg_sub]
  apply M.neg_mem
  rw [he]
  exact (p _).property

section Resolution

variable {Q : Type u} [AddCommGroup Q] [Module A Q] [Module (PowerSeries A) Q]
  [IsScalarTower A (PowerSeries A) Q]

private abbrev Induced (A Q : Type u) [CommRing A] [AddCommGroup Q] [Module A Q] :=
  PowerSeries A ⊗[A] Q

private def evaluate : Induced A Q →ₗ[PowerSeries A] Q :=
  (LinearMap.id : Q →ₗ[A] Q).liftBaseChange (PowerSeries A)

private def acting : Module.End (PowerSeries A) (Induced A Q) :=
  (((X : PowerSeries A) • (LinearMap.id : Q →ₗ[PowerSeries A] Q)).restrictScalars A).baseChange _

private def relation : Module.End (PowerSeries A) (Induced A Q) :=
  (X : PowerSeries A) • LinearMap.id - acting

private lemma relation_tmul (a : PowerSeries A) (q : Q) :
    relation (a ⊗ₜ[A] q) = (X * a) ⊗ₜ[A] q - a ⊗ₜ[A] ((X : PowerSeries A) • q) := rfl

private lemma evaluate_relation (z : Induced A Q) : evaluate (relation z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | tmul a q =>
    rw [relation_tmul, map_sub]
    change (X * a) • q - a • (X : PowerSeries A) • q = 0
    rw [mul_comm, mul_smul, sub_self]

private lemma relation_injective [Module.Flat A Q] (d : ℕ)
    (h : ∀ q : Q, (X ^ d : PowerSeries A) • q = 0) :
    Function.Injective (relation (A := A) (Q := Q)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have he : (X : PowerSeries A) • z = acting z := sub_eq_zero.mp hz
  have hpow (n : ℕ) : (X ^ n : PowerSeries A) • z =
      (acting ^ n : Module.End (PowerSeries A) (Induced A Q)) z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, he, ← map_smul, ih, pow_succ', Module.End.mul_apply]
  have hn : (acting ^ d : Module.End (PowerSeries A) (Induced A Q)) z = 0 := by
    clear hz he hpow
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, zero_add]
    | tmul a q =>
      have heq (n : ℕ) : (acting ^ n : Module.End (PowerSeries A) (Induced A Q)) (a ⊗ₜ[A] q) =
          a ⊗ₜ[A] ((X ^ n : PowerSeries A) • q) := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; rfl
      rw [heq, h, TensorProduct.tmul_zero]
  let f := ((X ^ d : PowerSeries A) • (LinearMap.id : PowerSeries A →ₗ[PowerSeries A] _)).restrictScalars A
  have hi : Function.Injective f := PowerSeries.X_pow_mul_injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := Q) f hi
  have hf (x : Induced A Q) : f.rTensor Q x = (X ^ d : PowerSeries A) • x := by
    induction x using TensorProduct.inductionOn with
    | tmul a q => rfl
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  rw [hf, hpow, hn, map_zero]

private lemma relation_mem (d : ℕ) (a : PowerSeries A) (q : Q)
    (h : (X ^ d : PowerSeries A) • q = 0) :
    a ⊗ₜ[A] q - 1 ⊗ₜ[A] (a • q) ∈ LinearMap.range relation := by
  induction d generalizing q a with
  | zero => simp only [pow_zero, one_smul] at h; simp [h]
  | succ d ih =>
    let b : PowerSeries A := PowerSeries.mk fun p => coeff (p + 1) a
    let c := constantCoeff a
    have ha : a = X * b + C c := eq_X_mul_shift_add_const a
    rw [pow_succ, mul_smul] at h
    obtain ⟨y, hy⟩ := ih b ((X : PowerSeries A) • q) h
    refine ⟨b ⊗ₜ[A] q + y, ?_⟩
    rw [map_add, hy, relation_tmul, sub_add_sub_cancel, ha, TensorProduct.add_tmul,
      add_smul, TensorProduct.tmul_add, mul_comm X b, mul_smul]
    have hc : C c ⊗ₜ[A] q = (1 : PowerSeries A) ⊗ₜ[A] (C c • q) := by
      change (algebraMap A (PowerSeries A) c) ⊗ₜ[A] q =
        (1 : PowerSeries A) ⊗ₜ[A] (algebraMap A (PowerSeries A) c • q)
      rw [IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [hc, add_sub_add_right_eq_sub]

private lemma relation_exact (d : ℕ) (h : ∀ q : Q, (X ^ d : PowerSeries A) • q = 0)
    (z : Induced A Q) (hz : evaluate z = 0) : z ∈ LinearMap.range relation := by
  have he : z - (1 : PowerSeries A) ⊗ₜ[A] evaluate z ∈ LinearMap.range relation := by
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a q => exact relation_mem d a q (h q)
    | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
  simpa [hz] using he

end Resolution

/-- Compare a finite projective resolution of a quotient with its presentation
by a finite free module. -/
private lemma compare_resolution {R D F : Type u} [CommRing R]
    [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D]
    [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Projective R F]
    (M : Submodule R D) (g : F →ₗ[R] F) (e : F →ₗ[R] D ⧸ M)
    (hi : Function.Injective g) (hs : Function.Surjective e)
    (hz : ∀ y, e (g y) = 0) (he : ∀ y, e y = 0 → y ∈ LinearMap.range g) :
    Module.Finite R M ∧ Module.Projective R M := by
  obtain ⟨i, hi'⟩ := Module.projective_lifting_property e M.mkQ hs
  obtain ⟨p, hp⟩ := Module.projective_lifting_property M.mkQ e M.mkQ_surjective
  have hi'' (x) : e (i x) = M.mkQ x := DFunLike.congr_fun hi' x
  have hp' (y) : M.mkQ (p y) = e y := DFunLike.congr_fun hp y
  let j : M →ₗ[R] LinearMap.range g := (i.comp M.subtype).codRestrict _ fun x =>
    he (i x.val) (by rw [hi'']; exact (Submodule.Quotient.mk_eq_zero M).mpr x.property)
  let t := LinearEquiv.ofInjective g hi
  let s := M.subtype.prod (t.symm.toLinearMap.comp j)
  let f : D × F →ₗ[R] M :=
    ((LinearMap.id - p.comp i).coprod (p.comp g)).codRestrict M (by
      rintro ⟨x, y⟩
      apply (Submodule.Quotient.mk_eq_zero M).mp
      change M.mkQ (x - p (i x) + p (g y)) = 0
      rw [map_add, map_sub, hp', hp', hi'', hz, sub_self, zero_add])
  have hf (x : M) : f (s x) = x := by
    apply Subtype.ext
    change x.val - p (i x.val) + p (g (t.symm (j x))) = x.val
    have ht : g (t.symm (j x)) = i x.val := congrArg Subtype.val (t.apply_symm_apply (j x))
    rw [ht, sub_add_cancel]
  exact ⟨Module.Finite.of_surjective f (fun x => ⟨s x, hf x⟩),
    Module.Projective.of_split s f (LinearMap.ext hf)⟩

private lemma projective_submodule (M : Submodule (PowerSeries A) (Fin r → PowerSeries A))
    [Module.Finite A ((Fin r → PowerSeries A) ⧸ M)]
    [Module.Projective A ((Fin r → PowerSeries A) ⧸ M)]
    (d : ℕ) (h : ∀ x, (X ^ d : PowerSeries A) • x ∈ M) :
    Module.Finite (PowerSeries A) M ∧ Module.Projective (PowerSeries A) M := by
  have hn (q : (Fin r → PowerSeries A) ⧸ M) : (X ^ d : PowerSeries A) • q = 0 := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective q
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero M).mpr (h x)
  apply compare_resolution M relation evaluate (relation_injective d hn) _
    evaluate_relation (relation_exact d hn)
  exact fun q => ⟨1 ⊗ₜ[A] q, one_smul (PowerSeries A) q⟩

/-- Shifting the disc to the upper bound gives a free module presentation of
the quotient of the coefficient window. -/
private lemma disc_presentation {L : DiscSubmodule r A} (h : HasBounds N L) :
    ∃ M : Submodule (PowerSeries A) (Fin r → PowerSeries A),
      (∀ x, (X ^ (N + N) : PowerSeries A) • x ∈ M) ∧
      Nonempty (M ≃ₗ[PowerSeries A] L) ∧
      Nonempty (((Fin r → PowerSeries A) ⧸ M) ≃ₗ[A] ((Index r N → A) ⧸ truncate N L)) := by
  let f := (translate r A (-(N : ℤ))).comp (includeDisc r A)
  have hf : Function.Injective f := by
    intro x y hxy
    have hi : includeDisc r A x = includeDisc r A y := by
      simpa only [f, LinearMap.comp_apply, translate_neg] using congrArg (translate r A N) hxy
    exact funext fun i => HahnSeries.ofPowerSeries_injective (congrFun hi i)
  have hr : LinearMap.range f = band r A (-(N : ℤ)) := by
    rw [band, standard, ← LinearMap.range_comp]
  let M := L.comap f
  have hu (x) : f x ∈ band r A (-(N : ℤ)) := hr ▸ LinearMap.mem_range_self f x
  refine ⟨M, ?_, ⟨Submodule.comap_equiv_self_of_inj_of_le hf (hr.symm ▸ (bounds_iff.mp h).2)⟩, ?_⟩
  · intro x
    change f _ ∈ L
    rw [map_smul, ← translate_nat]
    apply (bounds_iff.mp h).1
    apply mem_band_iff.mpr
    intro i k hk
    rw [translate_coeff]
    exact mem_band_iff.mp (hu x) _ _ (by omega)
  · let q := (truncate N L).mkQ.comp ((block r N A).comp (f.restrictScalars A))
    have hq : Function.Surjective q := by
      intro z
      obtain ⟨v, rfl⟩ := (truncate N L).mkQ_surjective z
      obtain ⟨x, hx, rfl⟩ := block_surjective v
      rw [← hr] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, rfl⟩
    have hk : M.restrictScalars A = LinearMap.ker q := by
      ext x
      change f x ∈ L ↔ (truncate N L).mkQ (block r N A (f x)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx => ⟨f x, hx, rfl⟩, mem_of_block_mem h (hu x)⟩
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)⟩

end Lattice

/-- A bounded disc submodule is a lattice precisely when its coefficient quotient
is projective over the test ring. -/
theorem latticeCriterion : LatticeCriterionStatement.{u} := by
  intro r N A _ L h
  obtain ⟨M, hm, ⟨e⟩, ⟨q⟩⟩ := Lattice.disc_presentation h
  constructor
  · intro hl
    have := hl.finite
    have := hl.projective
    have := Module.Finite.equiv e.symm
    have := Module.Projective.of_equiv' e.symm
    have := Lattice.projective_quotient M (N + N) hm
    exact Module.Projective.of_equiv' q
  · intro hp
    have := Module.Finite.equiv q.symm
    have := Module.Projective.of_equiv' q.symm
    obtain ⟨_, _⟩ := Lattice.projective_submodule M (N + N) hm
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e, h.full⟩

end Langlands.GroupScheme.Loop
