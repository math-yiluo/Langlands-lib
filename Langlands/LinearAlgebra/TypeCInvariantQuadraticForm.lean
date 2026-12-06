import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SymplecticModel
import Langlands.Covering.Dual.CorootScale
import Langlands.LinearAlgebra.RootDatumSimpleCorootEquiv
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Weyl-invariant quadratic forms in type `C`

Let `P : RootDatum I X Y` be a reduced root datum with finitely many roots whose coroots span
`Y`, and let `b` be a base whose simple roots are numbered by `e : b.support ≃ Fin (r + 1)` so
that `P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)` on simple roots. In Mathlib's
convention for `CartanMatrix.C` the simple root numbered `Fin.last r` is the long one. The
theorem `classification` states:

1. for every integer `m` there is exactly one integral quadratic form on `Y` invariant under all
   coreflections whose value at the coroot of the long simple root is `m`;
2. every such form `Q` takes the value `Q(α_last^∨)` at the coroot of each root all of whose
   pairings `⟨α_i, α_j^∨⟩` are even, and the value `2 Q(α_last^∨)` at the coroot of each root
   with an odd pairing.

These are the values `Q(α^∨) = 1` at long and `Q(α^∨) = 2` at short roots of the form that
W. T. Gan and F. Gao use for `Sp_{2r}` (Astérisque 398 (2018), §16.1.2 and §16.3).

The proof works on the root datum alone.

* `coroot_value_mul_pairing`: for an invariant form, symmetry of the polar form `B` together with
  `B(α_i^∨, y) = Q(α_i^∨) ⟨α_i, y⟩` (`polarBilin_coroot`) gives
  `Q(α_i^∨) ⟨α_i, α_j^∨⟩ = Q(α_j^∨) ⟨α_j, α_i^∨⟩`. Along the chain of the Dynkin diagram this
  determines the values at the simple coroots: `Q(α_i^∨) = weight (e i) * Q(α_last^∨)` with
  `weight` equal to `1` at the long node and `2` elsewhere (`coroot_value_simple`).
* Uniqueness (`eq_zero_of_simple_coroot`): the simple coroots form a basis of `Y`
  (`simpleCorootBasis`), so an invariant form vanishing at them has zero polar form and vanishes.
* Existence (`standardForm`): the quadratic form of the bilinear form with upper triangular
  matrix `triangularMatrix` on the simple coroots has the prescribed values and polar form
  `weight (e i) * C (e i) (e j)`; it is invariant under the simple coreflections
  (`coreflection_invariant_of_polarBilin`) and hence under all coreflections, since every root is
  conjugate to a simple root under the simple reflections (`coreflection_invariant_of_simple`,
  by `RootPairing.Base.induction_reflect`).
* For the coroot values at all roots, `rootClass_simple` uses `cartanC_long_even`,
  `even_pairing_of_simple`, and `cartanC_short_odd` for the pairings of the simple roots.
  The resulting property `RootClass` is preserved by reflections, so it holds for all roots
  by `rootClass`.
-/

noncomputable section

universe u

open Module

set_option autoImplicit false

namespace Langlands.LinearAlgebra.TypeCInvariantQuadraticForm

open Langlands.Covering.Dual Langlands.RootDatumSimpleCorootEquiv
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
  (cartanC_long_even cartanC_short_odd even_pairing_of_simple)

section Cartan

/-- The weight of a node of the Dynkin diagram of `C_{r+1}`: `1` at the long node `Fin.last r`
and `2` at the short nodes. -/
def weight {r : ℕ} (t : Fin (r + 1)) : ℤ :=
  if t = Fin.last r then 1 else 2

theorem weight_last (r : ℕ) : weight (Fin.last r) = 1 := by
  simp [weight]

theorem weight_of_ne_last {r : ℕ} {t : Fin (r + 1)} (ht : t ≠ Fin.last r) : weight t = 2 := by
  simp [weight, ht]

/-- The diagonal matrix of weights symmetrizes the Cartan matrix of type `C_{r+1}`. -/
theorem weight_mul_C_comm {r : ℕ} (t s : Fin (r + 1)) :
    weight t * CartanMatrix.C (r + 1) t s = weight s * CartanMatrix.C (r + 1) s t := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨s, hs⟩ := s
  simp only [weight, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

/-- A short node of the Dynkin diagram of `C_{r+1}` pairs to `-1` with the next node. -/
theorem C_succ {r : ℕ} (t : ℕ) (ht : t + 1 < r + 1) :
    CartanMatrix.C (r + 1) ⟨t, by omega⟩ ⟨t + 1, ht⟩ = -1 := by
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- A function on the nodes of `C_{r+1}` with `v t * C t s = v s * C s t` for all `t`, `s` is
`weight t` times its value at the long node. -/
theorem eq_weight_mul_of_mul_C_comm {r : ℕ} (v : Fin (r + 1) → ℤ)
    (hv : ∀ t s, v t * CartanMatrix.C (r + 1) t s = v s * CartanMatrix.C (r + 1) s t)
    (t : Fin (r + 1)) : v t = weight t * v (Fin.last r) := by
  suffices h : ∀ d : ℕ, ∀ t : Fin (r + 1), t.val + d = r → v t = weight t * v (Fin.last r) by
    exact h (r - t.val) t (by omega)
  intro d
  induction d with
  | zero =>
    intro t ht
    have : t = Fin.last r := Fin.ext (by simpa using ht)
    subst this
    simp [weight_last]
  | succ d ih =>
    intro t ht
    obtain ⟨t, htr⟩ := t
    change t + (d + 1) = r at ht
    have hlt : t + 1 < r + 1 := by omega
    have hs := ih ⟨t + 1, hlt⟩ (by change t + 1 + d = r; omega)
    have hrel := hv ⟨t, htr⟩ ⟨t + 1, hlt⟩
    have hsym := weight_mul_C_comm (r := r) ⟨t, htr⟩ ⟨t + 1, hlt⟩
    rw [C_succ t hlt] at hrel hsym
    have hwt : weight (⟨t, htr⟩ : Fin (r + 1)) = 2 :=
      weight_of_ne_last (by rw [Ne, Fin.ext_iff, Fin.val_last]; change ¬t = r; omega)
    rw [hwt] at hsym ⊢
    rw [hs] at hrel
    linear_combination -hrel + v (Fin.last r) * hsym

end Cartan

section RootDatum

variable {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)

/-- If a quadratic form is invariant under the coreflections at `i` and `j`, then
`Q(α_i^∨) ⟨α_i, α_j^∨⟩ = Q(α_j^∨) ⟨α_j, α_i^∨⟩`. -/
theorem coroot_value_mul_pairing (Q : QuadraticForm ℤ Y) {i j : I}
    (hi : ∀ y, Q (P.coreflection i y) = Q y) (hj : ∀ y, Q (P.coreflection j y) = Q y) :
    Q (P.coroot i) * P.pairing i j = Q (P.coroot j) * P.pairing j i := by
  have h1 := polarBilin_coroot P Q i hi (P.coroot j)
  have h2 := polarBilin_coroot P Q j hj (P.coroot i)
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply, h2, P.root'_coroot_eq_pairing,
    P.root'_coroot_eq_pairing] at h1
  exact h1.symm

/-- A quadratic form whose polar form satisfies `B(α_i^∨, y) = Q(α_i^∨) ⟨α_i, y⟩` is invariant
under the coreflection at `i`. -/
theorem coreflection_invariant_of_polarBilin (Q : QuadraticForm ℤ Y) (i : I)
    (h : ∀ y, Q.polarBilin (P.coroot i) y = Q (P.coroot i) * P.root' i y) (y : Y) :
    Q (P.coreflection i y) = Q y := by
  have hp : QuadraticMap.polar Q y (P.coroot i) = Q (P.coroot i) * P.root' i y := by
    rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, h]
  have e1 : Q (P.coreflection i y) =
      QuadraticMap.polar Q y (-(P.root' i y • P.coroot i)) + Q y +
        Q (-(P.root' i y • P.coroot i)) := by
    rw [P.coreflection_apply, QuadraticMap.polar, sub_eq_add_neg]
    ring
  rw [e1, QuadraticMap.map_neg, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right, hp,
    QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The coreflection at a reflected root is the conjugate coreflection. -/
theorem coreflection_reflectionPerm (i j : I) :
    P.coreflection (P.reflectionPerm j i) =
      P.coreflection j * P.coreflection i * P.coreflection j :=
  P.flip.reflection_reflectionPerm

variable (b : P.Base)

/-- A quadratic form invariant under the simple coreflections of a base is invariant under all
coreflections. -/
theorem coreflection_invariant_of_simple [Finite I] [P.IsReduced] (Q : QuadraticForm ℤ Y)
    (hQ : ∀ i ∈ b.support, ∀ y, Q (P.coreflection i y) = Q y) (i : I) (y : Y) :
    Q (P.coreflection i y) = Q y := by
  revert y
  refine b.induction_reflect i ?_ hQ ?_
  · intro i hi y
    rw [coreflection_reflectionPerm, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hi, hi, hi]
  · intro i j hi hj y
    rw [coreflection_reflectionPerm, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hQ j hj, hi,
      hQ j hj]

/-- An invariant quadratic form vanishing at the simple coroots of a base vanishes when the
coroots span. -/
theorem eq_zero_of_simple_coroot (hP : P.corootSpan ℤ = ⊤) (D : QuadraticForm ℤ Y)
    (hD : ∀ (i : I) (y : Y), D (P.coreflection i y) = D y)
    (h0 : ∀ i : b.support, D (P.coroot i) = 0) : D = 0 := by
  have hpol : D.polarBilin = 0 := by
    apply (simpleCorootBasis b hP).ext
    intro i
    ext y
    simp [polarBilin_coroot P D i (hD i), h0 i]
  ext y
  have h2 : QuadraticMap.polar D y y = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, hpol]
    rfl
  have := QuadraticMap.polar_self D y
  rw [h2, two_nsmul] at this
  simp only [zero_apply]
  omega

/-- The class of a root `i` for a value `m`: either `Q(α_i^∨) = m` and all pairings
`⟨α_i, α_j^∨⟩` are even, or `Q(α_i^∨) = 2 m` and some pairing is odd. -/
def RootClass (Q : QuadraticForm ℤ Y) (m : ℤ) (i : I) : Prop :=
  (Q (P.coroot i) = m ∧ ∀ j : I, Even (P.pairing i j)) ∨
    (Q (P.coroot i) = 2 * m ∧ ∃ j : I, Odd (P.pairing i j))

/-- The class of a root is preserved by the reflection in a root whose coreflection fixes `Q`. -/
theorem rootClass_reflectionPerm (Q : QuadraticForm ℤ Y) (m : ℤ) {i j : I}
    (hj : ∀ y, Q (P.coreflection j y) = Q y) (h : RootClass P Q m i) :
    RootClass P Q m (P.reflectionPerm j i) := by
  have hv : Q (P.coroot (P.reflectionPerm j i)) = Q (P.coroot i) := by
    rw [P.coroot_reflectionPerm, hj]
  have hpair (k : I) : P.pairing (P.reflectionPerm j i) k = P.pairing i (P.reflectionPerm j k) :=
    (P.pairing_reflectionPerm j i k).symm
  unfold RootClass
  simp only [hv, hpair]
  rcases h with ⟨h1, h2⟩ | ⟨h1, k, hk⟩
  · exact Or.inl ⟨h1, fun k => h2 _⟩
  · refine Or.inr ⟨h1, P.reflectionPerm j k, ?_⟩
    rwa [P.reflectionPerm_self]

variable {r : ℕ} (e : b.support ≃ Fin (r + 1))

section Standard

/-- The upper triangular matrix of a bilinear form in the simple coroot basis ordered by `e`.
The associated invariant quadratic form of type `C_{r+1}` takes value `1` at the coroot of
the long simple root. The diagonal entries are the node weights, and the entries above the
diagonal are `weight (e i) * C (e i) (e j)`. -/
def triangularMatrix : Matrix b.support b.support ℤ := fun i j =>
  if e i < e j then weight (e i) * CartanMatrix.C (r + 1) (e i) (e j)
  else if e i = e j then weight (e i) else 0

variable (hP : P.corootSpan ℤ = ⊤)

/-- The bilinear form on `Y` with matrix `triangularMatrix b e` in the basis of simple
coroots. -/
def triangularBilin : LinearMap.BilinForm ℤ Y :=
  (simpleCorootBasis b hP).constr ℤ fun i =>
    (simpleCorootBasis b hP).constr ℤ fun j => triangularMatrix P b e i j

theorem triangularBilin_coroot (i j : b.support) :
    triangularBilin P b e hP (P.coroot i) (P.coroot j) = triangularMatrix P b e i j := by
  rw [← simpleCorootBasis_apply b hP i, ← simpleCorootBasis_apply b hP j, triangularBilin,
    Basis.constr_basis, Basis.constr_basis]

/-- The invariant quadratic form of type `C_{r+1}` with value `1` at the coroot of the long simple
root, defined as the quadratic form of `triangularBilin`. -/
def standardForm : QuadraticForm ℤ Y :=
  LinearMap.BilinMap.toQuadraticMap (triangularBilin P b e hP)

theorem standardForm_coroot (i : b.support) :
    standardForm P b e hP (P.coroot i) = weight (e i) := by
  rw [standardForm, LinearMap.BilinMap.toQuadraticMap_apply, triangularBilin_coroot]
  simp [triangularMatrix]

theorem polar_standardForm_coroot (i j : b.support) :
    QuadraticMap.polar (standardForm P b e hP) (P.coroot i) (P.coroot j) =
      weight (e i) * CartanMatrix.C (r + 1) (e i) (e j) := by
  rw [standardForm, LinearMap.BilinMap.polar_toQuadraticMap, triangularBilin_coroot,
    triangularBilin_coroot]
  rcases lt_trichotomy (e i) (e j) with h | h | h
  · have h1 : triangularMatrix P b e j i = 0 := by
      simp [triangularMatrix, lt_asymm h, (ne_of_lt h).symm]
    rw [h1, add_zero]
    simp [triangularMatrix, h]
  · have hij : i = j := e.injective h
    subst hij
    simp [triangularMatrix]
    ring
  · have h1 : triangularMatrix P b e i j = 0 := by
      simp [triangularMatrix, lt_asymm h, (ne_of_lt h).symm]
    rw [h1, zero_add, ← weight_mul_C_comm]
    simp [triangularMatrix, h]

end Standard

variable (hC : ∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j))
include hC

/-- The values of an invariant quadratic form at the simple coroots: `Q(α_i^∨)` is the weight
of the node of `i` times `Q(α_{last}^∨)`. -/
theorem coroot_value_simple (Q : QuadraticForm ℤ Y)
    (hQ : ∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) (i : b.support) :
    Q (P.coroot i) = weight (e i) * Q (P.coroot (e.symm (Fin.last r))) := by
  have key := eq_weight_mul_of_mul_C_comm (fun t => Q (P.coroot (e.symm t))) (fun t s => by
    have := coroot_value_mul_pairing P Q (hQ (e.symm t)) (hQ (e.symm s))
    rwa [hC, hC, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this) (e i)
  simpa using key

variable (hP : P.corootSpan ℤ = ⊤)
include hP

/-- The polar form of `standardForm` satisfies `B(α_i^∨, y) = Q(α_i^∨) ⟨α_i, y⟩` at every
simple coroot. -/
theorem polarBilin_standardForm_coroot (i : b.support) (y : Y) :
    (standardForm P b e hP).polarBilin (P.coroot i) y =
      standardForm P b e hP (P.coroot i) * P.root' i y := by
  have h : (standardForm P b e hP).polarBilin (P.coroot i) =
      standardForm P b e hP (P.coroot i) • P.root' i := by
    apply (simpleCorootBasis b hP).ext
    intro j
    rw [simpleCorootBasis_apply, QuadraticMap.polarBilin_apply_apply, polar_standardForm_coroot,
      LinearMap.smul_apply, P.root'_coroot_eq_pairing, hC, standardForm_coroot, smul_eq_mul]
  rw [h, LinearMap.smul_apply, smul_eq_mul]

/-- `standardForm` is invariant under all coreflections. -/
theorem standardForm_coreflection [Finite I] [P.IsReduced] (i : I) (y : Y) :
    standardForm P b e hP (P.coreflection i y) = standardForm P b e hP y := by
  refine coreflection_invariant_of_simple P b _ (fun j hj y => ?_) i y
  exact coreflection_invariant_of_polarBilin P _ j
    (polarBilin_standardForm_coroot P b e hC hP ⟨j, hj⟩) y

/-- Every simple root lies in the class given by `Q(α_{last}^∨)`. -/
theorem rootClass_simple (Q : QuadraticForm ℤ Y)
    (hQ : ∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) (i : b.support) :
    RootClass P Q (Q (P.coroot (e.symm (Fin.last r)))) i := by
  by_cases ht : e i = Fin.last r
  · left
    have hi : i = e.symm (Fin.last r) := by rw [← ht, Equiv.symm_apply_apply]
    have hlast : (e i).val + 1 = r + 1 := by rw [ht, Fin.val_last]
    have hsimple : ∀ d : b.support, Even (P.pairing (i : I) d) :=
      cartanC_long_even (P := P) (b := b) e hC i hlast
    exact ⟨by rw [hi], even_pairing_of_simple (P := P) (b := b) (β := (i : I)) hP hsimple⟩
  · right
    refine ⟨by rw [coroot_value_simple P b e hC Q hQ i, weight_of_ne_last ht], ?_⟩
    have hlt : (e i).val + 1 < r + 1 := by
      have h1 := (e i).isLt
      have h2 : (e i).val ≠ r := fun h => ht (Fin.ext h)
      omega
    obtain ⟨d, hd⟩ := cartanC_short_odd (P := P) (b := b) e hC i hlt
    exact ⟨d.val, hd⟩

/-- Every root lies in the class given by `Q(α_{last}^∨)`. -/
theorem rootClass [Finite I] [P.IsReduced] (Q : QuadraticForm ℤ Y)
    (hQ : ∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) (i : I) :
    RootClass P Q (Q (P.coroot (e.symm (Fin.last r)))) i := by
  refine b.induction_reflect i (fun i h => rootClass_reflectionPerm P Q _ (hQ i) h)
    (fun i hi => rootClass_simple P b e hC hP Q hQ ⟨i, hi⟩)
    (fun i j h _ => rootClass_reflectionPerm P Q _ (hQ j) h)

/-- **Weyl-invariant quadratic forms in type `C_{r+1}`.** For every integer `m` exactly one
integral quadratic form invariant under all coreflections takes the value `m` at the coroot of
the long simple root; and every invariant form `Q` takes the value `Q(α_last^∨)` at the coroot of
a root whose pairings are all even, and `2 Q(α_last^∨)` at the coroot of a root with an odd
pairing. -/
theorem classification [Finite I] [P.IsReduced] :
    (∀ m : ℤ, ∃! Q : QuadraticForm ℤ Y,
        (∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) ∧
          Q (P.coroot (e.symm (Fin.last r))) = m) ∧
    ∀ Q : QuadraticForm ℤ Y, (∀ (i : I) (y : Y), Q (P.coreflection i y) = Q y) →
      ∀ i : I,
        ((∀ j : I, Even (P.pairing i j)) →
            Q (P.coroot i) = Q (P.coroot (e.symm (Fin.last r)))) ∧
        ((∃ j : I, Odd (P.pairing i j)) →
            Q (P.coroot i) = 2 * Q (P.coroot (e.symm (Fin.last r)))) := by
  have hinv := standardForm_coreflection P b e hC hP
  refine ⟨fun m => ⟨m • standardForm P b e hP, ⟨fun i y => ?_, ?_⟩, ?_⟩, fun Q hQ i => ?_⟩
  · rw [smul_apply, smul_apply, hinv]
  · rw [smul_apply, standardForm_coroot, Equiv.apply_symm_apply, weight_last,
      smul_eq_mul, mul_one]
  · rintro Q ⟨hQ, hQm⟩
    refine sub_eq_zero.mp (eq_zero_of_simple_coroot P b hP _ (fun i y => ?_) fun i => ?_)
    · rw [sub_apply, sub_apply, hQ, smul_apply,
        smul_apply, hinv]
    · rw [sub_apply, coroot_value_simple P b e hC Q hQ i, hQm,
        smul_apply, standardForm_coroot, smul_eq_mul, mul_comm, sub_self]
  · rcases rootClass P b e hC hP Q hQ i with ⟨h1, h2⟩ | ⟨h1, k, hk⟩
    · exact ⟨fun _ => h1, fun ⟨j, hj⟩ => absurd (h2 j) (Int.not_even_iff_odd.mpr hj)⟩
    · exact ⟨fun hev => absurd (hev k) (Int.not_even_iff_odd.mpr hk), fun _ => h1⟩

end RootDatum

end Langlands.LinearAlgebra.TypeCInvariantQuadraticForm
