import Langlands.Covering.Dual.ModifiedDualGroup
import Langlands.GroupScheme.SymplecticMatrix.TypeCPinning
import Langlands.GroupScheme.Reductive.SpecialLinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Modified root data and dual groups of the worked covering instances

For a root datum `P` with cocharacters `Y`, a Weyl-invariant quadratic form `Q` on `Y` and a
degree `n > 0`, the modified root datum has cocharacters `Y_{Q,n}`, coroots `nᵢ αᵢ∨` and roots
`αᵢ / nᵢ` (module `Langlands.Covering.Dual.ModifiedRootDatum`), and the dual group of the cover
is the pinned split group of its dual (module `Langlands.Covering.Dual.ModifiedDualGroup`).

* Two general criteria. If `Y_{Q,n} = nY` and `gcd(n, Q(αᵢ∨)) = 1` for every root, then
  `y ↦ ny` is an equivalence of `P` with the modified datum (`ModifiedRootDatumScaleStatement`).
  If every `x ∈ X` has a unique `y ∈ Y` with `B_Q(y, z) = n ⟨x, z⟩` for all `z`, and
  `0 < Q(αᵢ∨)` divides `n` for every root, then the modified datum is equivalent to the dual
  datum `P.flip` (`ModifiedRootDatumPolarStatement`).
* Two transfers to dual groups. When the modified datum is equivalent to `P`, the dual group of
  the cover is the dual group of the cover of degree one (`ModifiedDualGroupOfEquivStatement`);
  when it is equivalent to `P.flip`, the dual group of the cover is a pinned group with root
  datum `P` (`ModifiedDualGroupOfFlipEquivStatement`).
* Type `C_{r+1}` (`Sp_{2r+2}`, and `SL₂ = Sp₂` for `r = 0`) with `Q = 1` at the coroot of the
  long simple root: for odd `n` the modified datum is `P`, for even `n` it is `P.flip`
  (`SymplecticCoverDualStatement`); for odd `n` the dual group is that of the cover of degree one,
  for even `n` it is the split symplectic group (`SymplecticCoverDualGroupStatement`); in rank one
  with even `n` it is `SL₂` (`SpecialLinearTwoCoverDualGroupStatement`).
* The Kazhdan–Patterson form `Q_c(y) = c (∑ yᵢ)² + ∑_{i<j} yᵢ yⱼ` on `ℤ^r`
  (`kazhdanPattersonForm`), with polarization `(2c+1)(∑ yᵢ)(∑ zᵢ) - ∑ yᵢ zᵢ`, value `-1` at
  `eₐ - e_b`, and invariance under permutations of the coordinates. Its congruence lattice is
  `{y : yᵢ ≡ yⱼ mod n, n / gcd(2cr + r - 1, n) ∣ yᵢ}` (`KazhdanPattersonCongruenceStatement`,
  Gan–Gao §16.2). When `gcd(2cr + r - 1, n) = 1`, take a root datum whose coroots are among the
  `eₐ - e_b` and on which `Q_c` is Weyl invariant, such as that of `GL_r`. Its modified datum is
  equivalent to the original one, and the dual group is that of the cover of degree one
  (`KazhdanPattersonCoverDualStatement`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open Langlands.Covering.BrylinskiDeligne Langlands.GroupScheme

namespace Langlands.Covering.Dual

/-! ### General criteria -/

/-- If the congruence lattice `Y_{Q,n}` is `nY` and `n` is prime to `Q(αᵢ∨)` at every root
index, then every `nᵢ` equals `n` and `y ↦ ny` identifies `P` with the modified root datum: the
equivalence is the identity on indices and its coweight equivalence sends `y ∈ Y` to `n y`. -/
def ModifiedRootDatumScaleStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
    (∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z) →
    (∀ i : ι, Int.gcd n (Q (P.coroot i)) = 1) →
    ∃ f : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ),
      (∀ i : ι, f.indexEquiv i = i) ∧
        ∀ y : Y, ((f.coweightEquiv.symm y : congruenceLattice Q.polarBilin n) : Y) = (n : ℤ) • y

/-- If every character `x` has a unique cocharacter `y` with `B_Q(y, z) = n ⟨x, z⟩` for all
`z`, and every `Q(αᵢ∨)` is positive and divides `n`, then the modified root datum is the dual
datum `P.flip`: the equivalence is the identity on indices and its coweight equivalence
`X ≃ Y_{Q,n}` sends `x` to the `y` with `B_Q(y, -) = n x`. -/
def ModifiedRootDatumPolarStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
    (∀ x : X, ∃! y : Y, ∀ z : Y, Q.polarBilin y z = (n : ℤ) * P.toLinearMap x z) →
    (∀ i : ι, 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ)) →
    ∃ f : RootPairing.Equiv (modifiedRootDatum P Q n hn hQ) P.flip,
      (∀ i : ι, f.indexEquiv i = i) ∧
        ∀ (x : X) (z : Y), Q.polarBilin (f.coweightEquiv x : Y) z = (n : ℤ) * P.toLinearMap x z

/-- If the modified root datum of degree `n` is equivalent to `P` by an equivalence that is the
identity on indices, then over every field `k` and for every base `b` the dual group of the cover
of degree `n` is isomorphic, as a pinned group, to the dual group of the cover of degree one, the
pinned group of the dual datum of `P`. -/
def ModifiedDualGroupOfEquivStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
    (∃ f : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ), ∀ i : ι, f.indexEquiv i = i) →
    ∀ (b : P.Base) (k : Type u) [Field k],
      Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k)
        (modifiedDualPinning P Q 1 Nat.one_pos hQ b k))

/-- If the modified root datum of degree `n` is equivalent to the dual datum `P.flip` by an
equivalence that is the identity on indices, then over every field `k` and for every base `b`
the dual group of the cover is isomorphic, as a pinned group, to every pinned split group over
`k` whose root datum is equivalent to `P` by an equivalence matching the simple indices of `b`
with those of its base. -/
def ModifiedDualGroupOfFlipEquivStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
    (∃ f : RootPairing.Equiv (modifiedRootDatum P Q n hn hQ) P.flip,
      ∀ i : ι, f.indexEquiv i = i) →
    ∀ (b : P.Base) (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
      [IsAffineHom H.X.hom] (p : SplitPinning H) (g : RootPairing.Equiv P p.rootDatum),
      (∀ i : ι, i ∈ b.support ↔ g.indexEquiv i ∈ p.base.support) →
        Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k) p)

/-! ### Type `C`: the symplectic groups and `SL₂` -/

/-- Let `P` be simply connected (its coroots span `Y`) with simple roots numbered by
`Fin (r + 1)` with Cartan matrix `C_{r+1}`, so that the last simple root is the long one, and let
`Q` be Weyl invariant with `Q = 1` at the coroot of the long simple root. For odd `n` the
modified root datum is equivalent to `P`, and for even `n` to the dual datum `P.flip`, in both
cases by an equivalence that is the identity on indices. For `r = 0` this is `SL₂`. -/
def SymplecticCoverDualStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base) (r : ℕ) (e : b.support ≃ Fin (r + 1)),
    P.corootSpan ℤ = ⊤ →
    (∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)) →
    ∀ (Q : QuadraticForm ℤ Y) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
      Q (P.coroot (e.symm (Fin.last r))) = 1 →
      ∀ (n : ℕ) (hn : 0 < n),
        (Odd n → ∃ f : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ),
          ∀ i : ι, f.indexEquiv i = i) ∧
        (Even n → ∃ f : RootPairing.Equiv (modifiedRootDatum P Q n hn hQ) P.flip,
          ∀ i : ι, f.indexEquiv i = i)

/-- Under the hypotheses of `SymplecticCoverDualStatement`, over every field `k`: for odd `n`
the dual group of the cover is isomorphic, as a pinned group, to the dual group of the cover of
degree one; for even `n` it is isomorphic, as a pinned group, to the split symplectic group
`Sp_{2r+2}` over `k` with one of its pinnings. -/
def SymplecticCoverDualGroupStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base) (r : ℕ) (e : b.support ≃ Fin (r + 1)),
    P.corootSpan ℤ = ⊤ →
    (∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)) →
    ∀ (Q : QuadraticForm ℤ Y) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
      Q (P.coroot (e.symm (Fin.last r))) = 1 →
      ∀ (k : Type u) [Field k] (n : ℕ) (hn : 0 < n),
        (Odd n → Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k)
          (modifiedDualPinning P Q 1 Nat.one_pos hQ b k))) ∧
        (Even n → ∃ p : SplitPinning
            (SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)),
          Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k) p))

/-- Let `P` be simply connected of rank one, with `Q = 1` at the simple coroot. Over every field
`k`: for odd `n` the dual group of the cover is isomorphic, as a pinned group, to the dual group
of the cover of degree one; for even `n` it is isomorphic, as a pinned group, to `SL₂` over `k`
with one of its pinnings. -/
def SpecialLinearTwoCoverDualGroupStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base) (e : b.support ≃ Fin 1),
    P.corootSpan ℤ = ⊤ →
    ∀ (Q : QuadraticForm ℤ Y) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y),
      Q (P.coroot (e.symm 0)) = 1 →
      ∀ (k : Type u) [Field k] (n : ℕ) (hn : 0 < n),
        (Odd n → Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k)
          (modifiedDualPinning P Q 1 Nat.one_pos hQ b k))) ∧
        (Even n →
          haveI := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of k)
          ∃ p : SplitPinning (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)),
            Nonempty (SplitPinning.Iso (modifiedDualPinning P Q n hn hQ b k) p))

/-! ### The Kazhdan–Patterson form on `ℤ^r` -/

section KazhdanPatterson

variable (r : ℕ) (c : ℤ)

/-- The upper triangular matrix with `c` on the diagonal and `2c + 1` above it. -/
def kazhdanPattersonMatrix : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => if i < j then 2 * c + 1 else if i = j then c else 0

/-- The quadratic form `Q_c(y) = ∑_{i ≤ j} tᵢⱼ yᵢ yⱼ` on `ℤ^r` of the upper triangular matrix
`kazhdanPattersonMatrix r c`, that is `c (∑ yᵢ)² + ∑_{i<j} yᵢ yⱼ`. -/
def kazhdanPattersonForm : QuadraticForm ℤ (Fin r → ℤ) :=
  (Matrix.toBilin' (kazhdanPattersonMatrix r c)).toQuadraticMap

variable {r c}

theorem kazhdanPattersonMatrix_add_transpose (i j : Fin r) :
    kazhdanPattersonMatrix r c i j + kazhdanPattersonMatrix r c j i =
      2 * c + 1 - if i = j then 1 else 0 := by
  unfold kazhdanPattersonMatrix
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', not_lt.2 h.le]
  · simp only [lt_self_iff_false, ite_false, ite_true]
    ring
  · simp [h, h.ne', not_lt.2 h.le]

/-- The polarization `B(y, z) = Q_c(y + z) - Q_c(y) - Q_c(z)` is
`(2c + 1)(∑ yᵢ)(∑ zᵢ) - ∑ yᵢ zᵢ`: `B(eᵢ, eᵢ) = 2c` and `B(eᵢ, eⱼ) = 2c + 1` for `i ≠ j`. -/
theorem polarBilin_kazhdanPattersonForm (y z : Fin r → ℤ) :
    (kazhdanPattersonForm r c).polarBilin y z =
      (2 * c + 1) * ((∑ i, y i) * ∑ j, z j) - ∑ i, y i * z i := by
  rw [QuadraticMap.polarBilin_apply_apply, kazhdanPattersonForm,
    LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toBilin'_apply, Matrix.toBilin'_apply,
    Finset.sum_comm (f := fun i j => z i * kazhdanPattersonMatrix r c i j * y j),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have h : ∀ i j : Fin r,
      y i * kazhdanPattersonMatrix r c i j * z j + z j * kazhdanPattersonMatrix r c j i * y i =
        (2 * c + 1) * (y i * z j) - if i = j then y i * z j else 0 := by
    intro i j
    have := kazhdanPattersonMatrix_add_transpose (c := c) i j
    split_ifs at this ⊢ <;> linear_combination (y i * z j) * this
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `2 Q_c(y) = (2c + 1)(∑ yᵢ)² - ∑ yᵢ²`. -/
theorem two_mul_kazhdanPattersonForm (y : Fin r → ℤ) :
    2 * kazhdanPattersonForm r c y = (2 * c + 1) * (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := by
  have h := polarBilin_kazhdanPattersonForm (r := r) (c := c) y y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul] at h
  simp only [sq]
  linear_combination h

/-- `Q_c(eₐ - e_b) = -1` for `a ≠ b`. -/
theorem kazhdanPattersonForm_single_sub_single {a b : Fin r} (hab : a ≠ b) :
    kazhdanPattersonForm r c (Pi.single a 1 - Pi.single b 1) = -1 := by
  have h := two_mul_kazhdanPattersonForm (r := r) (c := c) (Pi.single a 1 - Pi.single b 1)
  have hs : ∑ i, (Pi.single a (1 : ℤ) - Pi.single b 1 : Fin r → ℤ) i = 0 := by
    simp [Finset.sum_sub_distrib]
  have hq : ∑ i, (Pi.single a (1 : ℤ) - Pi.single b 1 : Fin r → ℤ) i ^ 2 = 2 := by
    have : ∀ i, (Pi.single a (1 : ℤ) - Pi.single b 1 : Fin r → ℤ) i ^ 2 =
        (Pi.single a (1 : ℤ) : Fin r → ℤ) i + (Pi.single b (1 : ℤ) : Fin r → ℤ) i := by
      intro i
      by_cases ha : i = a
      · subst ha
        simp [hab]
      · by_cases hb : i = b
        · subst hb
          simp [ha]
        · simp [ha, hb]
    simp only [this, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
    norm_num
  rw [hs, hq] at h
  linarith

/-- `Q_c` is invariant under permutations of the coordinates. -/
theorem kazhdanPattersonForm_comp_perm (σ : Equiv.Perm (Fin r)) (y : Fin r → ℤ) :
    kazhdanPattersonForm r c (y ∘ σ) = kazhdanPattersonForm r c y := by
  have h₁ := two_mul_kazhdanPattersonForm (r := r) (c := c) (y ∘ σ)
  have h₂ := two_mul_kazhdanPattersonForm (r := r) (c := c) y
  have hs : ∑ i, (y ∘ σ) i = ∑ i, y i := Equiv.sum_comp σ y
  have hq : ∑ i, (y ∘ σ) i ^ 2 = ∑ i, y i ^ 2 := Equiv.sum_comp σ (fun i => y i ^ 2)
  rw [hs, hq] at h₁
  omega

/-- The congruence lattice of the Kazhdan–Patterson form (Gan–Gao §16.2): `y` lies in `Y_{Q,n}`
exactly when all coordinates are congruent modulo `n` and divisible by
`c_{n,r} = n / gcd(2cr + r - 1, n)`. -/
def KazhdanPattersonCongruenceStatement : Prop :=
  ∀ (r : ℕ) (c : ℤ) (n : ℕ), 0 < n → ∀ y : Fin r → ℤ,
    y ∈ congruenceLattice (kazhdanPattersonForm r c).polarBilin n ↔
      (∀ i j : Fin r, (n : ℤ) ∣ y i - y j) ∧
        ∀ i : Fin r, (n : ℤ) / (Int.gcd (2 * c * r + r - 1) n : ℤ) ∣ y i

/-- Let `P` be a root datum whose cocharacter module is identified with `ℤ^r` by a linear
equivalence that carries every coroot to some `eₐ - e_b` with `a ≠ b` (for instance `GL_r` with
its standard coordinates), and let `Q` be the Kazhdan–Patterson form `Q_c` transported along the
identification, assumed invariant under every coreflection (`hQ`; for `GL_r` this is
`kazhdanPattersonForm_comp_perm`). If `gcd(2cr + r - 1, n) = 1`, then the modified root datum is
equivalent to `P` by an equivalence that is the identity on indices, and over every field and
for every base the dual group of the cover is isomorphic, as a pinned group, to the dual group of
the cover of degree one. -/
def KazhdanPattersonCoverDualStatement : Prop :=
  ∀ (ι X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (r : ℕ) (cY : Y ≃ₗ[ℤ] (Fin r → ℤ)),
    (∀ i : ι, ∃ a b : Fin r, a ≠ b ∧ cY (P.coroot i) = Pi.single a 1 - Pi.single b 1) →
    ∀ (c : ℤ)
      (hQ : ∀ (i : ι) (y : Y), ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ)))
        (P.coreflection i y) = ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))) y)
      (n : ℕ) (hn : 0 < n),
      Int.gcd (2 * c * r + r - 1) n = 1 →
        (∃ f : RootPairing.Equiv P (modifiedRootDatum P
            ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))) n hn hQ),
          ∀ i : ι, f.indexEquiv i = i) ∧
        ∀ (b : P.Base) (k : Type u) [Field k],
          Nonempty (SplitPinning.Iso (modifiedDualPinning P
              ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))) n hn hQ b k)
            (modifiedDualPinning P
              ((kazhdanPattersonForm r c).comp (cY : Y →ₗ[ℤ] (Fin r → ℤ))) 1 Nat.one_pos hQ b k))

end KazhdanPatterson

end Langlands.Covering.Dual
