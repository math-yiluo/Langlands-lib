import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.ClassFieldTheory.Local.HilbertSymbol
import Langlands.LocalField.FiniteExtension
import Mathlib.RingTheory.AdjoinRoot

/-!
# The star map of Kazhdan and Patterson

The metaplectic correspondence of Flicker and Kazhdan compares characters of genuine
representations of an `n`-fold cover of `GL_r(F)` at `g*` with characters of representations of
`GL_r(F)` near `g`, through the star map `g ↦ g*` of Kazhdan and Patterson, *Towards a generalized
Shimura correspondence* (1986), §4: `g* = s(g)ⁿ` for odd `n`, and `g* = u(g) s(g)ⁿ` for even `n`
on the elements with `R(g) ≠ 0`, where `u(g) = ±1` is the sign of their Theorem 2.1.

This module defines

* `kpNthPowerLift`: `s(g)ⁿ`, the `n`-th power of the distinguished lift; by
  `pow_eq_kpNthPowerLift` it is the `n`-th power of every lift of `g`;
* `kpSkewDerivationMatrix` and `kpRootSumDiscriminant`: the polynomial `R(g) = ∏_{i<j}(x_i + x_j)`
  in the eigenvalues, as the determinant of `X ↦ gX + Xgᵀ` on the skew-symmetric matrices
  (`kpRootSumDiscriminant_diagonal` checks the diagonal case);
* `kpStarSignFactor` and `kpStarSign`: the sign `u(g)` by the formula of Theorem 2.1 (v), on a
  nonarchimedean local field with `2 ≠ 0`;
* `kpSignRootOfUnity` and `kpStarMap`: the signs as `n`-th roots of unity for even `n`, and the
  star map into a cover of `GL_r(F)` with coefficients `μ_n(F)`.
-/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] Langlands.trivialCoefficientAction

section NthPower

variable {G A : Type*} [Group G] [CommGroup A]

/-- The `n`-th power of the distinguished lift `s(g)` of `g` to the extension of a central
cocycle; this is `t₀(g) = s(g)ⁿ` of Kazhdan–Patterson (1986), §4, p. 200. -/
def kpNthPowerLift (σ : CentralTwoCocycle G A) (n : ℕ) (g : G) : σ.Extension :=
  sectionMap σ g ^ n

/-- Every lift `x` of `g` has `xⁿ = s(g)ⁿ` when the coefficients are killed by `n`. -/
theorem pow_eq_kpNthPowerLift (σ : CentralTwoCocycle G A) {n : ℕ} (hA : ∀ a : A, a ^ n = 1)
    (x : σ.Extension) : x ^ n = kpNthPowerLift σ n (projection σ x) := by
  have hcomm : Commute (inl σ x.left) (sectionMap σ x.right) := by
    have h := NormalizedTwoCocycle.Extension.mul_inl σ (sectionMap σ x.right) x.left
    have hs : (sectionMap σ x.right).right • x.left = x.left := rfl
    rw [hs] at h
    exact h.symm
  conv_lhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ x]
  rw [hcomm.mul_pow, ← map_pow, hA, map_one, one_mul]
  rfl

end NthPower

section RootSum

variable {F : Type*} [Field F] {r : ℕ}

/-- The increasing pairs `(k, l)`, `k < l`, of indices of `r × r` matrices; they index the basis
`E_{kl} - E_{lk}` of the skew-symmetric matrices. -/
abbrev KPIndexPair (r : ℕ) : Type := {p : Fin r × Fin r // p.1 < p.2}

/-- The matrix of `X ↦ gX + Xgᵀ` on the skew-symmetric matrices in the basis `E_{kl} - E_{lk}`,
`k < l`: the entry at `((i, j), (k, l))` is the `(i, j)` entry of `g(E_{kl} - E_{lk}) +
(E_{kl} - E_{lk})gᵀ`. -/
def kpSkewDerivationMatrix (g : Matrix (Fin r) (Fin r) F) :
    Matrix (KPIndexPair r) (KPIndexPair r) F :=
  fun p q =>
    (if q.1.2 = p.1.2 then g p.1.1 q.1.1 else 0) - (if q.1.1 = p.1.2 then g p.1.1 q.1.2 else 0) +
      ((if p.1.1 = q.1.1 then g p.1.2 q.1.2 else 0) - (if p.1.1 = q.1.2 then g p.1.2 q.1.1 else 0))

/-- `R(g)`: the determinant of `X ↦ gX + Xgᵀ` on the skew-symmetric matrices. For `g` with
eigenvalues `x₁, …, x_r` it is `∏_{i<j} (x_i + x_j)`, the polynomial `R` in the coefficients of
the characteristic polynomial of Kazhdan–Patterson (1986), Theorem 2.1. -/
def kpRootSumDiscriminant (g : Matrix (Fin r) (Fin r) F) : F :=
  (kpSkewDerivationMatrix g).det

/-- For a diagonal matrix, `R(diag(d)) = ∏_{i<j} (d_i + d_j)`. -/
theorem kpRootSumDiscriminant_diagonal (d : Fin r → F) :
    kpRootSumDiscriminant (Matrix.diagonal d) = ∏ p : KPIndexPair r, (d p.1.1 + d p.1.2) := by
  have h : kpSkewDerivationMatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun p : KPIndexPair r => d p.1.1 + d p.1.2) := by
    ext ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
    simp only [kpSkewDerivationMatrix, Matrix.diagonal_apply, Subtype.mk.injEq, Prod.mk.injEq]
    dsimp only at hij hkl ⊢
    rw [Fin.lt_def] at hij hkl
    split_ifs <;> simp only [Fin.ext_iff, not_and] at * <;> first | ring1 | (exfalso; omega)
  rw [kpRootSumDiscriminant, h, Matrix.det_diagonal]

end RootSum

section Sign

open Polynomial LocalClassField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [NeZero (2 : F)]

open Classical in
/-- The factor of the sign `u(g)` of Kazhdan–Patterson (1986), Theorem 2.1 (v), attached to a monic
irreducible factor `P` of the characteristic polynomial `χ` of `g ∈ GL_r(F)`: with
`E = F[X]/(P)` and `x` the class of `X`, the quadratic Hilbert symbol
`(x, (-1)^r χ(-x) / 2x)_E`. It is `1` when `P` is reducible or when an entry vanishes. -/
noncomputable def kpStarSignFactor (r : ℕ) (χ P : F[X]) : ℤˣ :=
  if hP : Irreducible P then
    haveI : Fact (Irreducible P) := ⟨hP⟩
    haveI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
    letI := LocalField.FiniteExtension.normedField F (AdjoinRoot P)
    letI := LocalField.FiniteExtension.valuativeRel F (AdjoinRoot P)
    haveI := LocalField.FiniteExtension.isLocalField F (AdjoinRoot P)
    haveI : NeZero (2 : AdjoinRoot P) :=
      ⟨fun h => two_ne_zero ((algebraMap F (AdjoinRoot P)).injective (by rw [map_ofNat, map_zero]; exact h))⟩
    let x : AdjoinRoot P := AdjoinRoot.root P
    let y : AdjoinRoot P := (-1) ^ r * aeval (-x) χ / (2 * x)
    if h : x ≠ 0 ∧ y ≠ 0 then hilbertSymbol (AdjoinRoot P) (Units.mk0 x h.1) (Units.mk0 y h.2)
    else 1
  else 1

variable {r : ℕ}

open Classical in
/-- The sign `u(g) = ±1` of Kazhdan–Patterson (1986), Theorem 2.1 (v), on the regular semisimple
`g ∈ GL_r(F)` with `R(g) ≠ 0`:
`u(g) = ∏_i (x_i, (-1)^r P_g(-x_i) / 2x_i)_{E_i} · (-1, R(g))_F`, the product over the monic
irreducible factors of the characteristic polynomial `P_g`, `E_i = F[X]/(P_i)`, `x_i` the class of
`X`. Its value elsewhere carries no meaning. -/
noncomputable def kpStarSign (g : GeneralLinear r F) : ℤˣ :=
  let χ := (g : Matrix (Fin r) (Fin r) F).charpoly
  let R := kpRootSumDiscriminant (g : Matrix (Fin r) (Fin r) F)
  ((UniqueFactorizationMonoid.normalizedFactors χ).map (kpStarSignFactor r χ)).prod *
    if h : R ≠ 0 then hilbertSymbol F (-1) (Units.mk0 R h) else 1

end Sign

section StarMap

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The signs `±1` as `n`-th roots of unity, for even `n`. -/
def kpSignRootOfUnity (hn : Even n) : ℤˣ →* rootsOfUnity n F :=
  (Units.map (Int.castRingHom F).toMonoidHom).codRestrict (rootsOfUnity n F) fun u => by
    obtain ⟨k, rfl⟩ := hn
    rw [mem_rootsOfUnity, ← map_pow, ← two_mul, pow_mul, Int.units_sq, one_pow, map_one]

attribute [local instance] Langlands.trivialCoefficientAction in
/-- The star map `g ↦ g*` of Kazhdan–Patterson (1986), §4, and Flicker–Kazhdan (1986), §4, from
`GL_r(F)` to a cover with coefficients `μ_n(F)`: `g* = s(g)ⁿ` for odd `n`, and
`g* = u(g) s(g)ⁿ` for even `n`, with `u(g) = ±1` the sign `kpStarSign`. Here `s(g)ⁿ` is the
`n`-th power of any lift of `g` (`pow_eq_kpNthPowerLift`). For even `n` the map has its intended
meaning on the regular semisimple `g` with `R(g) ≠ 0`. -/
noncomputable def kpStarMap (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (g : GeneralLinear r F) :
    σ.Extension :=
  if he : Even n then
    haveI : NeZero (2 : F) := ⟨fun h2 => hn (by
      obtain ⟨k, rfl⟩ := he
      rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul])⟩
    NormalizedTwoCocycle.Extension.inl σ (kpSignRootOfUnity he (kpStarSign g)) *
      kpNthPowerLift σ n g
  else kpNthPowerLift σ n g

end StarMap

end Langlands.KazhdanPatterson
