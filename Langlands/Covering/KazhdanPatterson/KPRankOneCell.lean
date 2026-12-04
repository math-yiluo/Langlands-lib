import Langlands.Group.GL.RankOneBruhatMatrix
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Group.GL.UpperTriangularMaximalSolvable
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry

/-! # The rank-one big cell in a cover of `GL_r`

For coordinates `i < j`, the canonical lifts `u(x)` of the elementary matrices `1 + x E_{ij}`
form a homomorphism from the additive group of `F`; conjugating by a lift of the transposition
gives lifts `ū(y)` of `1 + y E_{ji}`. With `w = u(-1) ū(1) u(-1)` and
`h(x) = u(x⁻¹) w u(x) ū(x⁻¹)⁻¹`, the identity `w u(x) = u(-x⁻¹) h(x) ū(x⁻¹)` holds in the
cover for every `x` (with Lean's convention `0⁻¹ = 0`, so `h(0) = w`). For `x ≠ 0` the
element `h(x)` lies in the covered torus over `diag(1/x at i, x at j)`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (transvectionUnit upperUnipotent twoPointDiagonal)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section Matrix

variable {F : Type u} [Field F] {r : ℕ}

theorem transvectionUnit_mem_upperUnipotent {i j : Fin r} (hij : i < j) (x : F) :
    transvectionUnit i j hij.ne x ∈ upperUnipotent r F := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · change Matrix.transvection i j x a b = 0
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    have hne : a ≠ b := fun h => (lt_irrefl a) (h ▸ hab)
    have hij' : ¬ (i = a ∧ j = b) := fun h => by
      obtain ⟨rfl, rfl⟩ := h
      exact (lt_asymm hij) hab
    simp [hne, hij']
  · change Matrix.transvection i j x a a = 1
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have : ¬ (i = a ∧ j = a) := fun h => hij.ne (h.1.trans h.2.symm)
    simp [this]

/-- The elementary upper unipotent matrices `1 + x E_{ij}` for `i < j`, as a homomorphism. -/
def upperTransvectionHom {i j : Fin r} (hij : i < j) : Multiplicative F →* upperUnipotent r F where
  toFun x := ⟨transvectionUnit i j hij.ne (Multiplicative.toAdd x),
    transvectionUnit_mem_upperUnipotent hij _⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.transvection i j 0 = 1
    exact Matrix.transvection_zero i j
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.transvection i j (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      Matrix.transvection i j (Multiplicative.toAdd x) * Matrix.transvection i j
        (Multiplicative.toAdd y)
    rw [Matrix.transvection_mul_transvection_same _ _ hij.ne]

end Matrix

section MatrixCell

variable {F : Type u} [Field F] {r : ℕ}

theorem diagonalUnits_mul_transvectionUnit_mul_inv (d : Fin r → Fˣ) {i j : Fin r} (hij : i ≠ j)
    (a : F) :
    diagonalUnits d * transvectionUnit i j hij a * (diagonalUnits d)⁻¹ =
      transvectionUnit i j hij ((↑(d i / d j) : F) * a) := by
  apply Units.ext
  change Matrix.diagonal (fun k => ((d k : Fˣ) : F)) * Matrix.transvection i j a *
      Matrix.diagonal (fun k => (((d k)⁻¹ : Fˣ) : F)) = Matrix.transvection i j _
  ext a' b'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
  split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all
  ring

/-- The rank-one Bruhat identity for the cell, at the matrix level:
`u(1/x) (u(-1) ū(1) u(-1)) u(x) ū(-1/x) = diag(1/x at i, x at j)`. -/
theorem transvection_cell_eq {i j : Fin r} (hij : i ≠ j) {x : F} (hx : x ≠ 0) :
    Matrix.transvection i j x⁻¹ * (Matrix.transvection i j (-1) * Matrix.transvection j i 1 *
        Matrix.transvection i j (-1)) * Matrix.transvection i j x *
        Matrix.transvection j i (-x⁻¹) = twoPointDiagonal i j x⁻¹ x := by
  have hd : (1 : F) + 1 * (x - 1) ≠ 0 := by simpa using hx
  have hbru := GeneralLinear.transvection_lower_mul_upper hij (x - 1) 1 hd
  simp only [one_mul, add_sub_cancel] at hbru
  calc _ = Matrix.transvection i j (x⁻¹ + -1) *
        (Matrix.transvection j i 1 * Matrix.transvection i j (-1 + x)) *
          Matrix.transvection j i (-x⁻¹) := by
        simp only [Matrix.mul_assoc, ← Matrix.transvection_mul_transvection_same _ _ hij]
    _ = _ := by
        rw [show (-1 : F) + x = x - 1 by ring, hbru]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.transvection_mul_transvection_same _ _ hij, Matrix.mul_assoc,
          Matrix.transvection_mul_transvection_same _ _ hij.symm]
        have h1 : x⁻¹ + -1 + (x - 1) / x = 0 := by field_simp; ring
        have h2 : (1 : F) / x + -x⁻¹ = 0 := by field_simp; ring
        rw [h1, h2, Matrix.transvection_zero, Matrix.transvection_zero, one_mul, mul_one]

end MatrixCell

section Cover

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  {i j : Fin r} (hij : i < j)

/-- The canonical lift `u(x)` of the elementary matrix `1 + x E_{ij}`. -/
def kpRootLift : Multiplicative F →* σ.Extension :=
  (kpUpperUnipotentLift σ hn).comp (upperTransvectionHom hij)

theorem projection_kpRootLift (x : Multiplicative F) :
    projection σ (kpRootLift σ hn hij x) =
      transvectionUnit i j hij.ne (Multiplicative.toAdd x) :=
  projection_kpUpperUnipotentLift σ hn _

/-- Conjugation by a lift of a diagonal matrix scales the root parameter by `d_i / d_j`. -/
theorem conj_kpRootLift_diagonal (x : σ.Extension) (d : Fin r → Fˣ)
    (hx : projection σ x = diagonalUnits d) (a : F) :
    x * kpRootLift σ hn hij (Multiplicative.ofAdd a) * x⁻¹ =
      kpRootLift σ hn hij (Multiplicative.ofAdd ((↑(d i / d j) : F) * a)) := by
  have hmat : projection σ x * (upperTransvectionHom hij (Multiplicative.ofAdd a)).val *
      (projection σ x)⁻¹ = transvectionUnit i j hij.ne ((↑(d i / d j) : F) * a) := by
    rw [hx]
    exact diagonalUnits_mul_transvectionUnit_mul_inv d hij.ne a
  have hu : projection σ x * (upperTransvectionHom hij (Multiplicative.ofAdd a)).val *
      (projection σ x)⁻¹ ∈ upperUnipotent r F := by
    rw [hmat]
    exact transvectionUnit_mem_upperUnipotent hij _
  have h := conj_glUpperUnipotentSplitting hn (NormalizedTwoCocycle.Extension.projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) x
    (upperTransvectionHom hij (Multiplicative.ofAdd a)) hu
  change x * kpUpperUnipotentLift σ hn _ * x⁻¹ = kpUpperUnipotentLift σ hn _
  rw [kpUpperUnipotentLift, h]
  congr 1
  exact Subtype.ext hmat

/-- The lift `ū(y)` of `1 + y E_{ji}`, conjugate of `u(y)` by a lift of the transposition. -/
def kpLowerRootLift : Multiplicative F →* σ.Extension :=
  (MulAut.conj (kpPermutationLift σ (Equiv.swap i j))).toMonoidHom.comp (kpRootLift σ hn hij)

theorem projection_kpLowerRootLift (x : Multiplicative F) :
    projection σ (kpLowerRootLift σ hn hij x) =
      transvectionUnit j i hij.ne.symm (Multiplicative.toAdd x) := by
  change projection σ (kpPermutationLift σ (Equiv.swap i j) * kpRootLift σ hn hij x *
    (kpPermutationLift σ (Equiv.swap i j))⁻¹) = _
  rw [map_mul, map_mul, map_inv, projection_kpPermutationLift, projection_kpRootLift,
    GeneralLinear.UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
  apply Units.ext
  change Matrix.transvection (Equiv.swap i j i) (Equiv.swap i j j) _ = Matrix.transvection j i _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The lift `w = u(-1) ū(1) u(-1)` of the signed transposition `[[0,-1],[1,0]]`. -/
def kpRankOneWeyl : σ.Extension :=
  kpRootLift σ hn hij (Multiplicative.ofAdd (-1)) * kpLowerRootLift σ hn hij (Multiplicative.ofAdd 1) *
    kpRootLift σ hn hij (Multiplicative.ofAdd (-1))

/-- The torus factor `h(x) = u(x⁻¹) w u(x) ū(x⁻¹)⁻¹` of the big cell. -/
def kpRankOneTorusFactor (x : F) : σ.Extension :=
  kpRootLift σ hn hij (Multiplicative.ofAdd x⁻¹) * kpRankOneWeyl σ hn hij *
    kpRootLift σ hn hij (Multiplicative.ofAdd x) *
      (kpLowerRootLift σ hn hij (Multiplicative.ofAdd x⁻¹))⁻¹

/-- The big cell factorization `w u(x) = u(-x⁻¹) h(x) ū(x⁻¹)`, for every `x`. -/
theorem kpRankOneWeyl_mul_kpRootLift (x : F) :
    kpRankOneWeyl σ hn hij * kpRootLift σ hn hij (Multiplicative.ofAdd x) =
      kpRootLift σ hn hij (Multiplicative.ofAdd (-x⁻¹)) * kpRankOneTorusFactor σ hn hij x *
        kpLowerRootLift σ hn hij (Multiplicative.ofAdd x⁻¹) := by
  have hinv : kpRootLift σ hn hij (Multiplicative.ofAdd (-x⁻¹)) =
      (kpRootLift σ hn hij (Multiplicative.ofAdd x⁻¹))⁻¹ := by
    rw [← map_inv]
    rfl
  rw [hinv, kpRankOneTorusFactor]
  group

/-- For `x ≠ 0`, the torus factor lies over `diag(1/x at i, x at j)`. -/
theorem projection_kpRankOneTorusFactor {x : F} (hx : x ≠ 0) :
    projection σ (kpRankOneTorusFactor σ hn hij x) =
      diagonalUnits (kpRootDiagonal i j ((Units.mk0 x hx)⁻¹)) := by
  have hL : ((projection σ (kpRankOneTorusFactor σ hn hij x) : GeneralLinear r F) :
      Matrix (Fin r) (Fin r) F) = twoPointDiagonal i j x⁻¹ x := by
    simp only [kpRankOneTorusFactor, kpRankOneWeyl, map_mul, map_inv, Units.val_mul,
      projection_kpRootLift, projection_kpLowerRootLift, toAdd_ofAdd]
    exact transvection_cell_eq hij.ne hx
  apply Units.ext
  rw [hL, GeneralLinear.Iwasawa.diagonalUnits_val]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp [twoPointDiagonal, kpRootDiagonal_apply hij.ne, hij.ne']
    · by_cases haj : a = j
      · subst haj
        simp [twoPointDiagonal, kpRootDiagonal_apply hij.ne, hij.ne, hij.ne']
      · simp [twoPointDiagonal, kpRootDiagonal_apply hij.ne, hai, haj, Ne.symm hai, Ne.symm haj]
  · have h1 : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    have h2 : ¬ (j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
    simp [twoPointDiagonal, hab, h1, h2]

end Cover

section LowerConj

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  {i j : Fin r} (hij : i < j)

/-- Conjugation by a lift of a diagonal matrix scales the lower root parameter by `d_j / d_i`. -/
theorem conj_kpLowerRootLift_diagonal (x : σ.Extension) (d : Fin r → Fˣ)
    (hx : projection σ x = diagonalUnits d) (a : F) :
    x * kpLowerRootLift σ hn hij (Multiplicative.ofAdd a) * x⁻¹ =
      kpLowerRootLift σ hn hij (Multiplicative.ofAdd ((↑(d j / d i) : F) * a)) := by
  set g := kpPermutationLift σ (Equiv.swap i j)
  have hy : projection σ (g⁻¹ * x * g) = diagonalUnits (d ∘ Equiv.swap i j) := by
    rw [map_mul, map_mul, map_inv, projection_kpPermutationLift, hx]
    exact permutation_inv_mul_diagonalUnits_mul (Equiv.swap i j) d
  have h := conj_kpRootLift_diagonal σ hn hij (g⁻¹ * x * g) (d ∘ Equiv.swap i j) hy a
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  change x * (g * kpRootLift σ hn hij _ * g⁻¹) * x⁻¹ = g * kpRootLift σ hn hij _ * g⁻¹
  rw [← h]
  group

end LowerConj

section WeylMonomial

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  {i j : Fin r} (hij : i < j)

/-- The signed transposition `u(-1) ū(1) u(-1)` is the permutation matrix of `(i j)` times the
diagonal matrix with `-1` at `j`. -/
theorem projection_kpRankOneWeyl :
    projection σ (kpRankOneWeyl σ hn hij) =
      GeneralLinear.permutation r F (Equiv.swap i j) * diagonalUnits (Pi.mulSingle j (-1)) := by
  apply Units.ext
  simp only [kpRankOneWeyl, map_mul, Units.val_mul, projection_kpRootLift,
    projection_kpLowerRootLift, toAdd_ofAdd, GeneralLinear.Iwasawa.diagonalUnits_val]
  change Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1) =
    ((GeneralLinear.permutation r F (Equiv.swap i j) : GeneralLinear r F) :
      Matrix (Fin r) (Fin r) F) *
      Matrix.diagonal (fun k => (((Pi.mulSingle j (-1 : Fˣ) : Fin r → Fˣ) k : Fˣ) : F))
  have hji : j ≠ i := hij.ne'
  have hz1 (x y : F) : Matrix.single i j x * Matrix.single i j y = 0 :=
    Matrix.single_mul_single_of_ne (h := hji) ..
  have hz2 (x y : F) : Matrix.single j i x * Matrix.single j i y = 0 :=
    Matrix.single_mul_single_of_ne (h := hij.ne) ..
  simp only [Matrix.transvection, mul_add, add_mul, one_mul, mul_one,
    Matrix.single_mul_single_same, hz1, add_zero]
  rw [GeneralLinear.permutation_coe, Equiv.swap_inv]
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.swap_apply_def, Pi.mulSingle_apply]
  have hne := hij.ne
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;>
    simp only [hai, haj, hbi, hbj, hne, hji, true_and, and_true, and_false,
      false_and, ite_true, ite_false] <;>
    first
    | (exfalso; exact hne (hai.symm.trans haj))
    | (exfalso; exact hne (hbi.symm.trans hbj))
    | simp_all [Ne.symm, eq_comm]

end WeylMonomial

section TorusFactor

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  {i j : Fin r} (hij : i < j)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The coefficient `ζ(x)` of the torus factor relative to the normalized section. -/
def kpRankOneCoefficient (x : F) : rootsOfUnity n F := (kpRankOneTorusFactor σ hn hij x).left

theorem kpRankOneTorusFactor_eq {x : F} (hx : x ≠ 0) :
    kpRankOneTorusFactor σ hn hij x = inl σ (kpRankOneCoefficient σ hn hij x) *
      sectionMap σ (diagonalUnits (kpRootDiagonal i j ((Units.mk0 x hx)⁻¹))) := by
  rw [← projection_kpRankOneTorusFactor σ hn hij hx]
  exact (NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ _).symm

/-- Conjugating the section at `diag(t)^n` by the Weyl lift permutes the coordinates by the
transposition. -/
theorem kpRankOneWeyl_inv_conj_kpTorusPowerSection (t : Fin r → Fˣ) :
    (kpRankOneWeyl σ hn hij)⁻¹ *
        ((kpTorusPowerSection σ H c n hA hσ t : leviPreimage (singletons r) σ) : σ.Extension) *
        kpRankOneWeyl σ hn hij =
      ((kpTorusPowerSection σ H c n hA hσ (t ∘ Equiv.swap i j) :
        leviPreimage (singletons r) σ) : σ.Extension) := by
  set w := kpRankOneWeyl σ hn hij
  set d := sectionMap σ (diagonalUnits (Pi.mulSingle j (-1 : Fˣ)))
  set g := w * d⁻¹
  have hg : projection σ g = GeneralLinear.permutation r F (Equiv.swap i j) := by
    rw [map_mul, map_inv, projection_kpRankOneWeyl, NormalizedTwoCocycle.Extension.projection_sectionMap,
      mul_inv_cancel_right]
  have hconj := congrArg (fun z : Subgroup.center (leviPreimage (singletons r) σ) =>
    ((z : leviPreimage (singletons r) σ) : σ.Extension))
    (centerCongr_torusPermutationConj_kpTorusPowerSection σ H c n hA hσ hg t)
  change g⁻¹ * _ * g = _ at hconj
  have hd : d ∈ leviPreimage (singletons r) σ :=
    mem_leviPreimage_singletons_of_projection_eq σ
      ((NormalizedTwoCocycle.Extension.projection_sectionMap σ _).trans
        (torusDiagonal_eq_diagonalUnits (Pi.mulSingle j (-1 : Fˣ))).symm)
  have hcen := Subgroup.mem_center_iff.mp
    (kpTorusPowerSection σ H c n hA hσ (t ∘ Equiv.swap i j)).property ⟨d, hd⟩
  have hcen' := congrArg Subtype.val hcen
  simp only [Subgroup.coe_mul] at hcen'
  have hw : w = g * d := by simp only [g, inv_mul_cancel_right]
  have e : (g * d)⁻¹ * ((kpTorusPowerSection σ H c n hA hσ t : leviPreimage (singletons r) σ) :
      σ.Extension) * (g * d) =
      d⁻¹ * (g⁻¹ * ((kpTorusPowerSection σ H c n hA hσ t : leviPreimage (singletons r) σ) :
        σ.Extension) * g) * d := by group
  rw [hw, e, hconj, mul_assoc, ← hcen', ← mul_assoc, inv_mul_cancel, one_mul]

include hA hσ in
/-- **Invariance of the cell coefficient.** `ζ(x / η^n) = ζ(x)` for all units `x, η`. -/
theorem kpRankOneCoefficient_mul_inv_pow (X η : Fˣ) :
    kpRankOneCoefficient σ hn hij ((X * (η ^ n)⁻¹ : Fˣ) : F) =
      kpRankOneCoefficient σ hn hij (X : F) := by
  classical
  set b : Fˣ := η ^ n with hbdef
  set u := fun a : F => kpRootLift σ hn hij (Multiplicative.ofAdd a)
  set ubar := fun a : F => kpLowerRootLift σ hn hij (Multiplicative.ofAdd a)
  set w := kpRankOneWeyl σ hn hij
  set T := ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i η) :
    leviPreimage (singletons r) σ) : σ.Extension) with hTdef
  set tM : Fin r → Fˣ := Pi.mulSingle j η * (Pi.mulSingle i η)⁻¹ with htM
  set M := ((kpTorusPowerSection σ H c n hA hσ tM : leviPreimage (singletons r) σ) :
    σ.Extension) with hMdef
  have hji : j ≠ i := hij.ne'
  -- projections
  have hTp : projection σ T = diagonalUnits (Pi.mulSingle i η ^ n) :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  have hMp : projection σ M = diagonalUnits (tM ^ n) :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  -- the Weyl conjugate of `T`
  have hwT : w⁻¹ * T * w = ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle j η) :
      leviPreimage (singletons r) σ) : σ.Extension) := by
    rw [kpRankOneWeyl_inv_conj_kpTorusPowerSection, Pi.mulSingle_comp_equiv, Equiv.symm_swap,
      Equiv.swap_apply_left]
  have hTwT : T * w * T⁻¹ = w * M := by
    have : M = (w⁻¹ * T * w) * T⁻¹ := by
      rw [hwT, hMdef, htM, map_mul, map_inv]
      rfl
    rw [this]
    group
  -- conjugation scalars
  set dT : Fin r → Fˣ := Pi.mulSingle i η ^ n with hdT
  set dM : Fin r → Fˣ := tM ^ n with hdM
  have sT1 : ((dT i / dT j : Fˣ) : F) = (b : F) := by
    simp [hdT, Pi.pow_apply, hji, hbdef]
  have sT2 : ((dT j / dT i : Fˣ) : F) = ((b⁻¹ : Fˣ) : F) := by
    simp [hdT, Pi.pow_apply, hji, hbdef]
  have sM1 : ((dM i / dM j : Fˣ) : F) = ((b⁻¹ * b⁻¹ : Fˣ) : F) := by
    simp [hdM, htM, Pi.pow_apply, hji, hij.ne, hbdef, inv_pow, div_eq_mul_inv]
  have sM2 : ((dM j / dM i : Fˣ) : F) = ((b * b : Fˣ) : F) := by
    simp [hdM, htM, Pi.pow_apply, hji, hij.ne, hbdef, inv_pow]
  have cTu (a : F) : T * u a * T⁻¹ = u ((b : F) * a) := by
    rw [conj_kpRootLift_diagonal σ hn hij T _ hTp a, sT1]
  have cTub (a : F) : T * ubar a * T⁻¹ = ubar (((b⁻¹ : Fˣ) : F) * a) := by
    rw [conj_kpLowerRootLift_diagonal σ hn hij T _ hTp a, sT2]
  have cMu (a : F) : M * u a = u (((b⁻¹ * b⁻¹ : Fˣ) : F) * a) * M := by
    rw [show M * u a = (M * u a * M⁻¹) * M by group, conj_kpRootLift_diagonal σ hn hij M _ hMp a,
      sM1]
  have cMub (a : F) : M * (ubar a)⁻¹ = (ubar (((b * b : Fˣ) : F) * a))⁻¹ * M := by
    rw [show M * (ubar a)⁻¹ = (M * ubar a * M⁻¹)⁻¹ * M by group,
      conj_kpLowerRootLift_diagonal σ hn hij M _ hMp a, sM2]
  -- the torus factor at `x` and at `x / b`
  set x : F := (X : F)
  set y : F := ((X * b⁻¹ : Fˣ) : F)
  have hx : x ≠ 0 := X.ne_zero
  have hy : y ≠ 0 := (X * b⁻¹).ne_zero
  have hhx : kpRankOneTorusFactor σ hn hij x = u x⁻¹ * w * u x * (ubar x⁻¹)⁻¹ := rfl
  have hhy : kpRankOneTorusFactor σ hn hij y = u y⁻¹ * w * u y * (ubar y⁻¹)⁻¹ := rfl
  have hstep : T * kpRankOneTorusFactor σ hn hij x * T⁻¹ =
      kpRankOneTorusFactor σ hn hij y * M := by
    have e1 : T * kpRankOneTorusFactor σ hn hij x * T⁻¹ =
        (T * u x⁻¹ * T⁻¹) * (T * w * T⁻¹) * (T * u x * T⁻¹) * (T * ubar x⁻¹ * T⁻¹)⁻¹ := by
      rw [hhx]
      group
    have hb0 : (b : F) ≠ 0 := b.ne_zero
    have e2 : (b : F) * x⁻¹ = y⁻¹ := by
      simp only [y, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, x]
      ring
    have e3 : ((b⁻¹ * b⁻¹ : Fˣ) : F) * ((b : F) * x) = y := by
      simp only [y, Units.val_mul, Units.val_inv_eq_inv_val, x]
      field_simp
    have e4 : ((b * b : Fˣ) : F) * (((b⁻¹ : Fˣ) : F) * x⁻¹) = y⁻¹ := by
      simp only [y, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, x]
      field_simp
    rw [e1, cTu, cTu, cTub, hTwT]
    calc u ((b : F) * x⁻¹) * (w * M) * u ((b : F) * x) * (ubar (((b⁻¹ : Fˣ) : F) * x⁻¹))⁻¹
        = u ((b : F) * x⁻¹) * w * (M * u ((b : F) * x)) *
            (ubar (((b⁻¹ : Fˣ) : F) * x⁻¹))⁻¹ := by group
      _ = u ((b : F) * x⁻¹) * w * u (((b⁻¹ * b⁻¹ : Fˣ) : F) * ((b : F) * x)) *
            (M * (ubar (((b⁻¹ : Fˣ) : F) * x⁻¹))⁻¹) := by rw [cMu]; group
      _ = u ((b : F) * x⁻¹) * w * u (((b⁻¹ * b⁻¹ : Fˣ) : F) * ((b : F) * x)) *
            ((ubar (((b * b : Fˣ) : F) * (((b⁻¹ : Fˣ) : F) * x⁻¹)))⁻¹ * M) := by rw [cMub]
      _ = kpRankOneTorusFactor σ hn hij y * M := by
            rw [hhy, e2, e3, e4]
            group
  -- `T` is central in the covered torus
  have hcent : T * kpRankOneTorusFactor σ hn hij x * T⁻¹ = kpRankOneTorusFactor σ hn hij x := by
    have hmem := mem_leviPreimage_singletons_of_projection_eq σ
      ((projection_kpRankOneTorusFactor σ hn hij hx).trans (torusDiagonal_eq_diagonalUnits _).symm)
    have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle i η)).property ⟨_, hmem⟩)
    simp only [Subgroup.coe_mul] at hc
    rw [← hc, mul_inv_cancel_right]
  -- compare the coefficients
  have hfin : kpRankOneTorusFactor σ hn hij x = kpRankOneTorusFactor σ hn hij y * M := by
    rw [← hstep, hcent]
  rw [kpRankOneTorusFactor_eq σ hn hij hx, kpRankOneTorusFactor_eq σ hn hij hy, hMdef] at hfin
  change inl σ _ * _ = inl σ _ * _ * sectionMap σ (diagonalUnits (tM ^ n)) at hfin
  rw [mul_assoc, NormalizedTwoCocycle.Extension.sectionMap_mul, ← mul_assoc, ← map_mul, ← map_mul,
    hσ] at hfin
  have hpair : torusPairing H c (kpRootDiagonal i j ((Units.mk0 y hy)⁻¹)) (tM ^ n) = 1 := by
    rw [map_pow, hA]
  have htuple : kpRootDiagonal i j ((Units.mk0 y hy)⁻¹) * tM ^ n =
      kpRootDiagonal i j ((Units.mk0 x hx)⁻¹) := by
    have hY : Units.mk0 y hy = X * b⁻¹ := Units.ext rfl
    have hX : Units.mk0 x hx = X := Units.ext rfl
    rw [hY, hX, htM, mul_pow, inv_pow, ← Pi.mulSingle_pow, ← Pi.mulSingle_pow, ← hbdef]
    funext k
    simp only [Pi.mul_apply, Pi.inv_apply, kpRootDiagonal_apply hij.ne, Pi.mulSingle_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [hpair, htuple, mul_one] at hfin
  have := mul_right_cancel hfin
  exact (NormalizedTwoCocycle.Extension.inl_injective σ this).symm

end TorusFactor

end Langlands.KazhdanPatterson
