import Langlands.Automorphic.CuspidalWhittaker.WhittakerCoefficient
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.GenuineBorelColumnLift

/-!
# Column Fourier coefficients of functions on a cover of `GL_{r+1}(𝔸_K)`

Let `p : E →* GL_{r+1}(𝔸_K)` be a cover with a lift `s` of `GL_{r+1}(K)`, a family `U` of lifts
of the standard block unipotent radicals, and a homomorphic lift `l` of the upper unitriangular
group `N(𝔸_K)` compatible with `U` and with `s` (`CompatibleBorelLift`; such a lift is
`borelUnipotentSplitting` when `p` is surjective with central kernel of finite exponent).

For a function `F` on `E`, `c < r` and `a₀ ∈ K`, the column coefficient is the Fourier coefficient
`colCoeff c F (e) = ∫_{(𝔸_K/K)^{r+1}} F(l(u_{c+1}(y)) e) ψ(a₀ y_c)⁻¹ dy`, `ψ` the standard
character `adelicCharacter K`. This is the cover form of the column coefficients of
`Langlands.Automorphic.CuspidalWhittaker`, and the proofs follow that module, with the
identities between upper unitriangular matrices transported to `E` by `l`.

The properties are tracked at the points of a subgroup `H` of `E` containing the lifted upper
unitriangular group and the lifted rational mirabolic matrices. At level `c` they are:
continuity, left invariance under the rational points of `Mir(c)` (identity in rows `≥ c` and
columns `> c`), vanishing of the block integrals over `i < m ≤ j ≤ c` for `1 ≤ m ≤ c`, and the
transformation law by `ψ(a₀ ·)` of the superdiagonal entries in rows `≥ c` under upper unipotent
matrices whose columns `≤ c` are trivial. Continuity, the invariance and the transformation law
hold at all points of `E`; only the block integrals are tested at the points of `H`. Each column
step carries the properties of level `c + 1` to level `c`. For `c < r` and `a₀ ≠ 0`, a continuous
function with the rational mirabolic invariance of level `c + 1` and the block vanishing on `H` of
level `c + 1` whose column coefficient vanishes on `H` vanishes on `H`, provided `H` contains the
lifted rational mirabolic matrices (the Piatetski-Shapiro argument).
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u v

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic.CuspidalWhittaker

/-! ### Upper unitriangular membership -/

section Membership

variable {R : Type*} [CommRing R] {n : ℕ}

theorem mem_upperUnipotent_of_val {g : GeneralLinear n R} {M : Matrix (Fin n) (Fin n) R}
    (hg : (g : Matrix (Fin n) (Fin n) R) = 1 + M)
    (hM : ∀ i j : Fin n, (j : ℕ) ≤ i → M i j = 0) : g ∈ upperUnipotent n R := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [hg, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji),
      hM i j (Fin.lt_def.mp hji).le, add_zero]
  · rw [hg, Matrix.add_apply, Matrix.one_apply_eq, hM i i le_rfl, add_zero]

theorem colUnit_mem_upperUnipotent (c : Fin n) (v : Fin n → R) :
    colUnit c v ∈ upperUnipotent n R :=
  mem_upperUnipotent_of_val (colUnit_val c v) fun i j hji => by
    rw [colMat_apply, ite_eq_right_iff]
    rintro ⟨hi, hj⟩
    omega

theorem blkUnit_mem_upperUnipotent (m c : ℕ) (X : Fin n × Fin n → R) :
    blkUnit m c X ∈ upperUnipotent n R :=
  mem_upperUnipotent_of_val (blkUnit_val m c X) fun i j hji => by
    rw [blkMat_apply, ite_eq_right_iff]
    rintro ⟨hi, hj, -⟩
    omega

theorem mem_upperUnipotent_of_isUpperColId {c : ℕ} {u : GeneralLinear n R}
    (hu : IsUpperColId c u.val) : u ∈ upperUnipotent n R := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [hu i j (Or.inl (Fin.lt_def.mp hji).le), Matrix.one_apply_ne (ne_of_gt hji)]
  · rw [hu i i (Or.inl le_rfl), Matrix.one_apply_eq]

/-- Truncation of matrix coordinates to the columns `≤ c`. -/
def truncCols (c : ℕ) (X : Fin n × Fin n → R) : Fin n × Fin n → R :=
  fun q => if (q.2 : ℕ) ≤ c then X q else 0

theorem blkUnit_truncCols {r : ℕ} (m c : ℕ) (X : Fin (r + 1) × Fin (r + 1) → R) :
    blkUnit m c X = blkUnit m r (truncCols c X) := by
  apply Units.ext
  rw [blkUnit_val, blkUnit_val]
  congr 1
  ext i j
  simp only [blkMat_apply, truncCols]
  have hj := j.isLt
  by_cases h : (i : ℕ) < m ∧ m ≤ (j : ℕ) ∧ (j : ℕ) ≤ c
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1, by omega⟩, ite_eq_left h.2.2]
  · rw [ite_eq_right h]
    by_cases h' : (i : ℕ) < m ∧ m ≤ (j : ℕ) ∧ (j : ℕ) ≤ r
    · rw [ite_eq_left h', ite_eq_right (fun hc => h ⟨h'.1, h'.2.1, hc⟩)]
    · rw [ite_eq_right h']

theorem colUnit_eq_blkUnit (col : Fin n) (v : Fin n → R) :
    colUnit col v = blkUnit (col : ℕ) (col : ℕ) (updateCol 0 col v) := by
  apply Units.ext
  rw [colUnit_val, blkUnit_val]
  congr 1
  ext i j
  simp only [colMat_apply, blkMat_apply, updateCol, Pi.zero_apply]
  by_cases hj : (j : ℕ) = col
  · have hjc : j = col := Fin.ext hj
    subst hjc
    simp
  · have hjc : j ≠ col := fun e => hj (by rw [e])
    rw [ite_eq_right (fun h => hj h.2), ite_eq_right (fun h => hj (le_antisymm h.2.2 h.2.1))]

/-- The column elements `u_{col}(y)` as a homomorphism into the upper unitriangular group. -/
def colUnitHom (col : Fin n) : Multiplicative (Fin n → R) →* upperUnipotent n R where
  toFun y := ⟨colUnit col (Multiplicative.toAdd y), colUnit_mem_upperUnipotent col _⟩
  map_one' := Subtype.ext (colUnit_zero col)
  map_mul' _ _ := Subtype.ext (colUnit_mul col _ _).symm

@[simp] theorem colUnitHom_apply (col : Fin n) (y : Multiplicative (Fin n → R)) :
    ((colUnitHom col y : upperUnipotent n R) : GeneralLinear n R) =
      colUnit col (Multiplicative.toAdd y) :=
  rfl

end Membership

/-! ### Compatible lifts of the upper unitriangular group -/

section Lift

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K (r + 1)}
  {s : RationalGL K (r + 1) →* E}

theorem pow_surjective_multiplicative {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun a : Multiplicative (Fin (r + 1) → Adeles K) => a ^ n) := by
  intro y
  refine ⟨Multiplicative.ofAdd ((n : K)⁻¹ • Multiplicative.toAdd y), ?_⟩
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change Multiplicative.ofAdd (n • ((n : K)⁻¹ • Multiplicative.toAdd y)) = y
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hnK, one_smul]
  rfl

/-- **Conjugation of a lifted column element** by a lifted rational block matrix, for any
homomorphic lift `l` of `N(𝔸_K)` through a projection with central kernel of finite exponent:
`l(u_{col}(y)) s(g) = s(g) l(u_{col}(g⁻¹ y))` when `g` is the identity in the rows and columns
`≥ col`. The homomorphisms `y ↦ s(g)⁻¹ l(u_{col}(y)) s(g)` and `y ↦ l(u_{col}(g⁻¹ y))` have the
same projection under `p`; since the column group consists of `n`-th powers and the kernel of `p`
is central and killed by `n`, they are equal, which gives the displayed equation. -/
theorem conj_colUnit_of_proj {n : ℕ} (hn : 0 < n) (hcent : p.ker ≤ Subgroup.center E)
    (hpow : ∀ z ∈ p.ker, z ^ n = 1) (hs : ∀ g, p (s g) = AdelicGL.rational K (r + 1) g)
    (l : upperUnipotent (r + 1) (Adeles K) →* E) (hl : ∀ g, p (l g) = g.val)
    (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K) {g : RationalGL K (r + 1)}
    (hg : IsBlk (col : ℕ) g.val) :
    l (colUnitHom col (Multiplicative.ofAdd y)) * s g =
      s g * l (colUnitHom col (Multiplicative.ofAdd (ratMulVec (g⁻¹).val y))) := by
  have hblk : IsBlk (col : ℕ) (AdelicGL.rational K (r + 1) g).val := by
    rw [rational_val]
    exact hg.map _
  let q₁ : Multiplicative (Fin (r + 1) → Adeles K) →* E :=
    (MulAut.conj (s g)⁻¹).toMonoidHom.comp (l.comp (colUnitHom col))
  let q₂ : Multiplicative (Fin (r + 1) → Adeles K) →* E :=
    (l.comp (colUnitHom col)).comp (AddMonoidHom.toMultiplicative (ratMulVec (K := K) (g⁻¹).val))
  have hq : q₁ = q₂ := by
    refine hom_eq_of_pow_surjective hcent hpow (pow_surjective_multiplicative hn) q₁ q₂ ?_
    intro a
    change p ((s g)⁻¹ * l (colUnitHom col a) * (s g)⁻¹⁻¹) =
      p (l (colUnitHom col (Multiplicative.ofAdd (ratMulVec (g⁻¹).val (Multiplicative.toAdd a)))))
    rw [inv_inv, map_mul, map_mul, map_inv, hs, hl, hl, colUnitHom_apply, colUnitHom_apply,
      mul_assoc, colUnit_mul_of_isBlk _ _ hblk, ← mul_assoc, inv_mul_cancel, one_mul,
      rational_inv_val, toAdd_ofAdd, ratMulVec_apply]
  have h := DFunLike.congr_fun hq (Multiplicative.ofAdd y)
  change (s g)⁻¹ * l (colUnitHom col (Multiplicative.ofAdd y)) * (s g)⁻¹⁻¹ =
    l (colUnitHom col (Multiplicative.ofAdd (ratMulVec (g⁻¹).val y))) at h
  rw [← h]
  group

/-- A homomorphic lift `l` of the adelic upper unitriangular group `N(𝔸_K)` through `p` that
agrees with every block lift of `U` and with `s` on the rational upper unitriangular matrices, and
under which the lifted rational block matrices `s(g)`, `g` the identity in the rows and columns
`≥ col`, conjugate the lifted column elements of column `col` as the matrices do. -/
structure CompatibleBorelLift (U : UnipotentLiftFamily p s) where
  /-- The lift. -/
  toHom : upperUnipotent (r + 1) (Adeles K) →* E
  /-- `l` lifts the inclusion of `N(𝔸_K)` through `p`. -/
  proj : ∀ g, p (toHom g) = g.val
  /-- `l` agrees with the lifted block radicals of `U`. -/
  block : IsCompatibleBorelLift U toHom
  /-- `l` agrees with `s` on `N(K)`. -/
  rational : ∀ g : upperUnipotent (r + 1) K, toHom (rationalUpperUnipotent g) = s g.val
  /-- Lifted rational block matrices conjugate lifted column elements as the matrices do. -/
  conj_colUnit : ∀ (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K) (g : RationalGL K (r + 1)),
    IsBlk (col : ℕ) g.val → toHom (colUnitHom col (Multiplicative.ofAdd y)) * s g =
      s g * toHom (colUnitHom col (Multiplicative.ofAdd (ratMulVec (g⁻¹).val y)))

variable {U : UnipotentLiftFamily p s}

/-- The canonical splitting `borelUnipotentSplitting` is a compatible lift. -/
def CompatibleBorelLift.ofSplitting {n : ℕ} (hn : 0 < n) (hcent : p.ker ≤ Subgroup.center E)
    (hpow : ∀ z ∈ p.ker, z ^ n = 1) (hsurj : Function.Surjective p) :
    CompatibleBorelLift U where
  toHom := (borelUnipotentSplitting hcent hpow hn hsurj).val
  proj := (borelUnipotentSplitting hcent hpow hn hsurj).property
  block := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  rational := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  conj_colUnit col y _ hg := conj_colUnit_of_proj hn hcent hpow U.map_rational _
    (borelUnipotentSplitting hcent hpow hn hsurj).property col y hg

namespace CompatibleBorelLift

variable (L : CompatibleBorelLift U)

theorem toHom_eq_of_val {x y : upperUnipotent (r + 1) (Adeles K)}
    (h : (x : AdelicGL K (r + 1)) = y) : L.toHom x = L.toHom y :=
  congrArg L.toHom (Subtype.ext h)

/-- The lift of the column element `u_{col}(y) = colUnit col y`. -/
def colLift (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K) : E :=
  L.toHom (colUnitHom col (Multiplicative.ofAdd y))

/-- The lift of the block element `blkUnit m c X`. -/
def blkLift (m c : ℕ) (X : Fin (r + 1) × Fin (r + 1) → Adeles K) : E :=
  L.toHom ⟨blkUnit m c X, blkUnit_mem_upperUnipotent m c X⟩

theorem proj_colLift (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K) :
    p (L.colLift col y) = colUnit col y :=
  L.proj _

theorem colLift_mul (col : Fin (r + 1)) (v w : Fin (r + 1) → Adeles K) :
    L.colLift col v * L.colLift col w = L.colLift col (v + w) := by
  simp only [colLift, ← map_mul]
  rfl

@[simp] theorem colLift_zero (col : Fin (r + 1)) : L.colLift col 0 = 1 := by
  change L.toHom (colUnitHom col 1) = 1
  rw [map_one, map_one]

theorem colLift_congr (col : Fin (r + 1)) {v w : Fin (r + 1) → Adeles K}
    (h : ∀ i : Fin (r + 1), (i : ℕ) < col → v i = w i) : L.colLift col v = L.colLift col w :=
  L.toHom_eq_of_val (colUnit_congr col h)

theorem blkLift_mul (m c : ℕ) (X Y : Fin (r + 1) × Fin (r + 1) → Adeles K) :
    L.blkLift m c X * L.blkLift m c Y = L.blkLift m c (X + Y) := by
  rw [blkLift, blkLift, ← map_mul]
  exact L.toHom_eq_of_val (blkUnit_mul m c X Y)

theorem colLift_ratVec (col : Fin (r + 1)) (k : Fin (r + 1) → K) :
    L.colLift col (ratVec k) = s (colUnit col k) := by
  rw [← L.rational ⟨colUnit col k, colUnit_mem_upperUnipotent col k⟩]
  exact L.toHom_eq_of_val (rational_colUnit col k).symm

theorem blkLift_ratVec (m c : ℕ) (k : Fin (r + 1) × Fin (r + 1) → K) :
    L.blkLift m c (ratVec k) = s (blkUnit m c k) := by
  rw [← L.rational ⟨blkUnit m c k, blkUnit_mem_upperUnipotent m c k⟩]
  exact L.toHom_eq_of_val (rational_blkUnit m c k).symm

theorem blkLift_eq_lift {m : ℕ} (hab : m + (r + 1 - m) = r + 1) (c : ℕ)
    (X : Fin (r + 1) × Fin (r + 1) → Adeles K) :
    L.blkLift m c X = U.lift hab (Multiplicative.ofAdd (blockPart hab (truncCols c X))) := by
  rw [← L.block hab]
  refine L.toHom_eq_of_val ?_
  change blkUnit m c X = blockUnipotent hab (blockPart hab (truncCols c X))
  rw [blkUnit_truncCols m c X, blkUnit_eq_blockUnipotent hab]

theorem continuous_blkLift {m : ℕ} (hm : m ≤ r + 1) (c : ℕ) : Continuous (L.blkLift m c) := by
  have hab : m + (r + 1 - m) = r + 1 := by omega
  have h : L.blkLift m c = fun X =>
      U.lift hab (Multiplicative.ofAdd (blockPart hab (truncCols c X))) :=
    funext (L.blkLift_eq_lift hab c)
  rw [h]
  refine (U.continuous_lift hab).comp (continuous_ofAdd.comp ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [blockPart, truncCols, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem colLift_eq_blkLift (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K) :
    L.colLift col y = L.blkLift (col : ℕ) (col : ℕ) (updateCol 0 col y) :=
  L.toHom_eq_of_val (colUnit_eq_blkUnit col y)

theorem continuous_colLift (col : Fin (r + 1)) : Continuous (L.colLift col) := by
  have h : L.colLift col = fun y => L.blkLift (col : ℕ) (col : ℕ) (updateCol 0 col y) :=
    funext (L.colLift_eq_blkLift col)
  rw [h]
  exact (L.continuous_blkLift (by have := col.isLt; omega) _).comp
    ((continuous_updateCol col).comp (continuous_const.prodMk continuous_id))

/-- **Conjugation of a lifted column element** by a lifted rational block matrix. -/
theorem colLift_mul_of_isBlk (col : Fin (r + 1)) (y : Fin (r + 1) → Adeles K)
    {g : RationalGL K (r + 1)} (hg : IsBlk (col : ℕ) g.val) :
    L.colLift col y * s g = s g * L.colLift col (ratMulVec (g⁻¹).val y) :=
  L.conj_colUnit col y g hg

theorem colLift_truncVec_mul_blkLift (col : Fin (r + 1)) {m c : ℕ} (hm : m ≤ c)
    (hcol : (col : ℕ) = c + 1) (X : Fin (r + 1) × Fin (r + 1) → Adeles K)
    (z : Fin (r + 1) → Adeles K) :
    L.colLift col (truncVec m z) * L.blkLift m c X = L.blkLift m (c + 1) (updateCol X col z) := by
  rw [colLift, blkLift, blkLift, ← map_mul]
  exact L.toHom_eq_of_val (colUnit_truncVec_mul_blkUnit col hm hcol X z)

theorem colLift_mul_blkLift_split (col : Fin (r + 1)) {m c : ℕ} (hm : m ≤ c)
    (hcol : (col : ℕ) = c + 1) (X : Fin (r + 1) × Fin (r + 1) → Adeles K)
    (y : Fin (r + 1) → Adeles K) :
    L.colLift col y * L.blkLift m c X =
      L.colLift col (truncVec m y - blkMat m c X *ᵥ (y - truncVec m y)) * L.blkLift m c X *
        L.colLift col (y - truncVec m y) := by
  rw [colLift, colLift, colLift, blkLift, ← map_mul, ← map_mul, ← map_mul]
  exact L.toHom_eq_of_val (colUnit_mul_blkUnit_split col hm hcol X y)

theorem blkLift_updateCol_mul_colLift (col : Fin (r + 1)) {m c : ℕ} (hm : m ≤ c)
    (hcol : (col : ℕ) = c + 1) (X : Fin (r + 1) × Fin (r + 1) → Adeles K)
    (z w : Fin (r + 1) → Adeles K) :
    L.blkLift m (c + 1) (updateCol X col z) * L.colLift col w =
      L.colLift col w * L.blkLift m (c + 1) (updateCol X col (z + blkMat m c X *ᵥ w)) := by
  rw [colLift, blkLift, blkLift, ← map_mul, ← map_mul]
  exact L.toHom_eq_of_val (blkUnit_updateCol_mul_colUnit col hm hcol X z w)

theorem blkLift_eq_colLift (col : Fin (r + 1)) {c : ℕ} (hcol : (col : ℕ) = c + 1)
    (X : Fin (r + 1) × Fin (r + 1) → Adeles K) :
    L.blkLift (c + 1) (c + 1) X = L.colLift col (colProj col X) :=
  L.toHom_eq_of_val (blkUnit_eq_colUnit col hcol X)

theorem toHom_mul_mem {H : Subgroup E} (hH : ∀ u, L.toHom u ∈ H)
    (u : upperUnipotent (r + 1) (Adeles K)) {e : E} (he : e ∈ H) : L.toHom u * e ∈ H :=
  H.mul_mem (hH u) he

theorem colLift_mul_mem {H : Subgroup E} (hH : ∀ u, L.toHom u ∈ H) (col : Fin (r + 1))
    (y : Fin (r + 1) → Adeles K) {e : E} (he : e ∈ H) : L.colLift col y * e ∈ H :=
  H.mul_mem (hH _) he

end CompatibleBorelLift

end Lift

/-! ### Column coefficients -/

section Coefficients

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K (r + 1)}
  {s : RationalGL K (r + 1) →* E} {U : UnipotentLiftFamily p s}

/-- Left invariance under the lifts `s(γ)` of the rational points of `Mir(c)`. -/
def RationalMirInvariant (s : RationalGL K (r + 1) →* E) (c : ℕ) (F : E → ℂ) : Prop :=
  ∀ γ : RationalGL K (r + 1), IsMir c γ.val → ∀ e, F (s γ * e) = F e

theorem RationalMirInvariant.mono {c c' : ℕ} {F : E → ℂ} (hF : RationalMirInvariant s c' F)
    (hc : c ≤ c') : RationalMirInvariant s c F :=
  fun γ hγ e => hF γ (hγ.mono hc) e

theorem RationalMirInvariant.colLift {c : ℕ} {F : E → ℂ} (hF : RationalMirInvariant s c F)
    (L : CompatibleBorelLift U) (col : Fin (r + 1)) (hcol : (col : ℕ) ≤ c)
    (k : Fin (r + 1) → K) (e : E) : F (L.colLift col (ratVec k) * e) = F e := by
  rw [L.colLift_ratVec]
  exact hF _ ((isMir_colUnit col k).mono hcol) e

theorem RationalMirInvariant.blkLift {c : ℕ} {F : E → ℂ} (hF : RationalMirInvariant s c F)
    (L : CompatibleBorelLift U) {m c₀ : ℕ} (hm : m ≤ c) (hc₀ : c₀ ≤ c)
    (k : Fin (r + 1) × Fin (r + 1) → K) (e : E) : F (L.blkLift m c₀ (ratVec k) * e) = F e := by
  rw [L.blkLift_ratVec]
  exact hF _ (isMir_blkUnit hm hc₀ k) e

namespace CompatibleBorelLift

variable (L : CompatibleBorelLift U) (a₀ : K)

/-- The Fourier coefficient along column `c + 1` at the character `y ↦ ψ(a₀ y_c)`, `ψ` the
standard character `adelicCharacter K`: `e ↦ ∫_{(𝔸_K/K)^{r+1}} F(l(u_{c+1}(y)) e) ψ(a₀ y_c)⁻¹ dy`
for `c < r`, and `F` itself for `c ≥ r`. -/
def colCoeff (c : ℕ) (F : E → ℂ) (e : E) : ℂ :=
  if h : c < r then
    fourierCoeff (fun y => F (L.colLift (colIdx c h) y * e)) (Pi.single (charIdx c h) a₀)
  else F e

theorem colCoeff_eq {c : ℕ} (h : c < r) (F : E → ℂ) (e : E) :
    L.colCoeff a₀ c F e =
      fourierCoeff (fun y => F (L.colLift (colIdx c h) y * e)) (Pi.single (charIdx c h) a₀) := by
  rw [colCoeff, dite_eq_left h]

variable {L a₀}

theorem isPeriodic_col {c : ℕ} (h : c < r) {F : E → ℂ} (hF : RationalMirInvariant s (c + 1) F)
    (e : E) : IsPeriodic (fun y => F (L.colLift (colIdx c h) y * e)) := by
  intro y k
  beta_reduce
  rw [show y + ratVec k = ratVec k + y from add_comm _ _, ← L.colLift_mul, mul_assoc]
  exact hF.colLift L _ le_rfl k _

theorem continuous_col {c : ℕ} (h : c < r) {F : E → ℂ} (hF : Continuous F) :
    Continuous (fun q : E × (Fin (r + 1) → Adeles K) => F (L.colLift (colIdx c h) q.2 * q.1)) :=
  hF.comp (((L.continuous_colLift (colIdx c h)).comp continuous_snd).mul continuous_fst)

theorem continuous_col_apply {c : ℕ} (h : c < r) {F : E → ℂ} (hF : Continuous F) (x : E) :
    Continuous (fun y : Fin (r + 1) → Adeles K => F (L.colLift (colIdx c h) y * x)) :=
  hF.comp ((L.continuous_colLift _).mul continuous_const)

theorem continuous_colCoeff {c : ℕ} {F : E → ℂ} (hFc : Continuous F)
    (hFi : RationalMirInvariant s (c + 1) F) : Continuous (L.colCoeff a₀ c F) := by
  by_cases h : c < r
  · have : L.colCoeff a₀ c F = fun e =>
        torusIntegral (Fin (r + 1)) (fun y => F (L.colLift (colIdx c h) y * e) *
          conj (pairingCharacter (Pi.single (charIdx c h) a₀) y)) :=
      funext fun e => colCoeff_eq L a₀ h F e
    rw [this]
    refine continuous_torusIntegral (F := fun e y => F (L.colLift (colIdx c h) y * e) *
      conj (pairingCharacter (Pi.single (charIdx c h) a₀) y)) ?_ ?_
    · exact (continuous_col h hFc).mul (Complex.continuous_conj.comp
        ((continuous_pairingCharacter _).comp continuous_snd))
    · intro e
      exact (isPeriodic_col h hFi e).mul (isPeriodic_conj_pairingCharacter _)
  · have : L.colCoeff a₀ c F = F := funext fun e => by rw [colCoeff, dite_eq_right h]
    rwa [this]

/-- **Invariance step**: the column coefficient of a `Mir(c+1)`-invariant function is
`Mir(c)`-invariant. -/
theorem mirInvariant_colCoeff {c : ℕ} (h : c < r) {F : E → ℂ} (hFc : Continuous F)
    (hFi : RationalMirInvariant s (c + 1) F) :
    RationalMirInvariant s c (L.colCoeff a₀ c F) := by
  intro γ hγ g
  have hblk : IsBlk ((colIdx c h : ℕ)) γ.val := hγ.isBlk_succ
  have hconj : ∀ y, F (L.colLift (colIdx c h) y * (s γ * g)) =
      F (L.colLift (colIdx c h) (ratMulVec (γ⁻¹).val y) * g) := by
    intro y
    rw [← mul_assoc, L.colLift_mul_of_isBlk _ _ hblk, mul_assoc]
    exact hFi γ (hγ.mono (Nat.le_succ c)) _
  rw [colCoeff_eq L a₀ h, colCoeff_eq L a₀ h]
  simp_rw [hconj]
  have hrow : Matrix.vecMul (Pi.single (charIdx c h) a₀) γ.val = Pi.single (charIdx c h) a₀ := by
    funext j
    rw [Matrix.single_vecMul, Pi.smul_apply, Matrix.row_apply,
      hγ (charIdx c h) j (Or.inl le_rfl), Matrix.one_apply, Pi.single_apply, smul_eq_mul]
    by_cases hj : j = charIdx c h
    · subst hj
      simp
    · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, mul_zero]
  have := fourierCoeff_ratMulVec (f := fun w => F (L.colLift (colIdx c h)
      (ratMulVec (γ⁻¹).val w) * g)) ?_ ?_ γ (Pi.single (charIdx c h) a₀)
  · rw [hrow] at this
    rw [← this]
    congr 1
    funext w
    rw [ratMulVec_ratMulVec, Units.inv_mul, ratMulVec_one]
  · exact (isPeriodic_col h hFi g).comp (preservesRational_ratMulVec _)
  · exact (continuous_col_apply h hFc g).comp (continuous_ratMulVec _)

variable (L a₀)

/-- The transformation law under the lifted upper unitriangular matrices with trivial
columns `≤ c`: `F(l(u) e) = ψ(a₀ ∑_{i ≥ c} u_{i,i+1}) F(e)`. -/
def Equivariant (c : ℕ) (F : E → ℂ) : Prop :=
  ∀ (u : upperUnipotent (r + 1) (Adeles K)) (e : E),
    IsUpperColId c (u : AdelicGL K (r + 1)).val →
      F (L.toHom u * e) =
        (adelicCharacter K (algebraMap K (Adeles K) a₀ * superSum c (u : AdelicGL K (r + 1))) : ℂ) *
          F e

variable {L a₀}

/-- **Equivariance step**. -/
theorem equivariant_colCoeff {c : ℕ} (h : c < r) {F : E → ℂ}
    (hFi : RationalMirInvariant s (c + 1) F) (hFe : L.Equivariant a₀ (c + 1) F) :
    L.Equivariant a₀ c (L.colCoeff a₀ c F) := by
  intro u g hu
  rw [colCoeff_eq L a₀ h, colCoeff_eq L a₀ h]
  unfold fourierCoeff
  set col := colIdx c h with hcol_def
  set ea : Fin (r + 1) → K := Pi.single (charIdx c h) a₀ with hea
  set y0 : Fin (r + 1) → Adeles K := fun i => (u : AdelicGL K (r + 1)).val i col with hy0
  set u' : upperUnipotent (r + 1) (Adeles K) :=
    colUnitHom col (Multiplicative.ofAdd (-y0)) * u with hu'_def
  obtain ⟨hu'0, hrow'⟩ := isUpperColId_peel (U := (u : AdelicGL K (r + 1)).val) col
    (colIdx_val c h) hu
  have hu' : IsUpperColId (c + 1) (u' : AdelicGL K (r + 1)).val := hu'0
  have hu_eq : u = colUnitHom col (Multiplicative.ofAdd y0) * u' := by
    rw [hu'_def, ← mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one,
      one_mul]
  have hSS' : superSum (c + 1) (u' : AdelicGL K (r + 1)) =
      superSum (c + 1) (u : AdelicGL K (r + 1)) :=
    superSum_congr (u := (u' : AdelicGL K (r + 1))) (v := (u : AdelicGL K (r + 1))) hrow'
  have key : ∀ y, F (L.colLift col y * (L.toHom u * g)) =
      (adelicCharacter K (algebraMap K (Adeles K) a₀ * superSum (c + 1) (u : AdelicGL K (r + 1))) :
        ℂ) * F (L.colLift col (y + y0) * g) := by
    intro y
    obtain ⟨hu'', hrow''⟩ := isUpperColId_conj (U := (u' : AdelicGL K (r + 1)).val) col
      (colIdx_val c h) hu' (y + y0)
    have hN : colUnitHom col (Multiplicative.ofAdd y) * u =
        colUnitHom col (Multiplicative.ofAdd (y + y0)) * u' *
          colUnitHom col (Multiplicative.ofAdd (-(y + y0))) *
            colUnitHom col (Multiplicative.ofAdd (y + y0)) := by
      have h1 : colUnitHom col (Multiplicative.ofAdd y) *
          colUnitHom col (Multiplicative.ofAdd y0) =
            colUnitHom col (Multiplicative.ofAdd (y + y0)) := (map_mul _ _ _).symm
      have h2 : colUnitHom col (Multiplicative.ofAdd (-(y + y0))) *
          colUnitHom col (Multiplicative.ofAdd (y + y0)) = 1 := by
        rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
      rw [hu_eq, ← mul_assoc, h1,
        mul_assoc (colUnitHom col (Multiplicative.ofAdd (y + y0)) * u'), h2, mul_one]
    have e1 : L.colLift col y * (L.toHom u * g) =
        L.toHom (colUnitHom col (Multiplicative.ofAdd (y + y0)) * u' *
          colUnitHom col (Multiplicative.ofAdd (-(y + y0)))) * (L.colLift col (y + y0) * g) := by
      rw [colLift, colLift, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hN]
    rw [e1, hFe (colUnitHom col (Multiplicative.ofAdd (y + y0)) * u' *
      colUnitHom col (Multiplicative.ofAdd (-(y + y0)))) _ hu'',
      superSum_congr (v := (u' : AdelicGL K (r + 1))) (fun i j hi => hrow'' i j hi), hSS']
  simp_rw [key, mul_assoc]
  rw [torusIntegral_const_mul]
  have htr := torusIntegral_add_right
    (f := fun y => F (L.colLift col y * g) * conj (pairingCharacter ea (y + -y0)))
    ((isPeriodic_col h hFi g).mul ((isPeriodic_conj_pairingCharacter ea).comp_add (-y0))) y0
  simp only [add_neg_cancel_right] at htr
  rw [htr]
  have hsplit : ∀ y, F (L.colLift col y * g) * conj (pairingCharacter ea (y + -y0)) =
      F (L.colLift col y * g) * conj (pairingCharacter ea y) * pairingCharacter ea y0 := by
    intro y
    rw [pairingCharacter_add_right, pairingCharacter_neg_right, map_mul, Complex.conj_conj,
      mul_assoc]
  simp_rw [hsplit]
  rw [torusIntegral_mul_const, superSum_succ h (u : AdelicGL K (r + 1)), mul_add,
    AddChar.map_add_eq_mul, Circle.coe_mul, hea, pairingCharacter_single]
  ring

variable (L) in
/-- The block integrals over `i < m ≤ j ≤ c`, `1 ≤ m ≤ c`, vanish at the points of `H`. -/
def BlockVanishing (H : Subgroup E) (c : ℕ) (F : E → ℂ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ c → ∀ e ∈ H,
    torusIntegral (Fin (r + 1) × Fin (r + 1)) (fun X => F (L.blkLift m c X * e)) = 0

theorem isPeriodic_blk {c' : ℕ} {F : E → ℂ} (hF : RationalMirInvariant s c' F) {m c : ℕ}
    (hm : m ≤ c') (hc : c ≤ c') (e : E) : IsPeriodic (fun X => F (L.blkLift m c X * e)) := by
  intro X k
  beta_reduce
  rw [show X + ratVec k = ratVec k + X from add_comm _ _, ← L.blkLift_mul, mul_assoc]
  exact hF.blkLift L hm hc k _

theorem isPeriodic_blk_updateCol {c : ℕ} {F : E → ℂ} (hF : RationalMirInvariant s (c + 1) F)
    {m : ℕ} (hm : m ≤ c + 1) (col : Fin (r + 1)) (X : Fin (r + 1) × Fin (r + 1) → Adeles K)
    (e : E) : IsPeriodic (fun z => F (L.blkLift m (c + 1) (updateCol X col z) * e)) := by
  intro z k
  beta_reduce
  have e' : updateCol X col (z + ratVec k) = ratVec (updateCol 0 col k) + updateCol X col z := by
    funext q
    simp only [updateCol, Pi.add_apply, ratVec_apply, Pi.zero_apply]
    split_ifs <;> simp [add_comm]
  rw [e', ← L.blkLift_mul, mul_assoc]
  exact hF.blkLift L hm le_rfl _ _

/-- **Cuspidality step**: block vanishing descends to the column coefficient. -/
theorem blockVanishing_colCoeff {H : Subgroup E} (hH : ∀ u, L.toHom u ∈ H) {c : ℕ} (h : c < r)
    {F : E → ℂ} (hFc : Continuous F) (hFi : RationalMirInvariant s (c + 1) F)
    (hFb : L.BlockVanishing H (c + 1) F) : L.BlockVanishing H c (L.colCoeff a₀ c F) := by
  intro m hm1 hmc g0 hg0
  have hcol : ((colIdx c h : Fin (r + 1)) : ℕ) = c + 1 := colIdx_val c h
  set col := colIdx c h with hcol_def
  set ea : Fin (r + 1) → K := Pi.single (charIdx c h) a₀ with hea
  set χ : (Fin (r + 1) → Adeles K) → ℂ := fun y => conj (pairingCharacter ea y) with hχ
  set Q : (Fin (r + 1) → Adeles K) → (Fin (r + 1) → Adeles K) := fun y => y - truncVec m y
    with hQ
  set Ψ : (Fin (r + 1) × Fin (r + 1) → Adeles K) → (Fin (r + 1) → Adeles K) → ℂ :=
    fun X y => torusIntegral (Fin (r + 1))
      (fun z => F (L.blkLift m (c + 1) (updateCol X col z) * (L.colLift col (Q y) * g0))) with hΨ
  have hχP : ∀ y z, χ (y + truncVec m z) = χ y := by
    intro y z
    simp only [hχ]
    rw [pairingCharacter_add_right, hea, pairingCharacter_single (charIdx c h) a₀ (truncVec m z)]
    have : truncVec m z (charIdx c h) = 0 :=
      ite_eq_right (show ¬(((charIdx c h : Fin (r + 1)) : ℕ) < m) by rw [charIdx_val]; omega)
    rw [this, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  have hχper : IsPeriodic χ := isPeriodic_conj_pairingCharacter ea
  have hχc : Continuous χ := continuous_conj_pairingCharacter ea
  -- Step A: the column coefficient of a block translate.
  have hA : ∀ X, L.colCoeff a₀ c F (L.blkLift m c X * g0) =
      torusIntegral (Fin (r + 1)) (fun y => χ y * Ψ X y) := by
    intro X
    rw [colCoeff_eq L a₀ h]
    unfold fourierCoeff
    set Φ : (Fin (r + 1) → Adeles K) → ℂ :=
      fun y => F (L.colLift col y * (L.blkLift m c X * g0)) * χ y with hΦ
    have hΦper : IsPeriodic Φ := (isPeriodic_col h hFi _).mul hχper
    have hΦc : Continuous Φ := (continuous_col_apply h hFc _).mul hχc
    change torusIntegral _ Φ = _
    have h1 : torusIntegral (Fin (r + 1)) Φ = torusIntegral (Fin (r + 1))
        (fun z => torusIntegral (Fin (r + 1)) (fun y => Φ (y + truncVec m z))) := by
      symm
      calc torusIntegral (Fin (r + 1))
            (fun z => torusIntegral (Fin (r + 1)) (fun y => Φ (y + truncVec m z)))
          = torusIntegral (Fin (r + 1)) (fun _ => torusIntegral (Fin (r + 1)) Φ) :=
            torusIntegral_congr fun z => torusIntegral_add_right hΦper _
        _ = torusIntegral (Fin (r + 1)) Φ := torusIntegral_const _
    have h2 : torusIntegral (Fin (r + 1))
          (fun z => torusIntegral (Fin (r + 1)) (fun y => Φ (y + truncVec m z))) =
        torusIntegral (Fin (r + 1))
          (fun y => torusIntegral (Fin (r + 1)) (fun z => Φ (y + truncVec m z))) := by
      refine torusIntegral_comm (F := fun z y => Φ (y + truncVec m z)) ?_ ?_
      · exact hΦc.comp (continuous_snd.add ((continuous_truncVec m).comp continuous_fst))
      · intro z y k l
        have e1 : y + ratVec l + truncVec m (z + ratVec k) =
            y + truncVec m z + ratVec (l + truncVec m k) := by
          funext i
          simp only [truncVec, Pi.add_apply, ratVec_apply, map_add]
          split_ifs <;> (try simp only [map_zero, add_zero])
          abel
        rw [e1, hΦper]
    have h3 : ∀ y, torusIntegral (Fin (r + 1)) (fun z => Φ (y + truncVec m z)) = χ y * Ψ X y := by
      intro y
      set w := truncVec m y - blkMat m c X *ᵥ Q y with hw
      have hmat : ∀ z, L.colLift col (y + truncVec m z) * (L.blkLift m c X * g0) =
          L.colLift col (truncVec m (z + w)) * L.blkLift m c X * (L.colLift col (Q y) * g0) := by
        intro z
        have hP : truncVec m (y + truncVec m z) = truncVec m y + truncVec m z := by
          rw [truncVec_add, truncVec_truncVec]
        have hQy : y + truncVec m z - truncVec m (y + truncVec m z) = Q y := by
          rw [hP]
          show y + truncVec m z - (truncVec m y + truncVec m z) = y - truncVec m y
          abel
        have hv : truncVec m (y + truncVec m z) -
            blkMat m c X *ᵥ (y + truncVec m z - truncVec m (y + truncVec m z)) =
            truncVec m (z + w) := by
          rw [hQy, hP, hw, truncVec_add, truncVec_sub, truncVec_truncVec, truncVec_blkMat_mulVec]
          abel
        rw [← mul_assoc, L.colLift_mul_blkLift_split col hmc hcol, hv, hQy, mul_assoc]
      set G : (Fin (r + 1) → Adeles K) → ℂ :=
        fun z => F (L.colLift col (truncVec m z) * L.blkLift m c X * (L.colLift col (Q y) * g0))
        with hG
      have hGper : IsPeriodic G := by
        intro z k
        simp only [hG]
        rw [truncVec_add, show truncVec m (ratVec k) = ratVec (truncVec m k) by
          funext i; simp only [truncVec, ratVec_apply]; split_ifs <;> simp,
          show truncVec m z + ratVec (truncVec m k) = ratVec (truncVec m k) + truncVec m z from
            add_comm _ _, ← L.colLift_mul, mul_assoc, mul_assoc, mul_assoc]
        rw [hFi.colLift L col hcol.le _ _]
      have hGeq : ∀ z, G z =
          F (L.blkLift m (c + 1) (updateCol X col z) * (L.colLift col (Q y) * g0)) := by
        intro z
        simp only [hG]
        rw [L.colLift_truncVec_mul_blkLift col hmc hcol]
      calc torusIntegral (Fin (r + 1)) (fun z => Φ (y + truncVec m z))
          = torusIntegral (Fin (r + 1)) (fun z => G (z + w) * χ y) := by
            refine torusIntegral_congr fun z => ?_
            simp only [hΦ, hG]
            rw [hχP, hmat]
        _ = torusIntegral (Fin (r + 1)) G * χ y := by
            rw [torusIntegral_mul_const, torusIntegral_add_right hGper]
        _ = χ y * Ψ X y := by
            rw [mul_comm, hΨ]
            congr 1
            exact torusIntegral_congr hGeq
    rw [h1, h2]
    exact torusIntegral_congr h3
  -- Step B: Fubini in `(X, y)`.
  have hΨc : Continuous (Function.uncurry Ψ) := by
    refine continuous_torusIntegral
      (F := fun (q : (Fin (r + 1) × Fin (r + 1) → Adeles K) × (Fin (r + 1) → Adeles K)) z =>
        F (L.blkLift m (c + 1) (updateCol q.1 col z) * (L.colLift col (Q q.2) * g0))) ?_ ?_
    · refine hFc.comp (((L.continuous_blkLift (by omega) (c + 1)).comp
        ((continuous_updateCol col).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul
        (((L.continuous_colLift col).comp ?_).mul continuous_const))
      exact (continuous_snd.comp continuous_fst).sub
        ((continuous_truncVec m).comp (continuous_snd.comp continuous_fst))
    · intro q
      exact isPeriodic_blk_updateCol hFi (by omega) col q.1 _
  have hΨX : ∀ X y k, Ψ (X + ratVec k) y = Ψ X y := by
    intro X y k
    simp only [hΨ]
    refine torusIntegral_congr fun z => ?_
    have e1 : updateCol (X + ratVec k) col z = ratVec (updateCol k col 0) + updateCol X col z := by
      funext q
      simp only [updateCol, Pi.add_apply, ratVec_apply, Pi.zero_apply]
      split_ifs <;> simp [add_comm]
    rw [e1, ← L.blkLift_mul, mul_assoc]
    exact hFi.blkLift L (by omega) le_rfl _ _
  have hΨy : ∀ X y l, Ψ X (y + ratVec l) = Ψ X y := by
    intro X y l
    set q : Fin (r + 1) → K := l - truncVec m l with hq
    have eQ : Q (y + ratVec l) = ratVec q + Q y := by
      funext i
      simp only [hQ, hq, truncVec, Pi.add_apply, Pi.sub_apply, ratVec_apply]
      split_ifs
      · rw [sub_self, sub_self, sub_self, map_zero, add_zero]
      · rw [sub_zero, sub_zero, sub_zero, add_comm]
    simp only [hΨ]
    rw [eQ]
    have hper := isPeriodic_blk_updateCol (L := L) hFi (by omega : m ≤ c + 1) col X
      (L.colLift col (Q y) * g0)
    rw [← torusIntegral_add_right hper (blkMat m c X *ᵥ ratVec q)]
    refine torusIntegral_congr fun z => ?_
    rw [← L.colLift_mul, mul_assoc (L.colLift col (ratVec q)),
      ← mul_assoc (L.blkLift m (c + 1) (updateCol X col z)),
      L.blkLift_updateCol_mul_colLift col hmc hcol, mul_assoc, hFi.colLift L col hcol.le _ _]
  have hB : torusIntegral (Fin (r + 1) × Fin (r + 1))
        (fun X => torusIntegral (Fin (r + 1)) (fun y => χ y * Ψ X y)) =
      torusIntegral (Fin (r + 1))
        (fun y => torusIntegral (Fin (r + 1) × Fin (r + 1)) (fun X => χ y * Ψ X y)) := by
    refine torusIntegral_comm (F := fun X y => χ y * Ψ X y) ?_ ?_
    · exact (hχc.comp continuous_snd).mul hΨc
    · intro X y k l
      rw [hχper, hΨX, hΨy]
  -- Step C: the inner integral vanishes by block vanishing at level `c + 1`.
  have hC : ∀ y, torusIntegral (Fin (r + 1) × Fin (r + 1)) (fun X => χ y * Ψ X y) = 0 := by
    intro y
    rw [torusIntegral_const_mul]
    simp only [hΨ]
    rw [torusIntegral_updateCol
      (G := fun X => F (L.blkLift m (c + 1) X * (L.colLift col (Q y) * g0)))
      (isPeriodic_blk hFi (by omega) le_rfl _)
      (hFc.comp ((L.continuous_blkLift (by omega) (c + 1)).mul continuous_const)),
      hFb m hm1 (by omega) _ (L.colLift_mul_mem hH col _ hg0), mul_zero]
  simp_rw [hA]
  rw [hB]
  simp_rw [hC]
  exact torusIntegral_const 0

/-- Fourier coefficients along a column under a lifted rational block matrix. -/
theorem fourierCoeff_col_transform {c : ℕ} (h : c < r) {F : E → ℂ} (hFc : Continuous F)
    (hFi : RationalMirInvariant s (c + 1) F) (β : RationalGL K (r + 1))
    (hβ : IsBlk (c + 1) β.val) (g : E) (a : Fin (r + 1) → K) :
    fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a =
      fourierCoeff (fun y => F (L.colLift (colIdx c h) y * (s β⁻¹ * g)))
        (Matrix.vecMul a β.val) := by
  have hblk : IsBlk (((colIdx c h : Fin (r + 1)) : ℕ)) β.val := hβ
  have hconj : ∀ y : Fin (r + 1) → Adeles K, F (L.colLift (colIdx c h) y * g) =
      F (L.colLift (colIdx c h) (ratMulVec (β⁻¹).val y) * (s β⁻¹ * g)) := by
    intro y
    have e : L.colLift (colIdx c h) y * g =
        s β * (L.colLift (colIdx c h) (ratMulVec (β⁻¹).val y) * (s β⁻¹ * g)) := by
      rw [← mul_assoc, ← mul_assoc, ← L.colLift_mul_of_isBlk _ _ hblk,
        mul_assoc (L.colLift (colIdx c h) y), ← map_mul s β β⁻¹, mul_inv_cancel, map_one,
        mul_one]
    rw [e]
    exact hFi β hβ.isMir _
  have hrw : (fun y : Fin (r + 1) → Adeles K => F (L.colLift (colIdx c h) y * g)) =
      fun y : Fin (r + 1) → Adeles K =>
        (fun w : Fin (r + 1) → Adeles K => F (L.colLift (colIdx c h) w * (s β⁻¹ * g)))
        (ratMulVec (β⁻¹).val y) := funext hconj
  rw [hrw]
  have hvec : a = Matrix.vecMul (Matrix.vecMul a β.val) (β⁻¹).val := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  conv_lhs => rw [hvec]
  have hper := isPeriodic_col (L := L) h hFi (s β⁻¹ * g)
  have hcont := continuous_col_apply (L := L) h hFc (s β⁻¹ * g)
  exact fourierCoeff_ratMulVec hper hcont β⁻¹ (Matrix.vecMul a β.val)

/-- **Nonvanishing step**: if a column coefficient vanishes at the points of `H`, so does the
function. -/
theorem eq_zero_of_colCoeff_eq_zero {H : Subgroup E}
    (hHs : ∀ γ : RationalGL K (r + 1), IsMir r γ.val → s γ ∈ H) (ha₀ : a₀ ≠ 0) {c : ℕ}
    (h : c < r) {F : E → ℂ} (hFc : Continuous F) (hFi : RationalMirInvariant s (c + 1) F)
    (hFb : L.BlockVanishing H (c + 1) F) (h0 : ∀ e ∈ H, L.colCoeff a₀ c F e = 0) {g : E}
    (hg : g ∈ H) : F g = 0 := by
  have hcol : ((colIdx c h : Fin (r + 1)) : ℕ) = c + 1 := colIdx_val c h
  have hfc : ∀ g : E,
      Continuous (fun y : Fin (r + 1) → Adeles K => F (L.colLift (colIdx c h) y * g)) :=
    continuous_col_apply h hFc
  have hsH : ∀ β : RationalGL K (r + 1), IsBlk (c + 1) β.val → ∀ e ∈ H, s β * e ∈ H :=
    fun β hβ e he => H.mul_mem (hHs β (hβ.isMir.mono (by omega))) he
  -- Characters supported in rows `≤ c` with nonzero entry in row `c`.
  have caseB : ∀ g ∈ H, ∀ a : Fin (r + 1) → K,
      (∀ i : Fin (r + 1), c + 1 ≤ (i : ℕ) → a i = 0) →
      a (charIdx c h) ≠ 0 → fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a = 0 := by
    intro g hg a hsupp hac
    set δM : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
      Matrix.updateRow 1 (charIdx c h) (a₀⁻¹ • a) with hδM
    have hlow : δM.IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      rw [hδM, Matrix.updateRow_apply]
      split_ifs with hi
      · subst hi
        rw [Pi.smul_apply, hsupp j (by rw [Fin.lt_def, charIdx_val] at hij; omega), smul_zero]
      · exact Matrix.one_apply_ne (ne_of_lt hij)
    have hdet : δM.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular δM hlow, Finset.prod_eq_single (charIdx c h)]
      · rw [hδM, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero ha₀) hac
      · intro i _ hi
        rw [hδM, Matrix.updateRow_ne hi, Matrix.one_apply_eq]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    set δ : RationalGL K (r + 1) := Matrix.GeneralLinearGroup.mkOfDetNeZero δM hdet with hδ
    have hδblk : IsBlk (c + 1) δ.val := by
      intro i j hij
      change δM i j = _
      rw [hδM, Matrix.updateRow_apply]
      split_ifs with hi
      · subst hi
        rw [charIdx_val] at hij
        rcases hij with hij | hij
        · omega
        · rw [Pi.smul_apply, hsupp j hij, smul_zero, Matrix.one_apply_ne]
          intro e
          rw [← e, charIdx_val] at hij
          omega
      · rfl
    rw [fourierCoeff_col_transform h hFc hFi δ⁻¹ hδblk.inv g a]
    have hvec : Matrix.vecMul a (δ⁻¹).val = Pi.single (charIdx c h) a₀ := by
      have ha : a = Matrix.vecMul (Pi.single (charIdx c h) a₀) δ.val := by
        rw [Matrix.single_vecMul]
        funext j
        rw [Pi.smul_apply, Matrix.row_apply, smul_eq_mul]
        change a j = a₀ * δM (charIdx c h) j
        rw [hδM, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ ha₀, one_mul]
      rw [ha, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.vecMul_one]
    rw [hvec, inv_inv, ← colCoeff_eq L a₀ h]
    exact h0 _ (hsH δ hδblk g hg)
  -- The trivial character: block vanishing at level `c + 1`.
  have case0 : ∀ g ∈ H, fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) 0 = 0 := by
    intro g hg
    have hb := hFb (c + 1) (by omega) le_rfl g hg
    simp_rw [L.blkLift_eq_colLift (colIdx c h) hcol] at hb
    unfold fourierCoeff
    simp only [pairingCharacter_zero, map_one, mul_one]
    exact (torusIntegral_comp (f := fun y => F (L.colLift (colIdx c h) y * g))
      (isPeriodic_col h hFi g) (hfc g) (preservesRational_colProj (colIdx c h))
      (continuous_colProj (colIdx c h)) (surjective_colProj (colIdx c h))).symm.trans hb
  have hall : ∀ g ∈ H, ∀ a : Fin (r + 1) → K,
      fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a = 0 := by
    intro g hg a
    by_cases hbig : ∃ i : Fin (r + 1), c + 1 ≤ (i : ℕ) ∧ a i ≠ 0
    · obtain ⟨i, hi, hai⟩ := hbig
      obtain ⟨x0, hx0⟩ := exists_adelicCharacter_ne_one K
      set t : Fin (r + 1) → Adeles K := Pi.single i (algebraMap K (Adeles K) (a i)⁻¹ * x0)
        with ht
      have hft : ∀ y : Fin (r + 1) → Adeles K,
          F (L.colLift (colIdx c h) (y + t) * g) = F (L.colLift (colIdx c h) y * g) := by
        intro y
        rw [L.colLift_congr (colIdx c h) (v := y + t) (w := y) (fun j hj => ?_)]
        have hji : j ≠ i := fun e => by rw [e, hcol] at hj; omega
        rw [Pi.add_apply, ht, Pi.single_eq_of_ne hji, add_zero]
      have hpt : pairingCharacter a t = (adelicCharacter K x0 : ℂ) := by
        unfold pairingCharacter
        congr 2
        rw [Finset.sum_eq_single i]
        · rw [ht, Pi.single_eq_same, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hai, map_one,
            one_mul]
        · intro j _ hj
          rw [ht, Pi.single_eq_of_ne hj, mul_zero]
        · intro hh
          exact absurd (Finset.mem_univ i) hh
      have key := torusIntegral_add_right
        (f := fun y => F (L.colLift (colIdx c h) y * g) * conj (pairingCharacter a y))
        ((isPeriodic_col h hFi g).mul (isPeriodic_conj_pairingCharacter a)) t
      have hmul : fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a *
          conj (adelicCharacter K x0 : ℂ) =
            fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a := by
        unfold fourierCoeff
        rw [← torusIntegral_mul_const, ← key]
        refine torusIntegral_congr fun y => ?_
        rw [hft, pairingCharacter_add_right, hpt, map_mul, mul_assoc]
      have hne : conj (adelicCharacter K x0 : ℂ) - 1 ≠ 0 := by
        intro h1
        apply hx0
        have h2 : conj (adelicCharacter K x0 : ℂ) = 1 := sub_eq_zero.mp h1
        have h3 : (adelicCharacter K x0 : ℂ) = 1 := by
          rw [← Complex.conj_conj (adelicCharacter K x0 : ℂ), h2, map_one]
        exact Circle.coe_inj.mp (h3.trans Circle.coe_one.symm)
      have h4 : fourierCoeff (fun y => F (L.colLift (colIdx c h) y * g)) a *
          (conj (adelicCharacter K x0 : ℂ) - 1) = 0 := by
        rw [mul_sub, mul_one, hmul, sub_self]
      exact (mul_eq_zero.mp h4).resolve_right hne
    · push Not at hbig
      by_cases hac : a (charIdx c h) ≠ 0
      · exact caseB g hg a hbig hac
      · push Not at hac
        by_cases ha0 : a = 0
        · subst ha0
          exact case0 g hg
        · obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
            by_contra! hh
            exact ha0 (funext hh)
          have hkc : (k : ℕ) < c := by
            have h1 : (k : ℕ) < c + 1 := by
              by_contra hh
              exact hk (hbig k (by omega))
            have h2 : k ≠ charIdx c h := fun e => hk (e ▸ hac)
            have h3 : (k : ℕ) ≠ c := fun e => h2 (Fin.ext (by rw [e, charIdx_val]))
            omega
          have hkne : k ≠ charIdx c h := fun e => by rw [e, charIdx_val] at hkc; omega
          set τ : RationalGL K (r + 1) :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection k (charIdx c h) (1 : K))
              (by rw [Matrix.det_transvection_of_ne _ _ hkne]; exact one_ne_zero) with hτ
          have hτblk : IsBlk (c + 1) τ.val := by
            intro i j hij
            change Matrix.transvection k (charIdx c h) (1 : K) i j = _
            rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_right,
              add_zero]
            rintro ⟨rfl, rfl⟩
            rw [charIdx_val] at hij
            omega
          rw [fourierCoeff_col_transform h hFc hFi τ hτblk g a]
          refine caseB _ (hsH _ hτblk.inv g hg) _ (fun i hi => ?_) ?_
          · change Matrix.vecMul a (Matrix.transvection k (charIdx c h) (1 : K)) i = 0
            rw [vecMul_transvection_apply, hbig i hi,
              ite_eq_right (fun e => by rw [e, charIdx_val] at hi; omega), add_zero]
          · change Matrix.vecMul a (Matrix.transvection k (charIdx c h) (1 : K)) (charIdx c h) ≠ 0
            rw [vecMul_transvection_apply, hac, ite_eq_left rfl, zero_add]
            exact hk
  have h1 := eq_zero_of_fourierCoeff_eq_zero (isPeriodic_col h hFi g) (hfc g) (hall g hg) 0
  simpa only [colLift_zero, one_mul] using h1

end CompatibleBorelLift

end Coefficients

end Langlands.Covering.GenuineAutomorphic
