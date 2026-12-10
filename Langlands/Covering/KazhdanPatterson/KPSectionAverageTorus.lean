import Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics

/-!
# The section average on the torus preimage of the Kazhdan–Patterson cover

This module supplies the facts about the preimage of the diagonal torus that the section average
`kpSectionAverage` needs:

* `continuous_borelHalfModulus_of_le_borelTorusPreimage`: `δ_B^{1/2}` is continuous on every
  subgroup of the preimage of the diagonal torus when the projection is continuous;
* `borelHalfModulus_eq_one_of_map_eq_rational`: `δ_B^{1/2}` is trivial at the elements over
  rational diagonal matrices (product formula);
* `UnipotentLiftFamily.mul_lift_mul_inv`: an element over a diagonal matrix conjugates the lift of
  a block unipotent radical into itself;
* `exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup`: every element of `H*_k H̃_{n,𝔸} Z̃_𝔸` is a
  product `σ(t) m` with `t` rational diagonal and `m ∈ H̃_{n,𝔸} Z̃_𝔸`;
* `kpEisensteinSections_mul_of_mem_star` and `kpEisensteinSections_mul_of_mem_rational`: the
  transformation laws of `f ∈ 𝓕₀(ω)` under `H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸` by `ω_* δ_B^{1/2}` and
  under `H*_k H̃_{n,𝔸} Z̃_𝔸` by `ω₀ δ_B^{1/2}`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open Langlands.Global.PrimitiveAdelicHeight Langlands.GeneralLinear
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v w

section Torus

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r}

/-- The value of `δ_B^{1/2}` at an element of the preimage of the Borel subgroup lying over a
rational diagonal matrix is `1`, by the product formula. -/
theorem borelHalfModulus_eq_one_of_map_eq_rational {e : E} (he : e ∈ borelPreimage p)
    (t : Fin r → Kˣ)
    (hpe : p e = AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K t)) :
    borelHalfModulus p ⟨e, he⟩ = 1 := by
  rw [adelicGL_rational_diagonalMatrixUnits] at hpe
  apply Units.ext
  rw [borelHalfModulus_of_map_eq_diagonal he hpe]
  have h1 : ∀ i, IdeleAbsoluteValue.full K
      (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom (t i)) = 1 :=
    fun i => IdeleAbsoluteValue.full_diagonalUnits K (t i)
  simp only [h1, Units.val_one, NNReal.coe_one, Real.one_rpow, Finset.prod_const_one,
    Complex.ofReal_one]

/-- The diagonal entries, as ideles, of the image of an element of the preimage of the diagonal
torus. -/
def borelTorusEntries {H : Subgroup E} (hH : H ≤ borelTorusPreimage p) (h : H) : Fin r → Ideles K :=
  Classical.choose (mem_borelTorusPreimage_iff.mp (hH h.2))

theorem map_eq_diagonal_borelTorusEntries {H : Subgroup E} (hH : H ≤ borelTorusPreimage p)
    (h : H) :
    p h = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
      (borelTorusEntries hH h) :=
  Classical.choose_spec (mem_borelTorusPreimage_iff.mp (hH h.2))

theorem continuous_borelTorusEntries [TopologicalSpace E] (hp : Continuous p) {H : Subgroup E}
    (hH : H ≤ borelTorusPreimage p) (i : Fin r) :
    Continuous fun h : H => borelTorusEntries hH h i := by
  have hval : ∀ h : H, ((borelTorusEntries hH h i : Ideles K) :
      Adeles K) = ((p h : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K)) i i := by
    intro h
    rw [map_eq_diagonal_borelTorusEntries hH h,
      GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
  have hinv : ∀ h : H, (((borelTorusEntries hH h i)⁻¹ :
      Ideles K) : Adeles K) =
      (((p h)⁻¹ : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K)) i i := by
    intro h
    rw [map_eq_diagonal_borelTorusEntries hH h, ← map_inv,
      GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq, Pi.inv_apply]
  have hpH : Continuous fun h : H => p h := hp.comp continuous_subtype_val
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have : (Units.val ∘ fun h : H => borelTorusEntries hH h i) =
        fun h : H => ((p h : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K)) i i :=
      funext hval
    rw [this]
    exact (Units.continuous_val.comp hpH).matrix_elem i i
  · have : (fun h : H => (((borelTorusEntries hH h i)⁻¹ :
        Ideles K) : Adeles K)) =
        fun h : H => (((p h)⁻¹ : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K)) i i :=
      funext hinv
    rw [this]
    exact (Units.continuous_coe_inv.comp hpH).matrix_elem i i

/-- `δ_B^{1/2}` is continuous on every subgroup of the preimage of the diagonal torus when the
projection is continuous: it is `∏_i |t_i|^{ρ_i}` in the idele entries `t_i`, which depend
continuously on the element. -/
theorem continuous_borelHalfModulus_of_le_borelTorusPreimage [TopologicalSpace E]
    (hp : Continuous p) {H : Subgroup E} (hH : H ≤ borelTorusPreimage p)
    (hB : H ≤ borelPreimage p) :
    Continuous fun h : H => (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ) := by
  have heq : (fun h : H => (borelHalfModulus p ⟨h, hB h.2⟩ : ℂ)) = fun h : H =>
      ((∏ i, ((IdeleAbsoluteValue.full K
        (borelTorusEntries hH h i) : ℝ≥0) : ℝ) ^ borelRho r i :
          ℝ) : ℂ) := by
    funext h
    exact borelHalfModulus_of_map_eq_diagonal (hB h.2) (map_eq_diagonal_borelTorusEntries hH h)
  rw [heq]
  refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => ?_)
  refine Continuous.rpow_const ?_ fun h => Or.inl (IdeleAbsoluteValue.full_pos K _).ne'
  exact NNReal.continuous_coe.comp (Units.continuous_val.comp
    ((IdeleAbsoluteValue.full K).continuous.comp (continuous_borelTorusEntries hp hH i)))

end Torus

section Unipotent

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- Conjugation `X ↦ D X D⁻¹` of the block unipotent radical of shape `(a, b)` by the diagonal
matrix `D = diag(t)`: the entry `(i, j)` is multiplied by `t_i t_j⁻¹`, the indices read in the
consecutive numbering of `Fin r`. -/
def blockDiagonalConj {a b : ℕ} (hab : a + b = r) (t : Fin r → Ideles K) :
    AdelicBlockUnipotent K a b →* AdelicBlockUnipotent K a b :=
  AddMonoidHom.toMultiplicative
    { toFun := fun X => Matrix.of fun i j =>
        (t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inl i)) : Adeles K) * X i j *
          (((t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inr j)))⁻¹ : Ideles K) : Adeles K)
      map_zero' := by
        ext i j
        simp
      map_add' := by
        intro X Y
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply]
        ring }

theorem diagonal_inv_mul_blockUnipotent_mul {a b : ℕ} (hab : a + b = r) (t : Fin r → Ideles K)
    (X : Matrix (Fin a) (Fin b) (Adeles K)) :
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)⁻¹ *
        blockUnipotent hab (Multiplicative.toAdd (blockDiagonalConj hab t
          (Multiplicative.ofAdd X))) *
        GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t =
      blockUnipotent hab X := by
  apply Units.ext
  apply Matrix.ext
  intro k l
  rw [diagonalMatrixUnits_inv_conj_apply]
  obtain ⟨k', rfl⟩ := (finSumFinEquiv.trans (finCongr hab)).surjective k
  obtain ⟨l', rfl⟩ := (finSumFinEquiv.trans (finCongr hab)).surjective l
  simp only [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases k' with i | i <;> rcases l' with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      simp
    · simp
  · simp only [Matrix.fromBlocks_apply₁₂]
    change _ * ((t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inl i)) : Adeles K) * X i j *
      (((t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inr j)))⁻¹ : Ideles K) : Adeles K)) *
        _ = _
    generalize t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inl i)) = u
    generalize t ((finSumFinEquiv.trans (finCongr hab)) (Sum.inr j)) = v
    calc ((u⁻¹ : Ideles K) : Adeles K) * ((u : Adeles K) * X i j * ((v⁻¹ : Ideles K) : Adeles K)) *
          (v : Adeles K) =
        (((u⁻¹ : Ideles K) : Adeles K) * (u : Adeles K)) * X i j *
          (((v⁻¹ : Ideles K) : Adeles K) * (v : Adeles K)) := by ring
      _ = X i j := by simp
  · simp
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      simp
    · simp

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E}

/-- An element `m` of the cover over a diagonal matrix `diag(t)` conjugates the lift of the block
unipotent radical of shape `(a, b)` into itself: `m U(X) m⁻¹ = U(D X D⁻¹)`, when the kernel of the
projection is central and killed by a positive integer. Both `X ↦ m⁻¹ U(D X D⁻¹) m` and `U` lift
the radical, and such lifts are unique (`IsUnipotentLift.unique`). -/
theorem UnipotentLiftFamily.mul_lift_mul_inv (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) {a b : ℕ} (hab : a + b = r) {m : E}
    {t : Fin r → Ideles K}
    (hm : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (X : AdelicBlockUnipotent K a b) :
    m * U.lift hab X * m⁻¹ = U.lift hab (blockDiagonalConj hab t X) := by
  let L : AdelicBlockUnipotent K a b →* E :=
    (MulAut.conj m⁻¹).toMonoidHom.comp ((U.lift hab).comp (blockDiagonalConj hab t))
  have hL : IsUnipotentLift p hab L := by
    intro Y
    change p (m⁻¹ * U.lift hab (blockDiagonalConj hab t (Multiplicative.ofAdd Y)) * m⁻¹⁻¹) = _
    have hY := (U.isUnipotentLift hab)
      (Multiplicative.toAdd (blockDiagonalConj hab t (Multiplicative.ofAdd Y)))
    rw [ofAdd_toAdd] at hY
    rw [inv_inv, map_mul, map_mul, map_inv, hm, hY]
    exact diagonal_inv_mul_blockUnipotent_mul hab t Y
  have hLU := hL.unique hcent hn hker (U.isUnipotentLift hab)
  have h := DFunLike.congr_fun hLU X
  change m⁻¹ * U.lift hab (blockDiagonalConj hab t X) * m⁻¹⁻¹ = U.lift hab X at h
  rw [inv_inv] at h
  rw [← h]
  group

end Unipotent

section KP

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- Conjugation by an element of the preimage `H̃_𝔸` of the diagonal torus preserves
`H̃_{n,𝔸} Z̃_𝔸`, which is the preimage of a group of diagonal matrices. -/
theorem conj_mem_kpPowerCenterPreimage {y m : D.cocycle.Extension}
    (hy : y ∈ kpAdelicTorusPreimage D) (hm : m ∈ kpPowerCenterPreimage D c) :
    y * m * y⁻¹ ∈ kpPowerCenterPreimage D c := by
  obtain ⟨t, ht⟩ := hy
  have hm' := hm
  obtain ⟨t', -, ht'⟩ := hm'
  have hp : kpNumberFieldAdelicProjection D (y * m * y⁻¹) = kpNumberFieldAdelicProjection D m := by
    rw [map_mul, map_mul, map_inv, ← ht, ← ht', ← map_inv, ← map_mul, ← map_mul,
      mul_inv_cancel_comm]
  change kpNumberFieldAdelicProjection D (y * m * y⁻¹) ∈ kpPowerCenterImage K r n c
  rw [hp]
  exact hm

variable (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

include hσ in
theorem rational_mem_kpAdelicTorusPreimage (t : Fin r → Kˣ) :
    σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ kpAdelicTorusPreimage D :=
  ⟨_, ((hσ _).trans (adelicGL_rational_diagonalMatrixUnits K r t)).symm⟩

include hσ in
/-- Every element of `H*_k H̃_{n,𝔸} Z̃_𝔸` is a product `σ(t) m` of the image of a rational diagonal
matrix and an element of `H̃_{n,𝔸} Z̃_𝔸`: such products form a subgroup, since conjugation by
`σ(t)` preserves `H̃_{n,𝔸} Z̃_𝔸`. -/
theorem exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup {x : D.cocycle.Extension}
    (hx : x ∈ kpRationalPowerCenterSubgroup D c σ) :
    ∃ t : Fin r → Kˣ, ∃ m ∈ kpPowerCenterPreimage D c,
      x = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m := by
  let M : Subgroup D.cocycle.Extension :=
    { carrier := {x | ∃ t : Fin r → Kˣ, ∃ m ∈ kpPowerCenterPreimage D c,
        x = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m}
      one_mem' := ⟨1, 1, (kpPowerCenterPreimage D c).one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t₁, m₁, hm₁, rfl⟩ ⟨t₂, m₂, hm₂, rfl⟩
        have hy : (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t₂))⁻¹ ∈
            kpAdelicTorusPreimage D :=
          (kpAdelicTorusPreimage D).inv_mem (rational_mem_kpAdelicTorusPreimage D σ hσ t₂)
        refine ⟨t₁ * t₂, (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t₂))⁻¹ * m₁ *
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t₂))⁻¹⁻¹ * m₂,
          (kpPowerCenterPreimage D c).mul_mem (conj_mem_kpPowerCenterPreimage D c hy hm₁) hm₂, ?_⟩
        rw [map_mul, map_mul, inv_inv]
        group
      inv_mem' := by
        rintro _ ⟨t, m, hm, rfl⟩
        have hy := rational_mem_kpAdelicTorusPreimage D σ hσ t
        refine ⟨t⁻¹, σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m⁻¹ *
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t))⁻¹,
          conj_mem_kpPowerCenterPreimage D c hy ((kpPowerCenterPreimage D c).inv_mem hm), ?_⟩
        rw [map_inv, map_inv]
        group }
  have hle : kpRationalPowerCenterSubgroup D c σ ≤ M := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, 1, (kpPowerCenterPreimage D c).one_mem, (mul_one _).symm⟩
    · intro m hm
      exact ⟨1, m, hm, by simp⟩
  exact hle hx

include hσ in
/-- The transformation law on the rational power-center subgroup follows from
rational torus invariance and the inducing law on the power center. -/
theorem kp_mul_of_mem_rationalPowerCenterSubgroup (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (Hs : Subgroup D.cocycle.Extension) (hc : kpPowerCenterPreimage D c ≤ Hs)
    (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D)) (χ : Hs →* ℂˣ)
    (hχ : ∀ m : kpPowerCenterPreimage D c, χ ⟨m, hc m.2⟩ = ω m)
    (hχσ : ∀ (t : Fin r → Kˣ) (h : Hs),
      (h : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) →
        χ h = 1)
    {f : D.cocycle.Extension → ℂ} (hfRat : f ∈ rationalTorusInvariantFunctions σ)
    (hf : ∀ (m : kpPowerCenterPreimage D c) e, f (m * e) =
      (ω m : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D)
        ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩ : ℂ) * f e) (s : Hs)
    (hs : (s : D.cocycle.Extension) ∈ kpRationalPowerCenterSubgroup D c σ)
    (e : D.cocycle.Extension) :
    f (s * e) = kpSectionFactor (kpNumberFieldAdelicProjection D) Hs hB χ s * f e := by
  obtain ⟨t, m, hm, hsm⟩ := exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup D c σ hσ hs
  set y := σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t)
  have hmH : m ∈ Hs := hc hm
  have hyH : y ∈ Hs := by
    have : y = s * m⁻¹ := by rw [hsm, mul_inv_cancel_right]
    rw [this]
    exact Hs.mul_mem s.2 (Hs.inv_mem hmH)
  have hs' : s = ⟨y, hyH⟩ * ⟨m, hmH⟩ := Subtype.ext hsm
  rw [hs', kpSectionFactor_mul, Subgroup.coe_mul, mul_assoc]
  rw [hfRat t (m * e), hf ⟨m, hm⟩ e]
  have hy1 : kpSectionFactor (kpNumberFieldAdelicProjection D) Hs hB χ ⟨y, hyH⟩ = 1 := by
    rw [kpSectionFactor_apply, hχσ t ⟨y, hyH⟩ rfl,
      borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)]
    simp
  rw [hy1, one_mul, kpSectionFactor_apply, ← hχ ⟨m, hm⟩]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)

include hσ in
/-- The transformation law of `f ∈ 𝓕₀(ω)` under the intersection of a subgroup `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸`
with `H*_k H̃_{n,𝔸} Z̃_𝔸`, for a character `χ` of `Hs` equal to `ω` on `H̃_{n,𝔸} Z̃_𝔸` and trivial
at the images of rational diagonal matrices: `f(s e) = χ(s) δ_B^{1/2}(s) f(e)`. -/
theorem kpEisensteinSections_mul_of_mem (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (Hs : Subgroup D.cocycle.Extension) (hc : kpPowerCenterPreimage D c ≤ Hs)
    (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D)) (χ : Hs →* ℂˣ)
    (hχ : ∀ m : kpPowerCenterPreimage D c, χ ⟨m, hc m.2⟩ = ω m)
    (hχσ : ∀ (t : Fin r → Kˣ) (h : Hs),
      (h : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) →
        χ h = 1)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) (s : Hs)
    (hs : (s : D.cocycle.Extension) ∈ kpRationalPowerCenterSubgroup D c σ)
    (e : D.cocycle.Extension) :
    f (s * e) = kpSectionFactor (kpNumberFieldAdelicProjection D) Hs hB χ s * f e :=
  kp_mul_of_mem_rationalPowerCenterSubgroup D c σ hσ ω Hs hc hB χ hχ hχσ hf.2
    hf.1.2.2.2.1 s hs e

include hσ in
/-- The transformation law of `f ∈ 𝓕₀(ω)` under `H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸`: for `ω_*` as in
`IsKPStarCharacter`, `f(s e) = ω_*(s) δ_B^{1/2}(s) f(e)`. -/
theorem kpEisensteinSections_mul_of_mem_star (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (Hs : Subgroup D.cocycle.Extension) (hc : kpPowerCenterPreimage D c ≤ Hs)
    (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D)) (ω' : Hs →* ℂˣ)
    (hω' : IsKPStarCharacter D c σ Hs hc ω ω') {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) (s : Hs)
    (hs : (s : D.cocycle.Extension) ∈ kpRationalPowerCenterSubgroup D c σ)
    (e : D.cocycle.Extension) :
    f (s * e) = kpSectionFactor (kpNumberFieldAdelicProjection D) Hs hB ω' s * f e :=
  kpEisensteinSections_mul_of_mem D c σ hσ hOpen hπ hA ω Hs hc hB ω' hω'.2.1 hω'.2.2 hf s hs e

include hσ in
/-- The transformation law of `f ∈ 𝓕₀(ω)` under `H*_k H̃_{n,𝔸} Z̃_𝔸`: for the extension `ω₀` of
`ω` trivial on `H*_k` (`IsKPRationalExtension`), `f(s e) = ω₀(s) δ_B^{1/2}(s) f(e)`. -/
theorem kpEisensteinSections_mul_of_mem_rational (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (ω₀ : kpRationalPowerCenterSubgroup D c σ →* ℂˣ) (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (s : kpRationalPowerCenterSubgroup D c σ) (e : D.cocycle.Extension) :
    f (s * e) = kpSectionFactor (kpNumberFieldAdelicProjection D)
      (kpRationalPowerCenterSubgroup D c σ)
      ((kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ).trans
        (kpAdelicTorusPreimage_le_borelPreimage D)) ω₀ s * f e :=
  kpEisensteinSections_mul_of_mem D c σ hσ hOpen hπ hA ω _ (fun _ hm => Subgroup.mem_sup_right hm)
    _ ω₀ hω₀.1 hω₀.2 hf s s.2 e

end KP

end Langlands.KazhdanPatterson
