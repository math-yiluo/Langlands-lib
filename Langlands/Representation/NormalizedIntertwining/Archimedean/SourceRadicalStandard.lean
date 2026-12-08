import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalMeasures
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry

/-! # The source radical measure in standard block coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open scoped ENNReal

variable {n : ℕ} {F : Type} [RCLike F]

private theorem index_ne_of_ne (A : BlockShape n) {i j : Fin A.length} (hij : i ≠ j)
    (a : Fin (A.size i)) (b : Fin (A.size j)) : A.index i a ≠ A.index j b := fun h =>
  hij (Sigma.mk.inj_iff.mp (A.indexEquiv.injective h)).1

theorem scalarRadicalPattern_apply_upper (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (x : A.RadicalPatternEntries P → F) {i j : Fin A.length} (hij : i < j)
    (a : Fin (A.size i)) (b : Fin (A.size j)) :
    (scalarRadicalPattern A P x : Matrix (Fin n) (Fin n) F) (A.index i a) (A.index j b) =
      if hP : P ⟨(i, j), hij⟩ then x ⟨⟨⟨(i, j), hij⟩, hP⟩, (a, b)⟩ else 0 :=
  A.radicalMatrix_apply_upper F (fun ij a b => if h : P ij then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) hij a b

theorem scalarRadicalPattern_apply_same (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (x : A.RadicalPatternEntries P → F) (i : Fin A.length)
    (a b : Fin (A.size i)) :
    (scalarRadicalPattern A P x : Matrix (Fin n) (Fin n) F) (A.index i a) (A.index i b) =
      if a = b then 1 else 0 :=
  A.radicalMatrix_apply_same F (fun ij a b => if h : P ij then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) i a b

theorem scalarRadicalPattern_apply_lower (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (x : A.RadicalPatternEntries P → F) {i j : Fin A.length} (hji : j < i)
    (a : Fin (A.size i)) (b : Fin (A.size j)) :
    (scalarRadicalPattern A P x : Matrix (Fin n) (Fin n) F) (A.index i a) (A.index j b) = 0 :=
  A.radicalMatrix_apply_lower F (fun ij a b => if h : P ij then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) hji a b

/-- A pattern filling no block gives the identity. -/
theorem scalarRadicalPattern_of_forall_not (A : BlockShape n) (P : A.UpperPair → Prop)
    [DecidablePred P] (hP : ∀ ij, ¬P ij) (x : A.RadicalPatternEntries P → F) :
    scalarRadicalPattern A P x = 1 := by
  apply Units.ext
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
  change (scalarRadicalPattern A P x : Matrix (Fin n) (Fin n) F) (A.index i a) (A.index j b) =
    (1 : Matrix (Fin n) (Fin n) F) (A.index i a) (A.index j b)
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [scalarRadicalPattern_apply_upper _ _ _ hij, dite_eq_right (fun h => absurd h (hP _)),
      Matrix.one_apply_ne (index_ne_of_ne A hij.ne a b)]
  · rw [scalarRadicalPattern_apply_same, Matrix.one_apply]
    simp only [(A.index i).injective.eq_iff]
  · rw [scalarRadicalPattern_apply_lower _ _ _ hji,
      Matrix.one_apply_ne (index_ne_of_ne A hji.ne' a b)]

/-- Conjugating a radical point by a diagonal matrix of signs multiplies each entry by the two
signs of its row and column. -/
theorem diagonalConj_scalarRadicalPattern (A : BlockShape n) (s : Fin n → F)
    (hs : ∀ i, s i * s i = 1) (D : Langlands.GeneralLinear n F) (hD : D.val = Matrix.diagonal s)
    (y : A.RadicalPatternEntries (fun _ => True) → F) :
    D⁻¹ * scalarRadicalPattern A (fun _ => True) y * D =
      scalarRadicalPattern A (fun _ => True) (fun e =>
        (s (A.index e.1.val.val.1 e.2.1) * s (A.index e.1.val.val.2 e.2.2)) * y e) := by
  have hDD : D * D = 1 := by
    apply Units.ext
    rw [Units.val_mul, hD, Matrix.diagonal_mul_diagonal, Units.val_one, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hs)
  have hDinv : (D⁻¹).val = Matrix.diagonal s := by
    rw [show D⁻¹ = D from inv_eq_of_mul_eq_one_right hDD, hD]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hDinv, hD]
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  obtain ⟨⟨i, a⟩, rfl⟩ := A.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := A.indexEquiv.surjective q
  change s (A.index i a) * (scalarRadicalPattern A (fun _ => True) y : Matrix (Fin n) (Fin n) F)
      (A.index i a) (A.index j b) * s (A.index j b) =
    (scalarRadicalPattern (F := F) A (fun _ => True) _ : Matrix (Fin n) (Fin n) F)
      (A.index i a) (A.index j b)
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [scalarRadicalPattern_apply_upper _ _ _ hij, scalarRadicalPattern_apply_upper _ _ _ hij,
      dite_eq_left trivial, dite_eq_left trivial]
    ring
  · rw [scalarRadicalPattern_apply_same, scalarRadicalPattern_apply_same]
    split_ifs with hab
    · subst hab
      rw [mul_one, hs]
    · rw [mul_zero, zero_mul]
  · rw [scalarRadicalPattern_apply_lower _ _ _ hji, scalarRadicalPattern_apply_lower _ _ _ hji,
      mul_zero, zero_mul]

variable [MeasurableSpace F] [BorelSpace F]

/-- Conjugation by a diagonal matrix of signs preserves the radical coordinate measure. -/
theorem map_diagonalConj_scalarRadicalPattern (A : BlockShape n) (s : Fin n → F)
    (hs : ∀ i, s i * s i = 1) (D : Langlands.GeneralLinear n F) (hD : D.val = Matrix.diagonal s)
    (μ : Measure F) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] :
    letI : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
    (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ).map
        (fun y => D⁻¹ * scalarRadicalPattern A (fun _ => True) y * D) =
      (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ).map
        (scalarRadicalPattern A (fun _ => True)) := by
  let : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
  have : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
  let ε : A.RadicalPatternEntries (fun _ => True) → F := fun e =>
    s (A.index e.1.val.val.1 e.2.1) * s (A.index e.1.val.val.2 e.2.2)
  have hε : ∀ e, ε e * ε e = 1 := fun e => by
    simp only [ε]
    rw [mul_mul_mul_comm, hs, hs, one_mul]
  have hmp1 : ∀ e, MeasurePreserving (fun x : F => ε e * x) μ μ := by
    intro e
    rcases mul_self_eq_one_iff.mp (hε e) with h | h
    · simp only [h, one_mul]
      exact MeasurePreserving.id μ
    · simp only [h, neg_one_mul]
      exact Measure.measurePreserving_neg μ
  have hmp := measurePreserving_pi (fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
    (fun _ => μ) hmp1
  have hfun : (fun y => D⁻¹ * scalarRadicalPattern A (fun _ => True) y * D) =
      scalarRadicalPattern A (fun _ => True) ∘ (fun y e => ε e * y e) := by
    funext y
    exact diagonalConj_scalarRadicalPattern A s hs D hD y
  rw [hfun, ← Measure.map_map (continuous_scalarRadicalPattern A (fun _ => True)).measurable
    hmp.measurable, hmp.map_eq]

/-- Conjugation by a diagonal matrix of signs, for a shape equal to `B`. -/
theorem map_diagonalConj_scalarRadicalPattern_of_eq (A B : BlockShape n) (hA : A = B)
    (s : Fin n → F) (hs : ∀ i, s i * s i = 1) (D : Langlands.GeneralLinear n F)
    (hD : D.val = Matrix.diagonal s) (μ : Measure F) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] :
    letI : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
    (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ).map
        (fun y => D⁻¹ * scalarRadicalPattern A (fun _ => True) y * D) =
      (Measure.pi fun _ : B.RadicalPatternEntries (fun _ => True) => μ).map
        (scalarRadicalPattern B (fun _ => True)) := by
  subst hA
  exact map_diagonalConj_scalarRadicalPattern A s hs D hD μ

section Source

local instance glBorelSource : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceSource : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance radicalBorelSource (A : BlockShape n) : MeasurableSpace (A.unipotentRadical F) :=
  borel _
local instance radicalBorelSpaceSource (A : BlockShape n) : BorelSpace (A.unipotentRadical F) :=
  ⟨rfl⟩
local instance subgroupBorelSource (U : Subgroup (Langlands.GeneralLinear n F)) :
    MeasurableSpace U := borel _
local instance subgroupBorelSpaceSource (U : Subgroup (Langlands.GeneralLinear n F)) :
    BorelSpace U := ⟨rfl⟩

/-- **A conjugated radical measure in standard coordinates.** The product measure on the
entries of the radical of `P_A`, carried by `x ↦ g u_A(x) g⁻¹`, is the conjugated radical measure
with scale one. -/
theorem map_scalarRadicalPattern_eq_conjugated (A : BlockShape n) (g : Langlands.GeneralLinear n F)
    (U : Subgroup (Langlands.GeneralLinear n F))
    (hU : (A.unipotentSubgroup F).map (MulAut.conj g).toMonoidHom = U)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ).map
        (fun y => g * scalarRadicalPattern A (fun _ => True) y * g⁻¹) =
      (A.conjugatedRadicalMeasure F g U hU μ 1).map Subtype.val := by
  have h1 := map_complementaryScalarPatterns A g U hU (fun _ => True) true μ 1
  rw [← h1]
  have : IsEmpty (A.RadicalPatternEntries (fun ij => ¬True)) := ⟨fun e => e.1.2 trivial⟩
  have hfun : (fun z : (A.RadicalPatternEntries (fun ij => ¬True) → F) ×
      (A.RadicalPatternEntries (fun _ => True) → F) =>
        let a := MulAut.conj g (scalarRadicalPattern A (fun ij => ¬True) z.1)
        let b := MulAut.conj g (scalarRadicalPattern A (fun _ => True) z.2)
        bif true then a * b else b * a) =
      (fun y => g * scalarRadicalPattern A (fun _ => True) y * g⁻¹) ∘ Prod.snd := by
    funext z
    simp only [Bool.cond_true, MulAut.conj_apply, Function.comp_apply,
      scalarRadicalPattern_of_forall_not A (fun ij => ¬True) (fun _ h => h trivial), mul_one,
      mul_inv_cancel, one_mul]
  have hmeas : Measurable fun y : A.RadicalPatternEntries (fun _ => True) → F =>
      g * scalarRadicalPattern A (fun _ => True) y * g⁻¹ :=
    ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
  rw [hfun, ← Measure.map_map hmeas measurable_snd, one_smul,
    Measure.pi_of_empty (fun _ : A.RadicalPatternEntries (fun ij => ¬True) => μ),
    (measurePreserving_snd (μ := Measure.dirac _)
      (ν := Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)).map_eq]

/-- The radical entry measure in standard coordinates. -/
theorem map_radicalEntryMeasure_val (A : BlockShape n) (μ : Measure F) [μ.IsAddHaarMeasure] :
    (A.radicalEntryMeasure F μ).map (fun u => u.val.val) =
      (Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ).map
        (scalarRadicalPattern A (fun _ => True)) := by
  have hU : (A.unipotentSubgroup F).map (MulAut.conj (1 : Langlands.GeneralLinear n F)).toMonoidHom =
      A.unipotentSubgroup F := by
    ext x
    simp only [map_one, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have h := map_scalarRadicalPattern_eq_conjugated A 1 (A.unipotentSubgroup F) hU μ
  rw [A.map_conjugatedRadicalMeasure_val F 1 _ hU μ 1, one_smul] at h
  simp only [one_mul, inv_one, mul_one] at h
  exact h.symm

/-- The target radical measure in standard coordinates of the permuted shape. -/
theorem map_scalarRadicalPattern_eq_target (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    (Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ).map
        (fun y => (weylRepresentative F B σ)⁻¹ *
          scalarRadicalPattern (permutedShape B σ) (fun _ => True) y * weylRepresentative F B σ) =
      (targetRadicalMeasure B σ μ 1).map Subtype.val := by
  have h := map_scalarRadicalPattern_eq_conjugated (permutedShape B σ)
    (weylRepresentative F B σ)⁻¹ (targetRadical F B σ) rfl μ
  simp only [inv_inv] at h
  exact h

omit [MeasurableSpace F] [BorelSpace F] in
/-- The product `t = w_{σ⁻¹} w_σ` is a diagonal matrix of signs. -/
theorem reverseWeylProduct_val (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    (reverseWeylProduct (F := F) B σ).val = Matrix.diagonal (fun i =>
      titsDiagonalEntry F (B.blockPermutation σ⁻¹).symm (B.blockPermutation σ⁻¹ i) *
        titsDiagonalEntry F (B.blockPermutation σ⁻¹) i) := by
  rw [reverseWeylProduct, weylRepresentative_reverse]
  exact titsLift_symm_mul_val _

/-- **The source radical measure in standard coordinates.** The product measure on the entries
of the radical of `P_B`, carried by the standard block coordinates, is the source radical measure
with scale one. -/
theorem map_scalarRadicalPattern_eq_source (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    (μ : Measure F) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] :
    (Measure.pi fun _ : B.RadicalPatternEntries (fun _ => True) => μ).map
        (scalarRadicalPattern B (fun _ => True)) =
      (sourceRadicalMeasure B σ μ 1).map Subtype.val := by
  let B' := permutedShape (permutedShape B σ) σ⁻¹
  let t := reverseWeylProduct (F := F) B σ
  have h1 := map_complementaryScalarPatterns B' t⁻¹ (B.unipotentSubgroup F)
    (reverseRadical_map B σ) (fun _ => True) true μ 1
  unfold sourceRadicalMeasure
  rw [← h1]
  have : IsEmpty (B'.RadicalPatternEntries (fun ij => ¬True)) := ⟨fun e => e.1.2 trivial⟩
  have hfun : (fun z : (B'.RadicalPatternEntries (fun ij => ¬True) → F) ×
      (B'.RadicalPatternEntries (fun _ => True) → F) =>
        let a := MulAut.conj t⁻¹ (scalarRadicalPattern B' (fun ij => ¬True) z.1)
        let b := MulAut.conj t⁻¹ (scalarRadicalPattern B' (fun _ => True) z.2)
        bif true then a * b else b * a) =
      (fun y => t⁻¹ * scalarRadicalPattern B' (fun _ => True) y * t) ∘ Prod.snd := by
    funext z
    simp only [Bool.cond_true, MulAut.conj_apply, inv_inv, Function.comp_apply,
      scalarRadicalPattern_of_forall_not B' (fun ij => ¬True) (fun _ h => h trivial), mul_one,
      inv_mul_cancel, one_mul]
  have hmeas : Measurable fun y : B'.RadicalPatternEntries (fun _ => True) → F =>
      t⁻¹ * scalarRadicalPattern B' (fun _ => True) y * t :=
    ((continuous_const.mul (continuous_scalarRadicalPattern _ _)).mul continuous_const).measurable
  rw [hfun, ← Measure.map_map hmeas measurable_snd, one_smul,
    Measure.pi_of_empty (fun _ : B'.RadicalPatternEntries (fun ij => ¬True) => μ),
    (measurePreserving_snd (μ := Measure.dirac _)
      (ν := Measure.pi fun _ : B'.RadicalPatternEntries (fun _ => True) => μ)).map_eq]
  have hs : ∀ i, (titsDiagonalEntry F (B.blockPermutation σ⁻¹).symm (B.blockPermutation σ⁻¹ i) *
      titsDiagonalEntry F (B.blockPermutation σ⁻¹) i) *
      (titsDiagonalEntry F (B.blockPermutation σ⁻¹).symm (B.blockPermutation σ⁻¹ i) *
        titsDiagonalEntry F (B.blockPermutation σ⁻¹) i) = 1 := fun i => by
    rw [mul_mul_mul_comm, titsDiagonalEntry_mul_self, titsDiagonalEntry_mul_self, mul_one]
  exact (map_diagonalConj_scalarRadicalPattern_of_eq B' B (permutedShape_reverse B σ) _ hs t
    (reverseWeylProduct_val B σ) μ).symm

end Source

end Langlands.NormalizedIntertwining.Archimedean
