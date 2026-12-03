import Langlands.Shimura.Unitary.KottwitzMinusculeFibres
import Mathlib.Algebra.Module.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite

/-! # The size of an Iwasawa fibre of the minuscule test function -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField Module Filter
open scoped Classical TensorProduct Matrix Topology

universe u v w uU uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual
open Langlands.Unramified.MinusculeCosets (IsRadicalPair)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

private abbrev MatrixIndex (K : Type v) [Field K] (n : ℕ) := (K →+* ℂ) × (Fin n × Fin n)

private def matrixEntriesEquiv {F : Type*} [Field F] :
    ((K →+* ℂ) → Matrix (Fin n) (Fin n) F) ≃ₗ[F] (MatrixIndex K n → F) where
  toFun x i := x i.1 i.2.1 i.2.2
  invFun x i k l := x (i, k, l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem trace_coordinate_transport {S : Type uS} [Field S] [Algebra ℚ S]
    (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
    (f : Module.End S (S ⊗[ℚ] A)) (g : Module.End (PadicAlgCl p) (MatrixIndex K n → PadicAlgCl p))
    (h : ∀ x, g (matrixEntriesEquiv (C.coordinatesOver e x)) =
      matrixEntriesEquiv (C.coordinatesOver e (f x))) :
    e (LinearMap.trace S (S ⊗[ℚ] A) f) = LinearMap.trace (PadicAlgCl p) _ g := by
  let b := Module.Free.chooseBasis ℚ A
  let C' := C.coordinates.toLinearEquiv.trans matrixEntriesEquiv
  let bS := b.baseChange S
  let bF := (b.baseChange (PadicAlgCl p)).map C'
  let : Fintype (Module.Free.ChooseBasisIndex ℚ A) := Fintype.ofFinite _
  rw [LinearMap.trace_eq_matrix_trace S bS, LinearMap.trace_eq_matrix_trace (PadicAlgCl p) bF,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have he : bF i = matrixEntriesEquiv (C.coordinatesOver e (bS i)) := by
    change C' ((b.baseChange (PadicAlgCl p)) i) =
      C' (AlgebraInvolution.changeCoefficients e ((b.baseChange S) i))
    rw [Basis.baseChange_apply, Basis.baseChange_apply, AlgebraInvolution.changeCoefficients_tmul, map_one]
  rw [he, h]
  change e ((b.baseChange S).repr (f (bS i)) i) =
    (bF.repr (C' (AlgebraInvolution.changeCoefficients e (f (bS i))))) i
  rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, repr_changeCoefficients b]

/-- The number of upper radical positions, counted once for each conjugate
pair of CM factors. -/
def radicalDimension (a : Cocharacter E n) : ℕ :=
  ∑ τ : E →+* ℝ, (Finset.univ.filter fun k : Fin n × Fin n =>
    IsRadicalPair (exponentPositions hΦ a (cmFactorEmbeddingEquiv Φ hΦ (τ, true))) k.1 k.2).card

private def conjugateIndex (i : MatrixIndex K n) : MatrixIndex K n :=
  (ComplexEmbedding.conjugate i.1, i.2.2.rev, i.2.1.rev)

private abbrev RadicalSlot (a : Cocharacter E n) (i : MatrixIndex K n) : Prop :=
  IsRadicalPair (exponentPositions hΦ a i.1) i.2.1 i.2.2

private theorem radicalSlot_conj {nfun : (K →+* ℂ) → ℕ} {a : Cocharacter E n}
    (ha : IsMinusculeExponent hΦ nfun a) (i : MatrixIndex K n) :
    RadicalSlot hΦ a (conjugateIndex i) ↔ RadicalSlot hΦ a i := by
  rcases i with ⟨i, k, l⟩
  simp only [RadicalSlot, conjugateIndex, IsRadicalPair, exponentPositions_conj hΦ ha,
    Fin.rev_rev, not_not, Fin.rev_lt_rev]
  tauto

include hΦ in
private theorem conjugateIndex_ne (i : MatrixIndex K n) : conjugateIndex i ≠ i := by
  intro h
  obtain ⟨⟨τ, b⟩, hb⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i.1
  have he := congrArg Prod.fst h
  change ComplexEmbedding.conjugate i.1 = i.1 at he
  rw [← hb, ← cmFactorEmbeddingEquiv_cmSwap hΦ] at he
  have hb' := congrArg Prod.snd ((cmFactorEmbeddingEquiv Φ hΦ).injective he)
  cases b <;> cases hb'

private theorem radicalSlot_card {nfun : (K →+* ℂ) → ℕ} {a : Cocharacter E n}
    (ha : IsMinusculeExponent hΦ nfun a) :
    (Finset.univ.filter (RadicalSlot hΦ a)).card = 2 * radicalDimension hΦ a := by
  let f (i : K →+* ℂ) := (Finset.univ.filter fun k : Fin n × Fin n => RadicalSlot hΦ a (i, k)).card
  have hf i : f (ComplexEmbedding.conjugate i) = f i := by
    let π : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm _ _ |>.trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)
    have he : (Finset.univ.filter fun k : Fin n × Fin n => RadicalSlot hΦ a (i, k)).map π.toEmbedding =
        Finset.univ.filter fun k : Fin n × Fin n => RadicalSlot hΦ a (ComplexEmbedding.conjugate i, k) := by
      ext k
      obtain ⟨l, rfl⟩ := π.surjective k
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (radicalSlot_conj hΦ ha (i, l)).symm
    exact (congrArg Finset.card he).symm.trans (Finset.card_map _)
  have hsum : (Finset.univ.filter (RadicalSlot hΦ a)).card = ∑ i, f i := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, f]
  rw [hsum, ← Equiv.sum_comp (cmFactorEmbeddingEquiv Φ hΦ) f, Fintype.sum_prod_type, radicalDimension, two_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_bool]
  have he := hf (cmFactorEmbeddingEquiv Φ hΦ (τ, true))
  rw [← cmFactorEmbeddingEquiv_cmSwap hΦ] at he
  change f (cmFactorEmbeddingEquiv Φ hΦ (τ, false)) = f (cmFactorEmbeddingEquiv Φ hΦ (τ, true)) at he
  rw [he]

section Dimensions

variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} (D : TestDatum.{u, v, w, uU} c θ nfun j)

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "S" => D.extension.field.Carrier
local notation "F" => PadicAlgCl p
local notation "e" => D.extension.embedding.restrictScalars ℚ
local notation "C" => D.geometric
local notation "R" => S ⊗[ℚ] A
local notation "coords" => D.geometric.coordinatesOver e
local notation "starS" => σ.rationalInvolution.baseChange S
local notation "r" => (localDegree p θ nfun * j)

private def mulBoth (x y : R) : R →ₗ[S] R where
  toFun z := x * z * y
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' a b := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The skew radical has one free geometric entry per permitted position in
one label of each conjugate pair. The trace of its projector descends the
geometric dimension to the coefficient field. -/
theorem finrank_skewRadical (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {a : Cocharacter E n} (ha : IsMinusculeExponent hΦ nfun a)
    (hF : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a) :
    Module.finrank S (skewRadical hΦ C e a) = radicalDimension hΦ a := by
  let U := exponentPositions hΦ a
  let χ (b : Bool) (i : K →+* ℂ) (k : Fin n) : F := if ((k ∈ U i) ↔ b = true) then 1 else 0
  have hcoeff {z : F} (h : z = 0 ∨ z = 1) : z ∈ Set.range (algebraMap ℚ_[p] F) := by
    rcases h with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩
  have hU (i : K →+* ℂ) : U ((frobeniusPerm K p θ ^ r) i) = U i := by
    ext k
    simp only [U, mem_exponentPositions, (labelledExponent_frobenius_iff hΦ r a).mp hF i k]
  have hex (b : Bool) : ∃ x : R, coords x = fun i => Matrix.diagonal (χ b i) := by
    apply D.geometric.exists_coordinatesOver_eq hn hunr D.extension
    · intro i k l
      apply hcoeff
      simp only [Matrix.diagonal_apply, χ]
      split_ifs <;> simp
    · intro i
      simp only [χ, hU]
  obtain ⟨P, hP⟩ := hex true
  obtain ⟨Q, hQ⟩ := hex false
  have hdiag (k : Fin n) : ∃ x : R, coords x = fun _ => Matrix.diagonal fun l => if l = k then 1 else 0 := by
    apply D.geometric.exists_coordinatesOver_eq hn hunr D.extension
    · intro i m n
      apply hcoeff
      simp only [Matrix.diagonal_apply]
      split_ifs <;> simp
    · intro _
      rfl
  choose L hL using hdiag
  let proj : Module.End S R := ∑ x : Fin n × Fin n,
    if x.1 < x.2 then mulBoth D (P * L x.1) (L x.2 * Q) else 0
  have hproj (x : R) (i : MatrixIndex K n) :
      matrixEntriesEquiv (coords (proj x)) i = if RadicalSlot hΦ a i then matrixEntriesEquiv (coords x) i else 0 := by
    rcases i with ⟨i, k, l⟩
    change coords (proj x) i k l = if RadicalSlot hΦ a (i, k, l) then coords x i k l else 0
    simp only [proj, LinearMap.sum_apply, map_sum, Finset.sum_apply, Matrix.sum_apply]
    rw [Fintype.sum_eq_single (k, l)]
    · by_cases hkl : k < l
      · simp only [hkl, mulBoth, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Pi.mul_apply,
          hP, hQ, hL, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte]
        by_cases hk : labelledExponent hΦ a i k = 1 <;> by_cases hl : labelledExponent hΦ a i l = 1 <;>
          simp [RadicalSlot, IsRadicalPair, U, χ, hk, hl, hkl]
      · simp [RadicalSlot, IsRadicalPair, hkl]
    · rintro ⟨m, o⟩ hne
      have hDiff : k ≠ m ∨ l ≠ o := by
        by_contra! h
        exact hne (Prod.ext h.1.symm h.2.symm)
      by_cases hmo : m < o
      · simp only [hmo, ite_true, mulBoth, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Pi.mul_apply,
          hP, hQ, hL, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
        rcases hDiff with h | h <;> simp [h]
      · simp [hmo]
  let anti : Module.End S R := (2 : S)⁻¹ • (proj - (σ.rationalInvolution.baseChange S).linear.comp proj)
  let geom : Module.End F (MatrixIndex K n → F) :=
    { toFun := fun x i => if RadicalSlot hΦ a i then (2 : F)⁻¹ * (x i - x (conjugateIndex i)) else 0
      map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' s x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hgeom (x : R) : geom (matrixEntriesEquiv (coords x)) = matrixEntriesEquiv (coords (anti x)) := by
    funext i
    rcases i with ⟨i, k, l⟩
    change _ = coords (anti x) i k l
    simp only [anti, geom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      D.geometric.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, Pi.sub_apply, Matrix.sub_apply,
      smul_eq_mul, map_inv₀, map_ofNat]
    change _ = (2 : F)⁻¹ * (coords (proj x) i k l - coords (starS (proj x)) i k l)
    rw [D.geometric.coordinatesOver_involution e hn]
    have h₁ := hproj x (i, k, l)
    have h₂ := hproj x (conjugateIndex (i, k, l))
    change coords (proj x) i k l = _ at h₁
    change coords (proj x) (ComplexEmbedding.conjugate i) l.rev k.rev = _ at h₂
    rw [h₁, h₂]
    simp only [radicalSlot_conj hΦ ha]
    split_ifs <;> simp [matrixEntriesEquiv, conjugateIndex]
  have hanti : LinearMap.IsProj (skewRadical hΦ C e a) anti := by
    constructor
    · intro x
      refine ⟨fun i k l hi => ?_, ?_⟩
      · have he := congrFun (hgeom x) (i, k, l)
        exact he.symm.trans (ite_eq_right hi)
      · simp only [anti, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply]
        change starS ((2 : S)⁻¹ • (proj x - starS (proj x))) = _
        rw [AlgebraInvolution.apply_smul, (σ.rationalInvolution.baseChange S).linear.map_sub, AlgebraInvolution.apply_apply,
          ← smul_neg, neg_sub]
    · intro x hx
      have hp : proj x = x := D.geometric.coordinatesOver_injective e (by
        funext i
        ext k l
        have he := hproj x (i, k, l)
        change coords (proj x) i k l = if RadicalSlot hΦ a (i, k, l) then coords x i k l else 0 at he
        rw [he]
        split_ifs with h
        · rfl
        · exact (hx.1 i k l h).symm)
      change (2 : S)⁻¹ • (proj x - starS (proj x)) = x
      rw [hp, hx.2, sub_neg_eq_add, ← two_smul S, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have htrace : LinearMap.trace F _ geom = (radicalDimension hΦ a : F) := by
    rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (MatrixIndex K n)), Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, geom,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (conjugateIndex_ne hΦ _), sub_zero, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, radicalSlot_card hΦ ha, Nat.cast_mul]
    push_cast
    field_simp
  have h := trace_coordinate_transport C e anti geom hgeom
  rw [hanti.trace, htrace, map_natCast] at h
  exact Nat.cast_injective h

end Dimensions

section Lattice

variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} (D : TestDatum.{u, v, w, uU} c θ nfun j)

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "S" => D.extension.field.Carrier
local notation "T" => D.extension.localData
local notation "O" => D.extension.localData.Integers
local notation "F" => PadicAlgCl p
local notation "e" => D.extension.embedding.restrictScalars ℚ
local notation "C" => D.geometric
local notation "R" => S ⊗[ℚ] A
local notation "coords" => D.geometric.coordinatesOver e
local notation "W" a => skewRadical hΦ C e a
local notation "r" => (localDegree p θ nfun * j)

private def integralRadical (a : Cocharacter E n) : Submodule O (W a) where
  carrier := {x | (x : R) ∈ matrixOrder C e}
  zero_mem' := by
    change (0 : R) ∈ matrixOrder C e
    exact zero_mem _
  add_mem' := fun {x y} hx hy => by
    change (x : R) + (y : R) ∈ matrixOrder C e
    exact add_mem hx hy
  smul_mem' b x hx := by
    change (b : S) • (x : R) ∈ matrixOrder C e
    rw [mem_matrixOrder_iff]
    intro i k l
    rw [D.geometric.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_mem ((D.extension.mem_integers_iff b.val).mp b.property) (hx i k l)

private theorem clear_denominators {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ m : ℕ, ∀ i, (p : F) ^ m * f i ∈ geometricIntegers p := by
  have h (i : ι) : ∀ᶠ m : ℕ in atTop, ‖(p : F) ^ m * f i‖ < 1 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : F))
      (prime_norm_pos_lt_one (p := p)).2).mul_const ‖f i‖
    rw [zero_mul] at ht
    have he := ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    simpa only [norm_mul, norm_pow] using he
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr h).exists
  exact ⟨m, fun i => (mem_geometricIntegers_iff_norm_le_one _).mpr (hm i).le⟩

private theorem integralRadical_finite (a : Cocharacter E n) : Module.Finite O (integralRadical hΦ D a) := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let I := Module.Free.ChooseBasisIndex ℚ A
  let : Fintype I := Fintype.ofFinite I
  let b := Module.Free.chooseBasis ℚ A
  let bS := b.baseChange S
  let C' := D.geometric.coordinates.toLinearEquiv.trans matrixEntriesEquiv
  let ℓ (i : I) := ((b.baseChange F).coord i).comp C'.symm.toLinearMap
  let bM := Pi.basisFun F (MatrixIndex K n)
  obtain ⟨m, hm⟩ := clear_denominators (p := p) (fun k : I × MatrixIndex K n => ℓ k.1 (bM k.2))
  have hp0 : (p : S) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hint (x : integralRadical hΦ D a) (i : I) :
      (p : S) ^ m * bS.repr (x.val : R) i ∈ O := by
    let y := C' (AlgebraInvolution.changeCoefficients e (x.val : R))
    have he : ℓ i y = e (bS.repr (x.val : R) i) := by
      change (b.baseChange F).repr (C'.symm (C' _)) i = _
      rw [LinearEquiv.symm_apply_apply, repr_changeCoefficients b]
    rw [D.extension.mem_integers_iff, show D.extension.embedding ((p : S) ^ m * bS.repr (x.val : R) i) =
      e ((p : S) ^ m * bS.repr (x.val : R) i) from rfl, map_mul, map_pow, map_natCast, ← he]
    have hsum : (p : F) ^ m * ℓ i y = ∑ k : MatrixIndex K n, ((p : F) ^ m * ℓ i (bM k)) * y k := by
      conv_lhs => rw [← bM.sum_repr y]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun k _ => by simp only [bM, Pi.basisFun_repr]; ring
    rw [hsum]
    have hx : ((x.val : W a) : R) ∈ matrixOrder C e := x.property
    exact sum_mem fun k _ => mul_mem (hm (i, k)) ((mem_matrixOrder_iff _ _ _).mp hx k.1 k.2.1 k.2.2)
  let f : integralRadical hΦ D a →ₗ[O] (I → O) :=
    { toFun := fun x i => ⟨(p : S) ^ m * bS.repr (x.val : R) i, hint x i⟩
      map_add' x y := by
        funext i
        apply Subtype.ext
        change (p : S) ^ m * bS.repr ((x.val : R) + y.val) i =
          (p : S) ^ m * bS.repr (x.val : R) i + (p : S) ^ m * bS.repr (y.val : R) i
        rw [map_add, Finsupp.add_apply, mul_add]
      map_smul' o x := by
        funext i
        apply Subtype.ext
        change (p : S) ^ m * bS.repr ((o : S) • (x.val : R)) i =
          (o : S) * ((p : S) ^ m * bS.repr (x.val : R) i)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm] }
  apply Module.Finite.of_injective f
  intro x y heq
  apply Subtype.ext
  apply Subtype.ext
  apply bS.repr.injective
  ext i
  have h := congrArg Subtype.val (congrFun heq i)
  exact mul_left_cancel₀ (pow_ne_zero _ hp0) h

private theorem integralRadical_isLattice (a : Cocharacter E n) :
    Submodule.IsLattice S (integralRadical hΦ D a) where
  fg := Module.Finite.iff_fg.mp (integralRadical_finite hΦ D a)
  span_eq_top := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨m, hm⟩ := clear_denominators (p := p) (fun k : MatrixIndex K n => coords (x : R) k.1 k.2.1 k.2.2)
    have hx : (p : S) ^ m • x ∈ integralRadical hΦ D a := by
      change (p : S) ^ m • (x : R) ∈ matrixOrder C e
      rw [mem_matrixOrder_iff]
      intro i k l
      rw [D.geometric.coordinatesOver_smul, map_pow, map_natCast, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      exact hm (i, k, l)
    have h : (p : S) ^ m • x ∈ Submodule.span S (integralRadical hΦ D a : Set (W a)) :=
      Submodule.subset_span hx
    have hp : (p : S) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    simpa only [smul_smul, inv_mul_cancel₀ hp, one_smul] using
      (Submodule.span S (integralRadical hΦ D a : Set (W a))).smul_mem ((p : S) ^ m)⁻¹ h

private theorem extension_residue_card : D.extension.localData.residueCardinality = p ^ r := by
  have hd := D.extension.localData.ramificationIndex_mul_residueDegree
  rw [D.extension.unramified, one_mul, D.extension.cyclic.2.1] at hd
  rw [D.extension.localData.residueCardinality_eq_pow, hd]

private theorem residue_vector_surjective {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module O M] (b : Basis ι O M) :
    Function.Surjective (fun x : M => fun i => D.extension.localData.residue (b.repr x i)) := by
  intro f
  choose a ha using fun i => IsLocalRing.residue_surjective (f i)
  refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm a), ?_⟩
  funext i
  dsimp only
  rw [LinearEquiv.apply_symm_apply]
  exact ha i

private theorem residue_vector_eq_iff {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module O M] (b : Basis ι O M) (x y : M) :
    (fun i => D.extension.localData.residue (b.repr x i)) = (fun i => D.extension.localData.residue (b.repr y i)) ↔
      ∃ z : M, y - x = (p : O) • z := by
  have hπ := D.extension.localData.span_prime_eq_maximalIdeal_pow
  rw [D.extension.unramified, pow_one] at hπ
  have hcoord (i : ι) : D.extension.localData.residue (b.repr x i) = D.extension.localData.residue (b.repr y i) ↔
      ∃ a : O, b.repr (y - x) i = (p : O) * a := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← hπ,
      Ideal.mem_span_singleton]
    simp only [map_sub, Finsupp.sub_apply, Dvd.dvd]
  constructor
  · intro h
    choose a ha using fun i => (hcoord i).mp (congrFun h i)
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm a), b.repr.injective ?_⟩
    refine Finsupp.ext fun i => ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
    exact ha i
  · rintro ⟨z, hz⟩
    funext i
    exact (hcoord i).mpr ⟨b.repr z i, by rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul]⟩

private theorem divided_difference_mem_iff {a : Cocharacter E n} (x y : integralRadical hΦ D a) :
    (p : S)⁻¹ • ((y.val - x.val : W a) : R) ∈ matrixOrder C e ↔
      ∃ z : integralRadical hΦ D a, y - x = (p : O) • z := by
  have hp0 : (p : S) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · intro h
    let z : integralRadical hΦ D a := ⟨(p : S)⁻¹ • (y.val - x.val), h⟩
    refine ⟨z, Subtype.ext ?_⟩
    change y.val - x.val = (p : S) • ((p : S)⁻¹ • (y.val - x.val))
    rw [smul_smul, mul_inv_cancel₀ hp0, one_smul]
  · rintro ⟨z, hz⟩
    have he : y.val - x.val = (p : S) • z.val := congrArg Subtype.val hz
    rw [he]
    change (p : S)⁻¹ • ((p : S) • (z.val : R)) ∈ matrixOrder C e
    rw [smul_smul, inv_mul_cancel₀ hp0, one_smul]
    exact z.property

/-- The extension fibre has one residue coordinate for each dimension of
the skew radical over the extension. -/
theorem card_minusculeFibre (B : SphericalBaseChange hΦ D)
    (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {a : Cocharacter E n} (ha : IsMinusculeExponent hΦ nfun a)
    (hF : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a) :
    Nat.card (MinusculeFibre hΦ D B a) = p ^ (r * radicalDimension hΦ a) := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let Λ := integralRadical hΦ D a
  let : Λ.IsLattice S := integralRadical_isLattice hΦ D a
  let d := Module.finrank O Λ
  let b := Module.finBasis O Λ
  let π (x : Λ) : Fin d → D.extension.localData.ResidueField := fun i => D.extension.localData.residue (b.repr x i)
  have hπ : Function.Surjective π := residue_vector_surjective (M := Λ) D b
  obtain ⟨t, ht, ht'⟩ := exists_minusculePoint hΦ D hn hunr hconj ha hF
  let φ (x : Λ) := radicalCoset hΦ D B hn ht ha ht' x.val x.property
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨x, hx, he⟩ := exists_radicalCoset hΦ D B hn ht ha ht' q
    exact ⟨⟨x, hx⟩, he⟩
  have hEq (x y : Λ) : φ x = φ y ↔ π x = π y :=
    (radicalCoset_eq_iff hΦ D B hn ht ha ht' x.val y.val x.property y.property).trans
      ((divided_difference_mem_iff hΦ D x y).trans (residue_vector_eq_iff (M := Λ) D b x y).symm)
  let f : (Fin d → D.extension.localData.ResidueField) → MinusculeFibre hΦ D B a := fun z => φ (hπ z).choose
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have hx := (hEq _ _).mp he
      rw [(hπ x).choose_spec, (hπ y).choose_spec] at hx
      exact hx
    · intro q
      obtain ⟨x, rfl⟩ := hφ q
      exact ⟨π x, (hEq _ _).mpr (hπ (π x)).choose_spec⟩
  have hd : d = radicalDimension hΦ a := by
    change Module.finrank O Λ = _
    rw [← finrank_skewRadical hΦ D hn hunr ha hF]
    exact congrArg Cardinal.toNat (Submodule.IsLattice.rank' S Λ)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_fin,
    ← show D.extension.localData.residueCardinality = Nat.card D.extension.localData.ResidueField from rfl,
    extension_residue_card D, hd, ← pow_mul]

end Lattice


section Normalization

private theorem root_pair_sum (b : Fin n → ℤ) :
    ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * b k =
      ∑ i : Fin n × Fin n, if i.1 < i.2 then b i.1 - b i.2 else 0 := by
  have hL (i : Fin n) : (∑ j : Fin n, if i < j then b i else 0) = ((n : ℤ) - 1 - (i : ℤ)) * b i := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j => i < j) = Finset.Ioi i by ext j; simp,
      Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi]
    have hi := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hR (i : Fin n) : (∑ j : Fin n, if j < i then b i else 0) = (i : ℤ) * b i := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j => j < i) = Finset.Iio i by ext j; simp,
      Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
  symm
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then b i else 0) -
        (∑ j : Fin n, ∑ i : Fin n, if i < j then b j else 0) := by
      rw [Finset.sum_comm (f := fun j i => if i < j then b j else 0), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]
    _ = _ := by
      simp only [hL, hR, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

private theorem binary_root_pair_sum (s : Finset (Fin n)) :
    let b (i : Fin n) : ℤ := if i ∈ s then 1 else 0
    2 * ((Finset.univ.filter fun k : Fin n × Fin n => IsRadicalPair s k.1 k.2).card : ℤ) =
      (∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * b k) + (s.card : ℤ) * sᶜ.card := by
  intro b
  let A := Finset.univ.filter (fun k : Fin n × Fin n => IsRadicalPair s k.1 k.2)
  let B := Finset.univ.filter (fun k : Fin n × Fin n => k.1 ∉ s ∧ k.2 ∈ s ∧ k.1 < k.2)
  let T := s ×ˢ sᶜ
  let pos (k : Fin n × Fin n) : Prop := k.1 < k.2
  have ha : T.filter pos = A := by
    ext k
    simp only [T, pos, A, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ, true_and]
    simp only [IsRadicalPair]
    tauto
  have hb : (T.filter fun k => ¬pos k).map (Equiv.prodComm _ _).toEmbedding = B := by
    ext k
    simp only [T, pos, B, Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ, true_and, not_lt]
    refine ⟨fun ⟨⟨h₂, h₁⟩, h⟩ => ⟨h₁, h₂, lt_of_le_of_ne h ?_⟩,
      fun ⟨h₁, h₂, h⟩ => ⟨⟨h₂, h₁⟩, h.le⟩⟩
    exact fun eq => h₁ (eq.symm ▸ h₂)
  have hcard : A.card + B.card = s.card * sᶜ.card := by
    rw [← ha, ← hb, Finset.card_map, ← Finset.card_product]
    convert Finset.card_filter_add_card_filter_not (s := T) pos
  have hsum : (∑ k : Fin n × Fin n, if k.1 < k.2 then b k.1 - b k.2 else 0) =
      (A.card : ℤ) - (B.card : ℤ) := by
    simp only [A, B, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h₁ : k.1 ∈ s <;> by_cases h₂ : k.2 ∈ s <;> by_cases hn : k.1 < k.2 <;>
      simp [IsRadicalPair, b, h₁, h₂, hn]
  change 2 * (A.card : ℤ) = _
  rw [root_pair_sum b, hsum, ← Nat.cast_mul, ← hcard, Nat.cast_add]
  ring

/-- The normalized size of a minuscule fibre is the geometric weight factor.
The term `2ρ` removes the change in the upper radical dimension across the
Weyl orbit. -/
theorem two_radicalDimension_eq {nfun : (K →+* ℂ) → ℕ} {a : Cocharacter E n}
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    (ha : IsMinusculeExponent hΦ nfun a) :
    2 * (radicalDimension hΦ a : ℤ) = twoRhoPairing a + (hodgeDim (cmHodge hΦ nfun) : ℤ) := by
  rw [radicalDimension, twoRhoPairing, hodgeDim, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let i := cmFactorEmbeddingEquiv Φ hΦ (τ, true)
  let s := exponentPositions hΦ a i
  have hbit (k : Fin n) : a.2 τ k = if k ∈ s then 1 else 0 := by
    have he : labelledExponent hΦ a i k = a.2 τ k := by
      rw [show i = cmFactorEmbeddingEquiv Φ hΦ (τ, true) from rfl, labelledExponent, Equiv.symm_apply_apply]
      rfl
    rcases ha.2.1 i k with h | h <;> simp [s, h, ← he]
  have hc : s.card = cmHodge hΦ nfun (τ, true) := ha.2.2 i
  have hc' : sᶜ.card = cmHodge hΦ nfun (τ, false) := by
    rw [Finset.card_compl, Fintype.card_fin, hc]
    have := cmHodge_add hΦ nfun hconj τ
    omega
  change 2 * ((Finset.univ.filter fun k : Fin n × Fin n => IsRadicalPair s k.1 k.2).card : ℤ) = _
  convert binary_root_pair_sum s using 1
  simp only [Nat.cast_mul, hbit, hc, hc']

end Normalization

end Langlands.Shimura.KottwitzLocal
