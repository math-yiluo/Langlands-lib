import Langlands.Global.RationalAdelicLattice
import Langlands.Global.PositiveRealIdeles
import Langlands.Global.HeckeCharacter
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Extending characters of the square-one rational ideles -/

noncomputable section

open NumberField Set Topology
open scoped NNReal RestrictedProduct

namespace Langlands.Global.RationalIdeleSign

local notation "I" => Ideles ℚ
local notation "If" => FiniteIdeles ℚ
local notation "v∞" => Rat.infinitePlace

private def realCompletion : InfiniteCompletion ℚ v∞ ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace

private def realEval : InfiniteAdeles ℚ →+* ℝ :=
  realCompletion.toRingHom.comp (Pi.evalRingHom (fun v => InfiniteCompletion ℚ v) v∞)

private theorem realEval_apply (x : InfiniteAdeles ℚ) : realEval x = realCompletion (x v∞) := rfl

private theorem realEval_injective : Function.Injective realEval := by
  intro x y h
  funext v
  have hv : v = v∞ := Subsingleton.elim _ _
  rw [hv]
  exact realCompletion.injective h

private theorem continuous_realEval : Continuous realEval :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous.comp
    (continuous_apply v∞)

private def infiniteUnit (t : ℝˣ) : (InfiniteAdeles ℚ)ˣ :=
  Units.map (PositiveRealIdeles.infiniteRealEmbedding ℚ).toMonoidHom t

/-- The actual real idele at the unique infinite place of the rational field. -/
def realInclusion : ℝˣ →ₜ* I :=
  (infiniteIdelesInclusion ℚ).comp
    ⟨Units.map (PositiveRealIdeles.infiniteRealEmbedding ℚ).toMonoidHom,
      (PositiveRealIdeles.continuous_infiniteRealEmbedding ℚ).units_map _⟩

/-- Projection from the actual rational ideles to the real unit group. -/
def realProjection : I →ₜ* ℝˣ where
  toMonoidHom := (Units.map realEval.toMonoidHom).comp
    ((MonoidHom.fst _ _).comp (ideleProductEquiv ℚ).toMonoidHom)
  continuous_toFun := (continuous_realEval.units_map _).comp
    (continuous_fst.comp (ideleProductEquiv ℚ).continuous)

/-- Projection to all finite components at once. -/
def finiteProjection : I →ₜ* If where
  toMonoidHom := (MonoidHom.snd _ _).comp (ideleProductEquiv ℚ).toMonoidHom
  continuous_toFun := continuous_snd.comp (ideleProductEquiv ℚ).continuous

@[simp] theorem realProjection_realInclusion (t : ℝˣ) : realProjection (realInclusion t) = t := by
  apply Units.ext
  change realCompletion (PositiveRealIdeles.realEmbedding ℚ v∞ (t : ℝ)) = (t : ℝ)
  rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
  exact realCompletion.apply_symm_apply _

@[simp] theorem realProjection_finiteInclusion (x : If) :
    realProjection (finiteIdelesInclusion ℚ x) = 1 :=
  map_one (Units.map realEval.toMonoidHom)

@[simp] theorem finiteProjection_realInclusion (t : ℝˣ) : finiteProjection (realInclusion t) = 1 := rfl

@[simp] theorem finiteProjection_finiteInclusion (x : If) :
    finiteProjection (finiteIdelesInclusion ℚ x) = x := rfl

/-- The real and finite components reconstruct the actual idele. -/
theorem realInclusion_mul_finiteInclusion (x : I) :
    realInclusion (realProjection x) * finiteIdelesInclusion ℚ (finiteProjection x) = x := by
  apply (ideleProductEquiv ℚ).injective
  apply Prod.ext
  · apply Units.ext
    apply realEval_injective
    have h := congrArg (fun t : ℝˣ => (t : ℝ))
      (realProjection_realInclusion (realProjection x))
    change realEval ((infiniteUnit (realProjection x)).val * 1) = realEval x.val.1
    rwa [mul_one]
  · change (1 : If) * finiteProjection x = (ideleProductEquiv ℚ x).2
    exact one_mul _

/-- The real components of principal ideles are the rational embeddings. -/
@[simp] theorem realProjection_diagonal (a : ℚˣ) :
    realProjection (diagonalUnits ℚ a) = Units.map (algebraMap ℚ ℝ).toMonoidHom a := by
  apply Units.ext
  exact RingHom.congr_fun
    (Subsingleton.elim (realEval.comp (algebraMap ℚ (InfiniteAdeles ℚ))) (algebraMap ℚ ℝ)) a.val

private def realAbs : ℝˣ →ₜ* ℝ≥0ˣ := (IdeleAbsoluteValue.full ℚ).comp realInclusion

private theorem realAbs_val (t : ℝˣ) : ((realAbs t : ℝ≥0) : ℝ) = |(t : ℝ)| := by
  classical
  change (((IdeleAbsoluteValue.full ℚ (infiniteIdelesInclusion ℚ (infiniteUnit t))) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.full_infiniteIdelesInclusion, IdeleAbsoluteValue.coe_infinite]
  rw [Fintype.prod_subsingleton _ v∞, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  exact PositiveRealIdeles.norm_realEmbedding ℚ v∞ t.val

private theorem full_eq_realAbs_mul_finite (x : I) :
    IdeleAbsoluteValue.full ℚ x = realAbs (realProjection x) * IdeleAbsoluteValue.finite ℚ (finiteProjection x) := by
  conv_lhs => rw [← realInclusion_mul_finiteInclusion x, map_mul,
    IdeleAbsoluteValue.full_finiteIdelesInclusion]
  rfl

/-- The diagonal of the rational units in the finite ideles. -/
def rationalFiniteDiagonal : ℚˣ →* If :=
  Units.map (algebraMap ℚ (FiniteAdeles ℚ)).toMonoidHom

private theorem finiteProjection_diagonal (a : ℚˣ) :
    finiteProjection (diagonalUnits ℚ a) = rationalFiniteDiagonal a := rfl

private def positiveRationalUnits : Subgroup ℚˣ where
  carrier := {a | 0 < (a : ℚ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change 0 < ((a * b : ℚˣ) : ℚ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  inv_mem' {a} ha := by
    change 0 < ((a⁻¹ : ℚˣ) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

private abbrev finiteIntegral := IdeleAbsoluteValue.allIntegral ℚ

private theorem pos_principal_eq_one_of_integral (a : ℚˣ) (ha : 0 < (a : ℚ))
    (hint : rationalFiniteDiagonal a ∈ finiteIntegral) : a = 1 := by
  have h := IdeleAbsoluteValue.full_diagonalUnits ℚ a
  rw [full_eq_realAbs_mul_finite, realProjection_diagonal, finiteProjection_diagonal] at h
  have hfin : IdeleAbsoluteValue.finite ℚ (rationalFiniteDiagonal a) = 1 :=
    Units.ext (IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral ℚ _ hint)
  rw [hfin, mul_one] at h
  have hr := congrArg (fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ)) h
  rw [realAbs_val] at hr
  change |((a : ℚ) : ℝ)| = 1 at hr
  rw [abs_of_pos (by exact_mod_cast ha)] at hr
  exact Units.ext (by change (a : ℚ) = 1; exact_mod_cast hr)

private theorem exists_pos_principal_mul_integral (x : If) :
    ∃ (a : ℚˣ), 0 < (a : ℚ) ∧ ∃ k ∈ finiteIntegral, x = rationalFiniteDiagonal a * k := by
  obtain ⟨a, ha, u, v, hu, hv, huv, hx⟩ := RationalLattice.exists_pos_rat_mul_unit x.val x.isUnit
  let k : If := ⟨u, v, huv, by rwa [mul_comm]⟩
  exact ⟨Units.mk0 a (ne_of_gt ha), ha, k, ⟨hu, hv⟩, Units.ext hx⟩

private theorem isCompact_finiteIntegral : IsCompact (finiteIntegral : Set If) := by
  let : T2Space (FiniteAdeles ℚ) := inferInstanceAs
    (T2Space (Πʳ v : FinitePlace ℚ, [FiniteCompletion ℚ v, v.adicCompletionIntegers ℚ]))
  have hF := isCompact_integralFiniteAdeles ℚ
  have hproduct : IsCompact ((integralFiniteAdeles ℚ : Set (FiniteAdeles ℚ)) ×ˢ
      (MulOpposite.unop ⁻¹' (integralFiniteAdeles ℚ : Set (FiniteAdeles ℚ)))) :=
    hF.prod (MulOpposite.opHomeomorph.isCompact_preimage.mp hF)
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hproduct

private theorem exists_compactOpen_in_nhds {W : Set If} (hW : W ∈ 𝓝 (1 : If)) :
    ∃ K : OpenSubgroup If, IsCompact (K : Set If) ∧ (K : Set If) ⊆ W := by
  let : T2Space (FiniteAdeles ℚ) := inferInstanceAs
    (T2Space (Πʳ v : FinitePlace ℚ, [FiniteCompletion ℚ v, v.adicCompletionIntegers ℚ]))
  let : LocallyCompactSpace If := isCompact_finiteIntegral.locallyCompactSpace_of_mem_nhds_of_group
    finiteIntegral.mem_nhds_one
  let : TotallyDisconnectedSpace (FiniteAdeles ℚ) := finiteAdeles_totallyDisconnectedSpace ℚ
  let : TotallyDisconnectedSpace If :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig If).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 W hW

private theorem mem_integral_of_square_one (x : rootsOfUnity 2 (FiniteAdeles ℚ)) :
    (x : If) ∈ finiteIntegral := by
  let a : If := x
  have ha : a ^ 2 = 1 := x.property
  have hinv : a⁻¹ = a := (eq_inv_of_mul_eq_one_left (by rwa [← pow_two])).symm
  have hint (v : FinitePlace ℚ) : a.val v ∈ v.adicCompletionIntegers ℚ := by
    have hsq := congrArg (fun t : If => t.val v) ha
    change (a.val v) ^ 2 = 1 at hsq
    rcases sq_eq_one_iff.mp hsq with h | h
    · rw [h]; exact (v.adicCompletionIntegers ℚ).one_mem
    · rw [h]; exact (v.adicCompletionIntegers ℚ).neg_mem 1 (v.adicCompletionIntegers ℚ).one_mem
  exact ⟨hint, fun v => by change a⁻¹.val v ∈ _; rw [hinv]; exact hint v⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A continuous character on the square-one finite ideles extends to a
finite-order character of the actual finite ideles trivial on positive rationals. -/
theorem exists_finiteCharacter (ε : rootsOfUnity 2 (FiniteAdeles ℚ) →ₜ* ℂˣ) :
    ∃ φ : If →ₜ* ℂˣ,
      (∀ a : ℚˣ, 0 < (a : ℚ) → φ (rationalFiniteDiagonal a) = 1) ∧
      (∀ x : rootsOfUnity 2 (FiniteAdeles ℚ), φ x = ε x) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ x : If, φ x ^ m = 1) := by
  classical
  let M := rootsOfUnity 2 (FiniteAdeles ℚ)
  have hsquare (x : M) : ε x ^ 2 = 1 := by
    rw [← map_pow, show x ^ 2 = 1 from Subtype.ext x.property, map_one]
  have ho : IsOpen {x : M | (ε x : ℂ) ≠ -1} :=
    isOpen_compl_singleton.preimage (Units.continuous_val.comp ε.continuous)
  obtain ⟨W, hWopen, hW⟩ := isOpen_induced_iff.mp ho
  have h1W : (1 : If) ∈ W := by
    have h : (1 : M) ∈ {x : M | (ε x : ℂ) ≠ -1} := by simp
    rwa [← hW] at h
  have hkerW (x : M) (hx : (x : If) ∈ W) : ε x = 1 := by
    have h : (ε x : ℂ) ≠ -1 := by
      have hx' : x ∈ Subtype.val ⁻¹' W := hx
      rwa [hW] at hx'
    apply Units.ext
    have he := (mem_rootsOfUnity' 2 (ε x)).mp (hsquare x)
    exact (sq_eq_one_iff.mp he).resolve_right h
  obtain ⟨K, _, hK⟩ := exists_compactOpen_in_nhds
    (Filter.inter_mem (hWopen.mem_nhds h1W) finiteIntegral.mem_nhds_one)
  let P := positiveRationalUnits.map rationalFiniteDiagonal
  let N := P ⊔ K.toSubgroup
  have hN : IsOpen (N : Set If) := N.isOpen_of_openSubgroup (U := K) le_sup_right
  let B := If ⧸ N
  let : DiscreteTopology B := QuotientGroup.discreteTopology hN
  let proj : If →* B := QuotientGroup.mk' N
  have hp : ∀ a : ℚˣ, 0 < (a : ℚ) → proj (rationalFiniteDiagonal a) = 1 := fun a ha =>
    (QuotientGroup.eq_one_iff _).mpr ((show P ≤ N from le_sup_left) ⟨a, ha, rfl⟩)
  have hsurj : Function.Surjective (proj.comp finiteIntegral.toSubgroup.subtype) := by
    intro b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨a, ha, k, hk, hx⟩ := exists_pos_principal_mul_integral x
    refine ⟨⟨k, hk⟩, ?_⟩
    change proj k = proj x
    rw [hx, map_mul, hp a ha]
    exact (one_mul (proj k)).symm
  let : CompactSpace (finiteIntegral : Subgroup If) :=
    isCompact_iff_compactSpace.mp isCompact_finiteIntegral
  have hc : Continuous (proj.comp finiteIntegral.toSubgroup.subtype) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  let : CompactSpace B := hsurj.compactSpace hc
  let : Finite B := finite_of_compact_of_discrete
  let f := (proj.comp M.subtype).rangeRestrict
  have hfker : f.ker ≤ ε.toMonoidHom.ker := by
    intro x hx
    have hxN : (x : If) ∈ N := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx)
    obtain ⟨_, ⟨a, ha, rfl⟩, k, hk, he⟩ := Subgroup.mem_sup_of_normal_right.mp hxN
    have hk' : k ∈ finiteIntegral := (hK hk).2
    have ha' : rationalFiniteDiagonal a ∈ finiteIntegral := by
      have hh := finiteIntegral.mul_mem (mem_integral_of_square_one x) (finiteIntegral.inv_mem hk')
      rwa [← he, mul_inv_cancel_right] at hh
    have ha1 := pos_principal_eq_one_of_integral a ha ha'
    have hxk : k = (x : If) := by simpa [ha1] using he
    exact hkerW x ((hxk ▸ hK hk).1)
  let η := f.liftOfSurjective (proj.comp M.subtype).rangeRestrict_surjective
    ⟨ε.toMonoidHom, hfker⟩
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_complex_character_extension
    (A := (proj.comp M.subtype).range) (B := B)
    (proj.comp M.subtype).range.subtype Subtype.val_injective η
  let φ : If →ₜ* ℂˣ := ⟨ψ.comp proj,
    (continuous_of_discreteTopology : Continuous ψ).comp QuotientGroup.continuous_mk⟩
  refine ⟨φ, fun a ha => ?_, fun x => ?_, Nat.card B, Nat.card_pos, fun x => ?_⟩
  · change ψ (proj (rationalFiniteDiagonal a)) = 1
    rw [hp a ha, map_one]
  · exact (DFunLike.congr_fun hψ (f x)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _)
  · change ψ (proj x) ^ Nat.card B = 1
    rw [← map_pow, pow_card_eq_one', map_one]

private def mapSquareOne {R S : Type*} [CommMonoid R] [CommMonoid S]
    [TopologicalSpace Rˣ] [TopologicalSpace Sˣ] (f : Rˣ →ₜ* Sˣ) :
    rootsOfUnity 2 R →ₜ* rootsOfUnity 2 S where
  toMonoidHom := (f.toMonoidHom.comp (rootsOfUnity 2 R).subtype).codRestrict _ (fun x => by
    change f (x : Rˣ) ^ 2 = 1
    rw [← map_pow, (show (x : Rˣ) ^ 2 = 1 from x.property), map_one])
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

private theorem unitNegOne_sq (R : Type*) [CommRing R] : (-1 : Rˣ) ^ 2 = 1 :=
  Units.ext (show (-1 : R) ^ 2 = 1 from neg_one_sq)

private theorem eq_one_or_eq_neg_one_of_square {R : Type*} [CommRing R] [NoZeroDivisors R]
    (t : Rˣ) (ht : t ^ 2 = 1) : t = 1 ∨ t = -1 :=
  Units.eq_or_eq_neg_of_sq_eq_sq t 1 (ht.trans (one_pow _).symm)

/-- The nontrivial sign at the infinite place, with all finite components one. -/
def negativeRealSign : rootsOfUnity 2 (Adeles ℚ) :=
  mapSquareOne realInclusion ⟨-1, unitNegOne_sq ℝ⟩

/-- The real scalar regarded as a nonzero complex number. -/
def complexOfRealUnit : ℝˣ →ₜ* ℂˣ :=
  ⟨Units.map Complex.ofRealHom.toMonoidHom, Complex.continuous_ofReal.units_map _⟩

private def positiveComplexUnit : ℝ≥0ˣ →ₜ* ℂˣ :=
  complexOfRealUnit.comp ⟨Units.map NNReal.toRealHom.toMonoidHom,
    NNReal.continuous_coe.units_map _⟩

private theorem norm_complexOfRealUnit (t : ℝˣ) : ‖(complexOfRealUnit t : ℂ)‖ = |(t : ℝ)| :=
  Complex.norm_real _

private theorem norm_positiveComplexUnit (t : ℝ≥0ˣ) :
    ‖(positiveComplexUnit t : ℂ)‖ = ((t : ℝ≥0) : ℝ) := by
  change ‖(((t : ℝ≥0) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]

/-- The scalar idele character with real exponent `e`, a finite character `φ`,
and the finite idelic norm to exponent `e`. -/
def scalarIdeleCharacter (e : ℕ) (φ : If →ₜ* ℂˣ) : I →ₜ* ℂˣ :=
  (complexOfRealUnit.comp realProjection) ^ e *
    ((positiveComplexUnit.comp (IdeleAbsoluteValue.finite ℚ)).comp finiteProjection) ^ e *
    (φ.comp finiteProjection)

private theorem scalarIdeleCharacter_apply (e : ℕ) (φ : If →ₜ* ℂˣ) (x : I) :
    scalarIdeleCharacter e φ x = complexOfRealUnit (realProjection x) ^ e *
      positiveComplexUnit (IdeleAbsoluteValue.finite ℚ (finiteProjection x)) ^ e *
      φ (finiteProjection x) := by
  simp only [scalarIdeleCharacter, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
  rfl

@[simp] theorem scalarIdeleCharacter_realInclusion (e : ℕ) (φ : If →ₜ* ℂˣ) (t : ℝˣ) :
    scalarIdeleCharacter e φ (realInclusion t) = complexOfRealUnit t ^ e := by
  rw [scalarIdeleCharacter_apply, realProjection_realInclusion, finiteProjection_realInclusion]
  simp only [map_one, one_pow, mul_one]

private theorem scalarIdeleCharacter_pos_diagonal (e : ℕ) {φ : If →ₜ* ℂˣ}
    (hφ : ∀ a : ℚˣ, 0 < (a : ℚ) → φ (rationalFiniteDiagonal a) = 1)
    (a : ℚˣ) (ha : 0 < (a : ℚ)) : scalarIdeleCharacter e φ (diagonalUnits ℚ a) = 1 := by
  let x := diagonalUnits ℚ a
  let t := realProjection x
  let f := IdeleAbsoluteValue.finite ℚ (finiteProjection x)
  have h := IdeleAbsoluteValue.full_diagonalUnits ℚ a
  rw [full_eq_realAbs_mul_finite] at h
  have h' := congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) h
  change ((realAbs t : ℝ≥0) : ℝ) * ((f : ℝ≥0) : ℝ) = 1 at h'
  have htpos : 0 < (t : ℝ) := by
    change 0 < ((realProjection (diagonalUnits ℚ a)) : ℝ)
    rw [realProjection_diagonal]
    change 0 < ((a : ℚ) : ℝ)
    exact_mod_cast ha
  rw [realAbs_val, abs_of_pos htpos] at h'
  have hu : complexOfRealUnit t * positiveComplexUnit f = 1 := Units.ext (by
    change (((t : ℝ) : ℂ) * (((f : ℝ≥0) : ℝ) : ℂ)) = 1
    exact_mod_cast h')
  rw [scalarIdeleCharacter_apply, finiteProjection_diagonal, hφ a ha, mul_one, ← mul_pow]
  change (complexOfRealUnit t * positiveComplexUnit f) ^ e = 1
  rw [hu, one_pow]

private theorem scalarIdeleCharacter_norm (e : ℕ) (φ : If →ₜ* ℂˣ)
    (hφ : ∀ x : If, ‖(φ x : ℂ)‖ = 1) (x : I) :
    ‖(scalarIdeleCharacter e φ x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : ℝ≥0) : ℝ) ^ e := by
  rw [scalarIdeleCharacter_apply, full_eq_realAbs_mul_finite]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hφ, mul_one,
    norm_complexOfRealUnit, norm_positiveComplexUnit, NNReal.coe_mul, realAbs_val, mul_pow]

/-- A character of the square-one rational ideles trivial on principal signs
has a global Hecke character extension with the parity-normalized real component. -/
theorem exists_scalarHeckeCharacter (ε : rootsOfUnity 2 (Adeles ℚ) →ₜ* ℂˣ)
    (hε : ∀ (a : ℚˣ) (ha : a ^ 2 = 1),
      ε ⟨diagonalUnits ℚ a, by change (diagonalUnits ℚ a) ^ 2 = 1; rw [← map_pow, ha, map_one]⟩ = 1) :
    ∃ (e : ℕ) (χ : HeckeCharacter ℚ),
      e ≤ 1 ∧ ε negativeRealSign = (-1 : ℂˣ) ^ e ∧
      (∀ x : rootsOfUnity 2 (Adeles ℚ), χ.onIdeles x = ε x) ∧
      (∀ t : ℝˣ, χ.onIdeles (realInclusion t) = complexOfRealUnit t ^ e) ∧
      (∀ x : I, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : ℝ≥0) : ℝ) ^ e) := by
  let εf := ε.comp (mapSquareOne (finiteIdelesInclusion ℚ))
  obtain ⟨φ, hφ, hφsign, m, hm, hφord⟩ := exists_finiteCharacter εf
  have hφnorm (x : If) : ‖(φ x : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_rootsOfUnity' m (φ x)).mp (hφord x)) hm.ne'
  have hεsq : ε negativeRealSign ^ 2 = 1 := by
    rw [← map_pow, show negativeRealSign ^ 2 = 1 from Subtype.ext negativeRealSign.property, map_one]
  obtain ⟨e, he, heps⟩ : ∃ e : ℕ, e ≤ 1 ∧ ε negativeRealSign = (-1 : ℂˣ) ^ e := by
    rcases eq_one_or_eq_neg_one_of_square _ hεsq with h | h
    · exact ⟨0, Nat.zero_le _, h.trans (pow_zero _).symm⟩
    · exact ⟨1, le_rfl, h.trans (pow_one _).symm⟩
  have hinf (x : rootsOfUnity 2 ℝ) :
      ε (mapSquareOne realInclusion x) = complexOfRealUnit x ^ e := by
    rcases eq_one_or_eq_neg_one_of_square (x : ℝˣ) x.property with h | h
    · have h' : x = 1 := Subtype.ext h
      rw [h', map_one, map_one]
      change (1 : ℂˣ) = complexOfRealUnit (1 : ℝˣ) ^ e
      rw [map_one, one_pow]
    · have h' : x = (⟨-1, unitNegOne_sq ℝ⟩ : rootsOfUnity 2 ℝ) := Subtype.ext h
      rw [h']
      change ε negativeRealSign = complexOfRealUnit (-1) ^ e
      have hm1 : complexOfRealUnit (-1) = -1 := Units.map_neg_one Complex.ofRealHom
      rw [hm1, heps]
  let Φ := scalarIdeleCharacter e φ
  have hsign (x : rootsOfUnity 2 (Adeles ℚ)) : Φ x = ε x := by
    let a := mapSquareOne realProjection x
    let b := mapSquareOne finiteProjection x
    have hdecomp : (mapSquareOne realInclusion a) * (mapSquareOne (finiteIdelesInclusion ℚ) b) = x :=
      Subtype.ext (realInclusion_mul_finiteInclusion (x : I))
    have hb : IdeleAbsoluteValue.finite ℚ (b : If) = 1 :=
      Units.ext (IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral ℚ _
        (mem_integral_of_square_one b))
    change scalarIdeleCharacter e φ (x : I) = ε x
    rw [scalarIdeleCharacter_apply]
    change complexOfRealUnit a ^ e * positiveComplexUnit (IdeleAbsoluteValue.finite ℚ b) ^ e *
      φ b = ε x
    rw [hb, map_one, one_pow, mul_one, ← hinf, hφsign b]
    change ε (mapSquareOne realInclusion a) *
      ε (mapSquareOne (finiteIdelesInclusion ℚ) b) = ε x
    rw [← map_mul, hdecomp]
  have hp (a : ℚˣ) : Φ (diagonalUnits ℚ a) = 1 := by
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha
    · have hneg : Φ (diagonalUnits ℚ (-1)) = 1 :=
        (hsign ⟨diagonalUnits ℚ (-1), by
          change (diagonalUnits ℚ (-1)) ^ 2 = 1
          rw [← map_pow, unitNegOne_sq, map_one]⟩).trans (hε (-1) (unitNegOne_sq ℚ))
      have ha' : a = (-1 : ℚˣ) * (-a) := by simp
      conv_lhs => rw [ha', map_mul, map_mul, hneg,
        scalarIdeleCharacter_pos_diagonal e hφ (-a) (by simpa only [Units.val_neg] using neg_pos.mpr ha),
        mul_one]
    · exact scalarIdeleCharacter_pos_diagonal e hφ a ha
  let χ := HeckeCharacter.ofIdeleCharacter Φ hp
  exact ⟨e, χ, he, heps, hsign, scalarIdeleCharacter_realInclusion e φ,
    scalarIdeleCharacter_norm e φ hφnorm⟩

end Langlands.Global.RationalIdeleSign
