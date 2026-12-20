import Langlands.Covering.KazhdanPatterson.KPRankTwoEllipticPowerMultiplicity
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviClasses
import Langlands.Covering.KazhdanPatterson.KPRegularPowerDescent
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Mathlib.Algebra.Polynomial.SpecificDegree

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open JacquetLanglands GeneralLinear.Iwasawa Global
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped Classical

variable {F : Type} [Field F] {n : ℕ}
local notation "X" => RationalGL F 2
local notation "D" => ConjClasses (RationalGL F 2)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F

/-- Classes admitting a regular semisimple representative. -/
def IsRegularClass (c : D) : Prop := ∃ x : X, IsRegularSemisimple x ∧ ConjClasses.mk x = c

/-- The singular classes in a finite set of classes. -/
def singularClasses (L : Finset D) : Finset D := L.filter fun c => ¬ IsRegularClass c

theorem isRegularClass_mk (x : X) : IsRegularClass (ConjClasses.mk x) ↔ IsRegularSemisimple x := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  rw [← hg]
  simpa only [inv_inv] using (BaseChange.isRegularSemisimple_conj_iff g⁻¹ y).mpr hy

theorem isRegularClass_split (s : RegularSplitPair F) : IsRegularClass (splitPairClass s) := by
  apply (isRegularClass_mk (δ s.val)).mpr
  simpa only [pow_one] using (regular_splitPower_iff 1 s).mpr (by simpa only [pow_one] using s.property)

private theorem diagonalize_of_not_elliptic {x : X} (hx : IsRegularSemisimple x)
    (he : ¬ IsRegularElliptic x) :
    ∃ (g : X) (a : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits a * g := by
  have hd : x.val.charpoly.natDegree = 2 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hs : x.val.charpoly.Splits := by
    by_contra h
    refine he ⟨hx,Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
    · rw [hd]; decide
    · exact fun _ hr => h (Polynomial.Splits.of_natDegree_eq_two hd hr)
  obtain ⟨g,a,hg,_⟩ := Jacquet.exists_conj_diagonal_of_splits x x.val.charpoly
    (Matrix.charpoly_monic _).ne_zero hs (Polynomial.nodup_roots hx) (Matrix.aeval_self_charpoly _)
  exact ⟨g⁻¹,a,by rw [← hg]; group⟩

theorem regular_elliptic_of_not_split (x : X) (hx : IsRegularSemisimple x)
    (hs : ConjClasses.mk x ∉ Set.range splitPairClass) : IsRegularElliptic x := by
  by_contra he
  obtain ⟨g,a,hg⟩ := diagonalize_of_not_elliptic hx he
  have hi : Function.Injective a := (kp_isRegularSemisimple_diagonalUnits_iff a).mp
    ((BaseChange.isRegularSemisimple_conj_iff g _).mp (hg ▸ hx))
  apply hs
  refine ⟨⟨a,hi⟩,ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹,?_⟩)⟩
  change g⁻¹ * δ a * (g⁻¹)⁻¹ = x
  rw [inv_inv,show δ a = diagonalUnits a from Units.ext rfl]
  exact hg.symm

/-- A regular power is either elliptic or comes from a regular split root. -/
theorem regularPower_cases (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    IsRegularElliptic (x ^ n) ∨ ∃ s : RegularSplitPair F,
      splitPairClass s = ConjClasses.mk x ∧ Function.Injective (s.val ^ n) := by
  by_cases he : IsRegularElliptic (x ^ n)
  · exact Or.inl he
  obtain ⟨g,a,hg⟩ := diagonalize_of_not_elliptic hx he
  obtain ⟨d,hd,hi⟩ := rankTwo_split_of_regular_power x n hx g a hg
  have hin : Function.Injective d := fun i j h => hi (show d i ^ n = d j ^ n by rw [h])
  refine Or.inr ⟨⟨d,hin⟩,ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹,?_⟩),hi⟩
  change g⁻¹ * δ d * (g⁻¹)⁻¹ = x
  rw [inv_inv,show δ d = diagonalUnits d from Units.ext rfl]
  exact hd.symm

theorem ordinaryRemainder_iff (c : D) :
    (c ∉ Set.range splitPairClass ∧ ¬ IsRegularEllipticPower n (kpTraceClassPower n c)) ↔
      c ∉ Set.range splitPairClass ∧ ¬ IsRegularClass (kpTraceClassPower n c) := by
  obtain ⟨x,rfl⟩ := ConjClasses.exists_rep c
  rw [isRegularEllipticPower_iff]
  refine and_congr_right fun hs => not_congr ⟨fun he => (isRegularClass_mk (x ^ n)).mpr he.1,fun hr => ?_⟩
  rcases regularPower_cases x ((isRegularClass_mk (x ^ n)).mp hr) with h | ⟨s,h,_⟩
  · exact h
  · exact (hs ⟨s,h⟩).elim

theorem regularPower_mem (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    IsRegularSplitPower n (ConjClasses.mk (x ^ n)) ∨
      IsRegularEllipticPower n (ConjClasses.mk (x ^ n)) := by
  rcases regularPower_cases x hx with he | ⟨s,hs,hi⟩
  · exact Or.inr ⟨x,he,rfl⟩
  · exact Or.inl ⟨s,hi,congrArg (kpTraceClassPower n) hs⟩

open GeneralLinear (scalar)
open BaseChange NumberField IsDedekindDomain Filter Global.AdelicFunctoriality KTheory
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable [NumberField F] [NeZero n] {hζ : (primitiveRoots n F).Nonempty}
  (C : KPTraceCoverData hζ 2 0)
local notation "p" => kpNumberFieldAdelicProjection C.datum
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- For twist zero in rank two the central scalar exponent is one. Good regular
rational elements are therefore powers for every cover degree. -/
theorem exists_pow_of_good_regular (g : X) (hg : IsRegularSemisimple g)
    (hγ : IsGoodCoverElement p (C.rationalLift g)) : ∃ x : X, x ^ n = g := by
  apply exists_gl_pow_of_regular_eventually_pow hζ g hg
  apply Eventually.of_forall
  intro v
  obtain ⟨a,x,ha,hx⟩ := WeilHilbertSymbol.exists_local_power_of_good hζ 0 C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff v kpGoodRegularSupport (by decide) (C.rationalLift g) hγ hg (hρ g)
  rw [mem_kpTraceCentralScalars, show ((2 : ℕ) : ℤ) - 1 + 2 * ((2 : ℕ) : ℤ) * 0 = 1 by norm_num, zpow_one] at ha
  obtain ⟨b,hb⟩ := ha
  let f := (finitePlaceCompletionRingEquiv v).toRingHom
  refine ⟨Matrix.GeneralLinearGroup.map f (scalar b * x), ?_⟩
  have he : Matrix.GeneralLinearGroup.map f
      (baseChange F (HeightOneSpectrum.adicAbv F v).Completion 2 g) =
      baseChange F (v.adicCompletion F) 2 g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.map_apply, baseChange_apply_apply, baseChange_apply_apply]
    change finitePlaceCompletionRingEquiv v
      (algebraMap F (HeightOneSpectrum.adicAbv F v).Completion (g.val i j)) = _
    rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
    rfl
  have hc : Commute (scalar b) x := Matrix.GeneralLinearGroup.scalar_commute b x
  rw [← he, ← map_pow, hc.mul_pow, ← map_pow, hb, hx]

/-- Every regular class in the covering remainder has a bad rational lift. -/
theorem not_good_of_coverRemainder (y : X) (hy : IsRegularSemisimple y)
    (hs : ¬ IsRegularSplitPower n (ConjClasses.mk y))
    (he : ¬ IsRegularEllipticPower n (ConjClasses.mk y)) :
    ¬ IsGoodCoverElement p (C.rationalLift y) := by
  intro h
  obtain ⟨x,rfl⟩ := exists_pow_of_good_regular C y hy h
  exact (regularPower_mem x hy).elim hs he

end Langlands.KazhdanPatterson.RankTwoMoments
