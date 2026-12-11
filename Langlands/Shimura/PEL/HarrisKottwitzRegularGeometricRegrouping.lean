import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicRegrouping
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricIndex
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricTermInvariance
import Langlands.Shimura.PEL.HarrisKottwitzRegularSliceCovolume
import Langlands.Shimura.PEL.HarrisKottwitzRationalClassChange
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNonregularVanishing

/-! # Regrouping the geometric sum on regular support -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] finiteAdelicBorel

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "Gℚ" => (s).similitudes
local notation "Gℝ" => (s).Points ℝ
local notation "Gf" => (s).FiniteAdelicPoints
local notation "H" => QuotientPoints s
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "τ" x:max => (s).similitudeCentralizerInvolution x
local notation "Index" => Σ a : RegularRationalStableClass D, RegularAdelicClass D a

/-- The summand of the regular geometric expansion for an ordinary adelic
class, counted with the number of rational classes that it contains. -/
def regularGeometricFiberTerm {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    {M : RegularStableCentralizerMeasures D a p} {μH : Measure H} {γ : Gℚ}
    (m : RegularGeometricOrbitalData D M μH γ) (fInf : Gℝ → ℂ) (φ : Gf → ℂ) : ℂ :=
  (Nat.card (D.RationalClassesAtRealAndFinite (atReal γ) (atFinite γ)) : ℂ) *
    m.measures.term (orbitTest s fInf φ γ)

variable [IsScalarTower ℚ K A]

/-- For regular finite support the geometric sum regroups by rational stable
class and ordinary adelic class. In each contributing fiber, the finite
representative list enumerates the rational conjugacy classes exactly once. -/
theorem GeometricSide.value_eq_finsum_regularGeometricFiberTerm
    (hD : D.IsDivision) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q))
    {μH : Measure H} [μH.IsHaarMeasure] [μH.IsMulRightInvariant] {fInf : Gℝ → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s μH fInf φ) (hsupport : HasRegularFiniteSupportAt D q cq w φ)
    {M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p}
    (r : ∀ i : Index, RegularAdelicLift D i.1 i.2)
    (m : ∀ i : Index, RegularGeometricOrbitalData D (M i.1) μH (r i).val) :
    (Function.support (fun i : Index => regularGeometricFiberTerm D (m i) fInf φ)).Finite ∧
      S.value = ∑ᶠ i : Index, regularGeometricFiberTerm D (m i) fInf φ := by
  classical
  let R : Finset (Fin S.count) := Finset.univ.filter (fun j => IsRegularRational D (S.rep j))
  let hreg (j : R) : IsRegularRational D (S.rep j.val) := (Finset.mem_filter.mp j.property).2
  let idx (j : R) : Index := regularGeometricIndex D (S.rep j.val) (hreg j)
  let v (i : Index) : ℂ := (m i).measures.term (orbitTest s fInf φ (r i).val)
  let B : Finset Index := Finset.univ.image idx
  have localClasses (j : R) (i : Index) :
      idx j = i ↔ IsConj (atReal (S.rep j.val)) (atReal (r i).val) ∧
        IsConj (atFinite (S.rep j.val)) (atFinite (r i).val) :=
    regularGeometricIndex_eq_iff D (S.rep j.val) (hreg j) i (r i)
  have cover (i : Index) (hi : v i ≠ 0) {γ : Gℚ}
      (hr : IsConj (atReal γ) (atReal (r i).val))
      (hf : IsConj (atFinite γ) (atFinite (r i).val)) :
      ∃ j : R, IsConj (S.rep j.val) γ := by
    have horbit : ∃ z : H, orbitTest s fInf φ (r i).val
        (z⁻¹ * rationalPoint s (r i).val * z) ≠ 0 := by
      by_contra! h
      apply hi
      have hzero := orbitalIntegral_eq_zero_of_forall (rationalPoint s (r i).val)
        (orbitTest s fInf φ (r i).val) h (m i).measures.orbital
      exact mul_eq_zero_of_right _ hzero
    obtain ⟨j, hj⟩ := S.covers γ
      (exists_ne_zero_orbitTest_of_real_finite_conj D fInf φ hr.symm hf.symm horbit)
    have hgeo : (s).IsGeometricallyConjugate i.1.representative.val (S.rep j) :=
      (r i).property.1.trans
        (D.isGeometricallyConjugate_of_isConj_diagonalPoints ℝ
          (((atReal).map_isConj hj).trans hr)).symm
    have hjreg := isRegularRational_of_geometricConjugacy D hD hgeo i.1.representative.property
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjreg⟩⟩, hj⟩
  have repTerm (j : R) : S.term j.val = v (idx j) := by
    obtain ⟨hr, hf⟩ := (localClasses j (idx j)).mp rfl
    have hgeo : (s).IsGeometricallyConjugate (idx j).1.representative.val (S.rep j.val) :=
      (r (idx j)).property.1.trans (D.isGeometricallyConjugate_of_isConj_diagonalPoints ℝ hr).symm
    let m' := regularGeometricOrbitalData_of_stableClass D hD (M (idx j).1) hgeo μH
    exact (S.term_eq_of_rational_conj D j.val (IsConj.refl _) m'.measures).trans
      (m'.term_eq_of_real_finite_conj D hD (m (idx j)) hr hf fInf φ)
  have cardFiber (i : Index) (hi : v i ≠ 0) :
      (Finset.univ.filter (fun j : R => idx j = i)).card =
        Nat.card (D.RationalClassesAtRealAndFinite (atReal (r i).val) (atFinite (r i).val)) := by
    let F := Finset.univ.filter (fun j : R => idx j = i)
    let e (j : F) : D.RationalClassesAtRealAndFinite (atReal (r i).val) (atFinite (r i).val) :=
      Quotient.mk _ ⟨S.rep j.val.val, (localClasses j.val i).mp (Finset.mem_filter.mp j.property).2⟩
    have hinj : Function.Injective e := by
      intro j k hjk
      apply Subtype.ext
      apply Subtype.ext
      exact S.distinct j.val.val k.val.val (Quotient.exact hjk)
    have hsurj : Function.Surjective e := by
      intro x
      induction x using Quotient.inductionOn with
      | h x =>
        obtain ⟨j, hj⟩ := cover i hi x.property.1 x.property.2
        have hidx : idx j = i := (localClasses j i).mpr
          ⟨((atReal).map_isConj hj).trans x.property.1,
            ((atFinite).map_isConj hj).trans x.property.2⟩
        exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩, Quotient.sound hj⟩
    exact (Nat.card_eq_finsetCard F).symm.trans
      (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩))
  have hs : Function.support (fun i : Index => regularGeometricFiberTerm D (m i) fInf φ)
      ⊆ (B : Set Index) := by
    intro i hi
    have hn : v i ≠ 0 := right_ne_zero_of_mul hi
    obtain ⟨j, hj⟩ := cover i hn (IsConj.refl _) (IsConj.refl _)
    have hidx : idx j = i := (localClasses j i).mpr ⟨(atReal).map_isConj hj, (atFinite).map_isConj hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hidx⟩
  refine ⟨B.finite_toSet.subset hs, ?_⟩
  calc
    S.value = ∑ j : R, v (idx j) := by
      rw [GeometricSide.value_eq_sum_regular D cq w S hsupport]
      change (∑ j ∈ R, S.term j) = _
      rw [← Finset.sum_attach R (S.term)]
      exact Finset.sum_congr rfl fun j _ => repTerm j
    _ = ∑ i ∈ B, ∑ j ∈ Finset.univ with idx j = i, v i :=
      (Finset.sum_fiberwise_of_maps_to' (fun j _ => Finset.mem_image_of_mem idx (Finset.mem_univ j)) v).symm
    _ = ∑ i ∈ B, regularGeometricFiberTerm D (m i) fInf φ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      change _ * v i = _ * v i
      by_cases hi : v i = 0
      · simp only [hi, mul_zero]
      · rw [cardFiber i hi]
    _ = ∑ᶠ i : Index, regularGeometricFiberTerm D (m i) fInf φ :=
      (finsum_eq_sum_of_support_subset _ hs).symm

/-- The regular geometric side follows once the rational fiber cardinal is
identified with the relative Hasse multiplicity at a stable reference. -/
theorem harrisKottwitzRegularGeometricSide_of_card
    (hcard : D.IsDivision → ∀ {γ η : Gℚ}, IsRegularRational D γ →
      (s).IsGeometricallyConjugate γ η →
      Nat.card (D.RationalClassesAtRealAndFinite (atReal γ) (atFinite γ)) =
        relativeHasseMultiplicity D η) :
    HarrisKottwitzRegularGeometricSideStatement D := by
  intro hD p _ U μ₁ _ μH fInf φ S q _ cq w hμ hsupport
  let : μH.IsHaarMeasure := hμ.isHaarMeasure
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  refine ⟨⟨fun i => (D.nonempty_regularAdelicLift hD i.1 i.2).some⟩, ?_⟩
  intro M
  refine ⟨?_, ?_⟩
  · intro a ha
    let : IsSimpleRing A := D.simple
    let : (M a).real.IsHaarMeasure := (M a).realHaar
    let : (M a).finite.product.IsHaarMeasure := (M a).finite.haar
    exact sliceCovolume_eq_real_mul_finite_of_compatible (τ (M a).reference)
      (M a).real (M a).finite.product (M a).rational ((M a).finiteQuotient ha) (M a).rationalCompatible
  · intro r
    refine ⟨⟨fun i => regularGeometricOrbitalData_of_stableClass D hD (M i.1)
      (r i).property.1 μH⟩, ?_⟩
    intro m
    refine ⟨fun i => (m i).covolume_eq_reference D, ?_⟩
    have ht (i : Index) : regularGeometricFiberTerm D (m i) fInf φ =
        (relativeHasseMultiplicity D (M i.1).reference : ℂ) *
          (m i).measures.term (orbitTest s fInf φ (r i).val) := by
      have hreg := isRegularRational_of_geometricConjugacy D hD (r i).property.1
        i.1.representative.property
      unfold regularGeometricFiberTerm
      rw [hcard hD hreg ((r i).property.1.symm.trans (M i.1).sameClass)]
    simpa only [ht] using
      S.value_eq_finsum_regularGeometricFiberTerm D hD cq w hsupport r m

end Langlands.Shimura.KottwitzGlobal
