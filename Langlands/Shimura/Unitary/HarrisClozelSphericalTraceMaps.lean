import Langlands.Shimura.Unitary.HarrisClozelStandardMatching
import Langlands.Shimura.Unitary.HarrisClozelSpectrumDescent

/-! # Spherical comparison maps from local matching at regular norms -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary

section Matching
open Langlands.Global.AdelicGroupPoints
open scoped TensorProduct

/-- At an unramified chart for `D`, every spherical test and its transfer match
on the regular norms in `IsMatchingAt`. Both local levels have volume one. -/
def HasSphericalTestMatching
  {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
  [Algebra E (Adeles K)] [IsScalarTower E K (Adeles K)] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (mG : Measure (PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr (rationalPrimePlace p))))
    (mU : Measure (UnitaryPoints p D)) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mU.IsMulRightInvariant],
    IsUnramifiedAt (rationalPrimePlace p) K → ∀ B : UnitarySphericalBaseChange c,
    mG (divisionRationalChartLevel D c : Set _) = 1 → mU (unitaryLevel c : Set _) = 1 →
    ∀ φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p),
    IsMatchingAt D (.inr (rationalPrimePlace p)) mG mU (sphericalDivisionFunction D p c φ)
      (complexHeckeFunction (B.hom φ))

end Matching

section Tests
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {p r : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
local notation "U" => UnitaryPoints p D
variable [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Gv" => PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr P)

/-- Vary the standard operator at one completion, taking units at all others. -/
theorem isMatchingAt_standard_of_matching {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E P)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (w : W) (i : Fin (r + 2))
    (hφ : ∀ u : W, φ u.1 = splitStandard (c.charts u) (if u = w then i else 0))
    (mG : Measure Gv) (mU : Measure U) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hm : HasSphericalTestMatching D) (hunr : IsUnramifiedAt P F)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1) :
    IsMatchingAt D (.inr P) mG mU (divisionPrimeProduct D P σ φ) (unitaryStandardTest c B w i) := by
  have he : divisionPrimeProduct D P σ φ = sphericalDivisionFunction D p c (completionStandard w i) :=
    funext (divisionPrimeProduct_eq_standard D c σ φ w i hφ)
  rw [he]
  exact hm p c mG mU hunr B hG hU _

variable (mU : Measure (UnitaryPoints p D)) [mU.IsHaarMeasure]

/-- Local spherical matching with a separate Hecke test at every CM completion. -/
theorem isMatchingAt_tuple_of_matching {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E P)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (a : CompletionTests F r p) (mD : ∀ w : W, Measure (PlaceGroupPoints F Gd (.inr w.1)))
    [∀ w, (mD w).IsHaarMeasure]
    (hD : ∀ w : W, mD w (integralOpenSubgroup A w.1 r (c.charts w) : Set _) = 1)
    (hφ : ∀ w : W, φ w.1 = fun x => splitTupleCorner (c.charts w) (mD w) (a w) x)
    (mG : Measure Gv) [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hm : HasSphericalTestMatching D) (hunr : IsUnramifiedAt P F)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1) :
    IsMatchingAt D (.inr P) mG mU (divisionPrimeProduct D P σ φ)
      (fun x => unitaryTupleCorner c B mU a x) := by
  have he : divisionPrimeProduct D P σ φ = sphericalDivisionFunction D p c (completionProduct a) := by
    funext y
    rw [divisionPrimeProduct_eq]
    let g := divisionRationalChartUnits D c y
    change _ = ((∏ u : W, (a u).1 (completionProjection u g : CompletionCoset u r) : ℚ) : ℂ)
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    change _ = complexHeckeFunction (a w) (completionProjection w (divisionRationalChartUnits D c y))
    rw [completionProjection_division, hφ w]
    exact splitTupleCorner_apply _ _ (hD w) _ _
  rw [he, funext (unitaryTupleCorner_apply c B mU hU a)]
  exact hm p c mG mU hunr B hG hU _

end Tests

section Prime
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)} {q : Global.FinitePlace ℚ}
  (c : UnramifiedChart D.toSecondKindInvolution q (r + 1))
  (J : ∀ w : FinitePlacesAbove F q,
    OpenSubgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)))
  (hJ : ∀ w, IsCompact (J w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1))))
  (K : OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))
  (hK : IsCompact (K : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))))
  (mD : ∀ w : FinitePlacesAbove F q,
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)))
  [∀ w, (mD w).IsHaarMeasure]
  (mU : Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))) [mU.IsHaarMeasure]

local notation "W" => FinitePlacesAbove F q
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Gv" => PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr q)
local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

/-- Matching for tuples supplies the comparison field of the prime corner maps. -/
theorem nonempty_primeCornerMaps_of_matching (hm : HasSphericalTestMatching D)
    (hBC : UnitarySphericalBaseChangeExistence) (hu : IsUnramifiedAt q F)
    (hs : ∀ w : W, J w = integralOpenSubgroup A w.1 r (c.charts w))
    (hk : K.toSubgroup = unitaryLevel c)
    (hd : ∀ w : W, mD w (J w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1))) = 1)
    (hv : mU (K : Set U) = 1) :
    Nonempty (PrimeCornerMaps c J hJ K hK mD mU) := by
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  have hK' : K = unitaryLevelOpenSubgroup c := SetLike.ext fun x =>
    show x ∈ K.toSubgroup ↔ x ∈ unitaryLevel c by rw [hk]
  have hJ' := funext hs
  subst K J
  obtain ⟨B⟩ := hBC E F A (r + 1) D p c hu
  refine ⟨⟨fun w => ((splitTupleCorner (c.charts w) (mD w)).toMonoidHom.comp
    (Pi.evalMonoidHom _ w)), unitaryTupleCorner c B mU, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun w a => splitTupleCorner_inv (c.charts w) (mD w) (a w)
  · exact unitaryTupleCorner_inv c B mU hu
  · intro χ χ' he
    have he' : tupleCharacter (fun w => splitCharacter (c.charts w) (mD w) (χ w)) =
        tupleCharacter (fun w => splitCharacter (c.charts w) (mD w) (χ' w)) :=
      MonoidHom.ext he
    funext w
    exact splitCharacter_injective (c.charts w) (mD w) (congrFun (tupleCharacter_injective F r p he') w)
  · intro m σ φ a hφ mG _ _ _ hG
    exact isMatchingAt_tuple_of_matching c B mU σ φ a mD hd hφ mG hm hu hG hv
  · intro V τ hτ hirr Y ρ hρ π ψ χ hψ hχ he hU hD hπ
    exact isUnramifiedBaseChange_of_tuple_eq c B τ hτ.1 mU ρ hρ mD π ψ χ hψ hχ
      (MonoidHom.ext he) hu hirr hτ hU hD hπ

end Prime

section Spectrum
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula
open AdelicGroupPoints
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable {t : Finset (Global.FinitePlace ℚ)}
  {J : ∀ w : Global.FinitePlace F,
    OpenSubgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  {hJ : ∀ w, IsCompact (J w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)))}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mD : ∀ w : Global.FinitePlace F,
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  [∀ w, (mD w).IsHaarMeasure]
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "Q" => AwayPlaces ℚ t
local notation "S" => numberFieldExceptionalPreimage (L := F) t
local notation "W" => AwayPlaces F S

variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {μinf : Measure (InfiniteAdelicGroupPoints F (divisionGroup (E := F) (A := A)))}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (B : TraceSpectrum hG J hJ mD μinf (numberFieldExceptionalPreimage (L := F) t))
  (R : TraceSpectrum hG₀ K hK mU νinf t)

include B R in
/-- Choose the maps at every good prime for each chart defining the prescribed orders. -/
theorem nonempty_traceChartMaps_of_matching (hm : HasSphericalTestMatching D)
    (hBC : UnitarySphericalBaseChangeExistence) (hg : ∀ q : Q, IsDivisionGoodPlace D q.1)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
    (hu : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (hk : ∀ q : Q, (K q.1).toSubgroup = unitaryGoodLevels D (.inr q.1)) :
    Nonempty (TraceChartMaps D t J hJ K hK mD mU) := by
  refine ⟨hg, fun q c => Classical.choice ?_⟩
  refine nonempty_primeCornerMaps_of_matching _ _ _ _ _ _ _ hm hBC (hg q).1 ?_ ?_ ?_ (R.vol q.1 q.2)
  · intro w
    have he := (hj (primeBlockEquiv F t ⟨q, w⟩)).trans
      (IsTraceChart.splitLevel_eq D c.1 c.2 hu q.2 w).symm
    exact SetLike.ext fun x => SetLike.ext_iff.mp he x
  · exact (hk q).trans c.2.unitary.symm
  · exact fun w => B.vol w.1 (primeBlockEquiv F t ⟨q, w⟩).2

end Spectrum

end Langlands.Shimura.HarrisClozel
