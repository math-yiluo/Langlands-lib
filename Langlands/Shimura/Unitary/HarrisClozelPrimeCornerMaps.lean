import Langlands.Shimura.Unitary.HarrisClozelTupleMatching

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

/-- The rational spherical tests over a rational finite place, with one
independent coordinate for each completion. -/
abbrev PrimeTests (F : Type) [Field F] [NumberField F] (r : ℕ) (q : Global.FinitePlace ℚ) :=
  ∀ w : FinitePlacesAbove F q,
    LevelHeckeAlgebra ℚ (sphericalSubgroup (CompletionPadic.padicField (K := F) w.1) r)

/-- Simultaneous inversion at the completions. -/
def invertPrimeTests {F : Type} [Field F] [NumberField F] {r : ℕ} {q : Global.FinitePlace ℚ}
    (a : PrimeTests F r q) : PrimeTests F r q :=
  fun w => invertSpherical (CompletionPadic.padicField w.1) (a w)

section Split
variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {w : Global.FinitePlace F} {r : ℕ}
  (s : CompletedAlgebra F A w ≃ₐ[FiniteCompletion F w]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w))
  (m : Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))) [m.IsHaarMeasure]

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)
local notation "P" => CompletionPadic.padicField w
local notation "e" => matrixMulEquiv A w r s
local notation "J" => integralOpenSubgroup A w r s
local notation "hc" => isCompact_integralOpenSubgroup A w r s
local notation "C" => HeckeAlgebra.Corner m J hc
local notation "H" => LevelHeckeAlgebra ℚ (sphericalSubgroup P r)

theorem splitTupleCorner_inv (a : H) :
    splitTupleCorner s m (invertSpherical P a) = star (splitTupleCorner s m a) := by
  let _ := (P).canonicalGeneralLinearTopology (r + 1)
  let _ := (P).canonicalGeneralLinearTopologicalGroup (r + 1)
  let M : CompactOpenLevel _ := ⟨sphericalOpenSubgroup P r, sphericalOpenSubgroup_isCompact P r⟩
  change rationalCorner J hc m (levelPullback e (mem_integralOpenSubgroup_iff A w r s)
    (heckeInversion ℚ M a)) = _
  exact (congrArg (rationalCorner J hc m) (levelPullback_inv e ⟨J, hc⟩ M
    (mem_integralOpenSubgroup_iff A w r s) a)).trans (rationalCorner_inv J hc m _)

end Split

section Unitary
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {p r : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
  (mU : Measure (UnitaryPoints p D)) [mU.IsHaarMeasure]

local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
local notation "U" => UnitaryPoints p D
local notation "CU" => HeckeAlgebra.Corner mU (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c)

theorem unitaryTupleCorner_inv (hp : IsUnramifiedAt P F) (a : CompletionTests F r p) :
    unitaryTupleCorner c B mU (invertCompletionTests a) = star (unitaryTupleCorner c B mU a) := by
  change rationalCorner (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) mU
    (B.hom (completionProduct (invertCompletionTests a))) = _
  rw [completionProduct_inv, transfer_inversion c hp B]
  exact rationalCorner_inv _ _ mU _
end Unitary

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
local notation "M" => PrimeTests F r q
local notation "CD[" w "]" => HeckeAlgebra.Corner (mD w) (J w) (hJ w)
local notation "CU" => HeckeAlgebra.Corner mU K hK
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

/-- Matched maps of the same monoid of tests into the corners for the fixed levels.
The separation property compares division characters, and the base change property
compares a unitary character with a tuple of division characters. -/
structure PrimeCornerMaps where
  upper : ∀ w : W, M →* CD[w]
  lower : M →* CU
  upper_inv : ∀ (w : W) (a : M), upper w (invertPrimeTests a) = star (upper w a)
  lower_inv : ∀ a : M, lower (invertPrimeTests a) = star (lower a)
  separate : ∀ χ χ' : ∀ w : W, CD[w] →ₐ[ℂ] ℂ,
    (∀ a : M, (∏ w, χ w (upper w a)) = ∏ w, χ' w (upper w a)) → χ = χ'
  matching : ∀ {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E q)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (a : M) (_hφ : ∀ w : W, φ w.1 = fun x => upper w a x)
    (mG : Measure Gv) [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [mU.IsMulRightInvariant],
    mG (divisionRationalChartLevel D c : Set Gv) = 1 →
    IsMatchingAt D (.inr q) mG mU (divisionPrimeProduct D q σ φ) (fun x => lower a x)
  baseChange : ∀ {V : ModuleCat.{0} ℂ} (τ : Representation ℂ U V) (hτ : IsAdmissible τ)
    (_ : τ.IsIrreducible) {Y : W → ModuleCat.{0} ℂ}
    (ρ : ∀ w : W, Representation ℂ (PlaceGroupPoints F Gd (.inr w.1)) (Y w))
    (hρ : ∀ w, IsSmooth (ρ w)) (π : ∀ w : W, LocalRealization F (r + 1) w.1)
    (ψ : CU →ₐ[ℂ] ℂ) (χ : ∀ w : W, CD[w] →ₐ[ℂ] ℂ),
    (∀ (f : CU) (x : fixedVectors τ K.toSubgroup),
      cornerAction mU τ hτ.1 K hK f x = ψ f • x) →
    (∀ (w : W) (f : CD[w]) (x : fixedVectors (ρ w) (J w).toSubgroup),
      cornerAction (mD w) (ρ w) (hρ w) (J w) (hJ w) f x = χ w f • x) →
    (∀ a : M, ψ (lower a) = ∏ w, χ w (upper w a)) →
    fixedVectors τ K.toSubgroup ≠ ⊥ →
    (∀ w : W, fixedVectors (ρ w) (J w).toSubgroup ≠ ⊥) →
    (∀ w : W, IsSplitLocalTransfer (A := A) w.1
      (ModuleCat.of ℂ (π w).Space) (π w).representation (Y w) (ρ w)) →
    IsUnramifiedBaseChange c τ π

theorem nonempty_primeCornerMaps (hFL : UnitarySphericalFundamentalLemma)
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
    exact isMatchingAt_tuple c B mU σ φ a mD hd hφ mG hFL hu hG hv
  · intro V τ hτ hirr Y ρ hρ π ψ χ hψ hχ he hU hD hπ
    exact isUnramifiedBaseChange_of_tuple_eq c B τ hτ.1 mU ρ hρ mD π ψ χ hψ hχ
      (MonoidHom.ext he) hu hirr hτ hU hD hπ

end Langlands.Shimura.HarrisClozel
