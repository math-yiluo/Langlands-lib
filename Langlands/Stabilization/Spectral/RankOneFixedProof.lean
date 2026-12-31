import Langlands.Stabilization.Spectral.RankOneFixed
import Langlands.Stabilization.Spectral.FixedSeparationProof
import Langlands.Stabilization.Spectral.UniformSeparationProof
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.GroupScheme.Rational.FullParabolicLevi
import Langlands.GroupScheme.Rational.MaximalLeviDynamicReduction
import Langlands.GroupScheme.Rational.RankOneParabolicConjugacy
import Langlands.GroupScheme.Rational.ParabolicRootPresentationAmbientTransport
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.MinimalParabolicCompatibleRefinement
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Rational.GeneralLinearGenericCentralizer
import Langlands.GroupScheme.Rational.GeneralLinearSimpleRootsProof

/-! # Compact proper Levi quotients in relative rank one -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

namespace RankOneFixed

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}

private theorem minimal (R : ProperFamily D B κ) (h : HasOneSimpleRoot F G) (l : κ) :
    IsMinimalParabolicSubgroup (R.P l).p := by
  let X := R.P l
  have hp := X.r.isCompatible.parabolic
  have hne : SubgroupFunctor.range X.p ≠ ⊤ := by
    intro he
    have : IsIso X.p := isIso_of_full_range X.p (Over.mono_of_mono_left _) he
    have : IsIso X.l := X.r.isCompatible.levi.isIso_of_isIso_parabolic (p := X.p) D.hG
    apply R.proper l
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, DFunLike.congr_fun (rational_naturality F (R.M l) (X.l ≫ X.p)) x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, map_rational_inv_of_isIso (p := X.l ≫ X.p) x⟩
  obtain ⟨T, i, ν, α, hi, hν, hα⟩ := h
  obtain ⟨g, hg⟩ := exists_range_eq_comap_standardParabolic_empty_of_rankOne D.hG i hi ν
    hν α hα X.p hp hne
  have hm : IsMinimalParabolicFunctor (SubgroupFunctor.range X.p) := by
    rw [hg, (standardParabolicEndpoints F G D.hG T i hi ν hν).1]
    exact (genericMinimalParabolic F G D.hG T i hi ν hν).comap_ambientIso (G.innerIso g).symm
  exact ⟨hp, fun Q j hj => hm.2 _ ⟨Q, j, hj, rfl⟩⟩

private theorem compact (R : ProperFamily D B κ) (h : HasOneSimpleRoot F G) (l : κ) :
    CompactSpace (CanonicalQuotient F (R.M l)) := by
  let X := R.P l
  have hr := X.r.isCompatible
  obtain ⟨ζ, _, hP, _⟩ := hr.realization
  have hm := hr.levi.isMaximalSplitTorus_splitComponent_of_dynamicMinimalParabolic D.hG
    (minimal R h l) (CommGroupScheme.groupHom ζ ≫ X.r.data.i)
    ⟨Over.mono_of_mono_left _, hP⟩ hr.splitComponent
  have hc : IsClosedSubgroup (X.l ≫ X.p) :=
    hr.levi.isClosedSubgroup.comp hr.parabolic.isClosedSubgroup
  have hmax : IsMaximalSplitTorus X.a := IsMaximalSplitTorus.of_comp hc hm
  have hM := hr.levi.isConnectedReductive
  have cover : HasCompactNormOneRationalCover (R.M l) :=
    AdelicSiegelFactors.centralSplitCompactQuotient F (R.M l) hM X.A X.a hmax hr.splitComponent.1.2
  let := cover.compactSpace
  exact (canonicalNormOneQuotientHomeomorph F (R.M l) hM).compactSpace

private theorem separate [MeasurableSpace A] [BorelSpace A] (R : ProperFamily D B κ)
    (h : HasOneSimpleRoot F G) (a : ProperInputs.{w}) [m : Fintype κ]
    [n : ∀ l, Fintype (RegularClass (R.levi l))] : SeparatesAtEveryLabel.{u,w,z} R a := by
  obtain ⟨_, m', n', hs⟩ := fixedSeparation.{u,w,z} R
  have em : m' = m := Subsingleton.elim _ _
  have en : n' = n := Subsingleton.elim _ _
  subst m' n'
  apply hs
  intro l
  let := compact R h l
  exact canonicalDiscreteTraceClass_of_compact

open Langlands.GroupScheme.GeneralLinear in
private theorem glTwo (F : Type) [Field F] [NumberField F] :
    HasOneSimpleRoot F (Pinned.group F 2) := by
  let ν := (cocharacterCoordEquiv (Fin 2) F).symm (fun i => -(i.val : ℤ))
  have ha : StrictAnti (cocharacterCoordEquiv (Fin 2) F ν) := by
    unfold ν
    rw [(cocharacterCoordEquiv (Fin 2) F).apply_symm_apply]
    intro i j hij
    exact neg_lt_neg (Int.ofNat_lt.mpr hij)
  refine ⟨_, diagonalTorus (Fin 2) (CommRingCat.of F), ν, simpleRootCharacter (N := 2) F 0,
    isMaximalSplitTorus_diagonalTorus F, (isGenericCocharacter_diagonalTorus_iff F ν).mpr
      ha.injective, ?_⟩
  rw [simpleRelativeRoots_diagonalTorus F ν ha]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = 0 := by omega
    rw [hi]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨0, rfl⟩

end RankOneFixed

open RankOneFixed in
/-- Apply the fixed-label theorem to every proper family, then to the two
families obtained from the common source construction for GL₂. -/
theorem rankOneFixed : RankOneFixedStatement.{u,w,z} := by
  constructor
  · intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R h
    obtain ⟨a, m, n, _⟩ := fixedSeparation.{u,w,z} R
    exact ⟨compact R h, a, m, n, separate R h a⟩
  intro F _ _ G
  obtain ⟨D, e, κ, R, h, m, r, hd, hK, _, T, n, hM, hP, hρ, _⟩ :=
    uniformSeparation.{0,0,z}.2 F 2 (by decide)
  have hg := glTwo F
  exact ⟨hg, D, e, κ, R, T, h, m, r, n, hd, hK, hM, hP, hρ,
    separate R hg h, separate T hg h⟩

end Langlands.Stabilization.Spectral
