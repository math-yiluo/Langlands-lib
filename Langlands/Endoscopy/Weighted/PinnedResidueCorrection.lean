import Langlands.Endoscopy.Weighted.DiagramResidueCorrection
import Langlands.Endoscopy.Weighted.ReferenceSinglePinning
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedSignedRoots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! # The absolute sign of the corrected pinned product -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 200000

namespace CoveringLevi.MatchedRoots

private theorem chi_neg (a : ℕ) : ZMod.χ₈ a = -1 ↔ a % 8 = 3 ∨ a % 8 = 5 := by
  rw [ZMod.χ₈_nat_mod_eight]
  have ha : a % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize a % 8 = r at *
  interval_cases r <;> decide

private theorem chi_pow (a f : ℕ) :
    ZMod.χ₈ (a ^ f : ℕ) = -1 ↔ (a % 8 = 3 ∨ a % 8 = 5) ∧ Odd f := by
  rw [Nat.cast_pow,map_pow,← chi_neg]
  rcases ZMod.isQuadratic_χ₈ a with h|h|h <;> rw [h]
  · cases f <;> simp
  · simp
  · rcases Nat.even_or_odd f with hf|hf
    · simp [hf.neg_one_pow, Nat.not_odd_iff_even.mpr hf]
    · simp [hf.neg_one_pow,hf]

private theorem nonsquare {k L : Type} [Field k] [Field L] [Algebra k L]
    [Finite k] [Finite L] : ¬IsSquare (2 : L) ↔
      (Nat.card k % 8 = 3 ∨ Nat.card k % 8 = 5) ∧ Odd (Module.finrank k L) := by
  let := Fintype.ofFinite L
  rw [FiniteField.isSquare_two_iff,← Nat.card_eq_fintype_card,← chi_pow,
    ← Module.natCard_eq_pow_finrank,chi_neg]
  tauto

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- The two residue classes in which the base field does not have a square root
of two in its residue field. -/
def negativeBase (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prop :=
  Nat.card (ResidueField (baseIntegers F)) % 8 = 3 ∨ Nat.card (ResidueField (baseIntegers F)) % 8 = 5

variable (B : MatchedRoots F)

/-- Use the spectral norm on this splitting field and the norm characters
on the doubled rows. The other rows may use arbitrary allowed characters. -/
def SignedDoubled : Prop := (∀ z : B.K, ‖z‖ = spectralNorm F B.K z) ∧ B.q.NormDoubled

theorem signedDoubled_of_characters (hK : ∀ z : B.K, ‖z‖ = spectralNorm F B.K z)
    (hχ : ∀ i, (B.q.factor i).kind = .doubled →
      B.q.χ i = (B.R.transferRoots B.m.regular hK B.odd B.q.s B.m.ε).χ i) :
    B.SignedDoubled := by
  exact ⟨hK,B.R.normCharacters B.m.regular hK,fun i hi =>
    ⟨(B.R.normCharacters B.m.regular hK).extend
      (DiagramRootChart.spectral_residue_lt hK) B.odd i,hχ i hi⟩⟩

variable [Normal F B.K] [Algebra B.K (SeparableClosure F)] [IsScalarTower F B.K (SeparableClosure F)]

/-- The inertia-reversed doubled representatives of odd residue degree. -/
def oddReversed : Finset B.R.Index := Finset.univ.filter fun i =>
  (B.q.factor i).kind = .doubled ∧ B.R.InertiaSymmetric i ∧
    Odd (Module.finrank (ResidueField (baseIntegers F))
      (ResidueField (extensionIntegers F (B.R.rootField i))))

theorem negativeRows_eq : B.q.negativeRows = if negativeBase F then B.oddReversed else ∅ := by
  ext i
  have : Finite (ResidueField (baseIntegers F)) := localResidue_finite F
  have : Finite (ResidueField (extensionIntegers F (B.R.rootField i))) :=
    ResidueField.finite_of_finite (localResidue_finite F)
  simp only [DiagramTransferRoots.negativeRows,Finset.mem_filter,Finset.mem_univ,true_and,
    nonsquare (k := ResidueField (baseIntegers F))]
  by_cases hb : negativeBase F
  · rw [ite_eq_left hb]
    simp [oddReversed,show Nat.card (ResidueField (baseIntegers F)) % 8 = 3 ∨
      Nat.card (ResidueField (baseIntegers F)) % 8 = 5 from hb]
  · rw [ite_eq_right hb]
    unfold negativeBase at hb
    simp [hb]

theorem correction_modEight (hs : B.SignedDoubled) :
    typeThreeCorrection B.q.factor = if negativeBase F then (-1 : ℂ) ^ B.oddReversed.card else 1 := by
  rw [B.q.correction_parity hs.1 B.odd hs.2,B.negativeRows_eq]
  split <;> simp

end CoveringLevi.MatchedRoots

namespace CoveringLevi.PinnedLieTarget
open GeometricLie RationalLie
open scoped GroupScheme.Lie.FieldLie
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

theorem signedDoubled (hK : ∀ z : D.L, ‖z‖ = spectralNorm F D.L z) (ho : 2 < residueChar F)
    (r : DiagramTorusMatch D.R) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : r.ε ^ n = 1) :
    ((D.signed hK ho).source ho r hn hε).SignedDoubled :=
  ⟨hK,D.R.transferRoots_normDoubled D.m.regular hK ho D.q.s r.ε⟩

end CoveringLevi.PinnedLieTarget
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie
universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  {I : PinnedLevi T E} {K : PinnedField T} {S : SurvivingClasses Q q (fun _ : Fin n => J)} {y : Fin n}

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor RootCharacter
open scoped GeometricLie
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace ExponentialPosition.FullTransfer.ArithmeticReduction
variable {A : ExponentialPosition I K S y} {R : A.FullTransfer} (N : R.ArithmeticReduction)
open CoveringLevi.MatchedRoots

def oddRowCount : ℕ := by
  let := N.normal
  let := N.alg
  let := N.tower
  exact (R.chart.matchedRoots R.roots).oddReversed.card

def residueSign : ℂ := if negativeBase F then (-1 : ℂ) ^ N.oddRowCount else 1

theorem residueSign_one : N.residueSign = 1 ↔ (negativeBase F → Even N.oddRowCount) := by
  unfold residueSign
  split <;> simp_all [neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)]

variable (hs : (R.chart.matchedRoots R.roots).SignedDoubled)
include hs

theorem correction_sign : typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor =
    N.residueSign := by
  let := N.normal
  let := N.alg
  let := N.tower
  exact (R.chart.matchedRoots R.roots).correction_modEight hs

variable (H : HyperspecialRow I K q) (row : H.target.Row q)
  (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
include row hn in
/-- First leg of the transport from the original diagram to the source
of the pinned product. -/
theorem at_source (δ : H.correction.O.diagramLocus (H.target.point (Q.L.q q.val)))
    (a : Q.M) (x : J) (ha : Q.L.P.conj a (H.target.leviPoint q H.pin δ) = S.source ⟨y,x⟩) :
    H.target.absoluteFactor q H.pin δ * (Q.L.ω a : ℂ) = (R.read.correctedProduct x : ℂ) *
      N.residueSign := by
  rw [H.target.to_source H.pin row S hn δ _ a ha,R.read.corrected,N.correction_sign hs]

variable [Fintype J]
include hn H in
/-- The sign test in the absolute normalization, including the weight of
the chosen representative in the refined orbit. -/
theorem corrected_iff (u : N.Direct ∨ N.Calibrated) (x : J) (c : A.shifted.R.orbit x) :
    (R.read.correctedProduct x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ ↔
      (negativeBase F → Even N.oddRowCount) := by
  rw [← N.residueSign_one,← N.correction_sign hs]
  exact u.elim (fun h => h.correction_iff H W hn x c) (fun h => h.correction_iff H W hn x c)

include hn row in
/-- Both legs use one diagram, source and refinement. The same refined
point also occurs in the presentation of the integral. -/
theorem comparison (u : N.Direct ∨ N.Calibrated)
    (δ : H.correction.O.diagramLocus (H.target.point (Q.L.q q.val)))
    (a : Q.M) (x : J) (ha : Q.L.P.conj a (H.target.leviPoint q H.pin δ) = S.source ⟨y,x⟩)
    (c : A.shifted.R.orbit x) :
    H.target.weighted H.pin S W A δ a ⟨x,c⟩ =
      (R.read.correctedProduct x : ℂ) * N.residueSign * (W.ω (A.shifted.R.transporter x c) : ℂ) ∧
    H.target.weighted H.pin S W A δ a ⟨x,c⟩ =
      R.chart.target.orbit.rationalFactor (A.shifted.point ⟨x,c⟩) ∧
    (R.presentation W hn).X₀.point ⟨x,c⟩ = A.action.embed (A.shifted.point ⟨x,c⟩) := by
  refine ⟨?_,?_⟩
  · have he : W.ω a.val = Q.L.ω a := DFunLike.congr_fun W.character.restrict a
    rw [GeometricTarget.weighted,map_mul,Units.val_mul,← mul_assoc,he,N.at_source hs H row hn δ a x ha]
  · have h := H.target.compare H.pin row S W hn A R δ a ⟨x,c⟩ ha
    have he : R.multiplier = 1 := u.elim (fun h => h.one H) (fun h => h.one H)
    rw [he,Units.val_one,one_mul] at h
    exact h

end ExponentialPosition.FullTransfer.ArithmeticReduction
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
