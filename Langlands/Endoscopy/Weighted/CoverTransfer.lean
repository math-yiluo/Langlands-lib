import Langlands.Endoscopy.Weighted.MatchedExpansion
import Langlands.Endoscopy.Weighted.OrbitTransport
import Langlands.Endoscopy.Weighted.CoverOriginal
import Langlands.Endoscopy.Weighted.ClassDescentProof

/-! # Transfer on the common centralizer cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

local notation "Γ" => Gal(SeparableClosure F/F)

set_option maxRecDepth 4096 in
/-- The rational identifications from the twists to one Lie orbit on the
common Levi. The factor is specified at the base and on cohomology. -/
structure MatchedFamily (S : SurvivingClasses Q q J) (B₀ : Alignment X₀ (Q := Q) (J := J)) where
  group : Type
  lie : Type
  torus : Type
  [grp : Group group]
  [gal : MulDistribMulAction Γ group]
  [adj : MulAction group lie]
  [act : MulAction Γ lie]
  [compat : SMulDistribClass Γ group lie]
  [comm : CommGroup torus]
  [galt : MulDistribMulAction Γ torus]
  base : fixedPoints Γ lie
  d : LieOrbitFactor group base torus
  coord : Space Cv.leviSc → lie
  restriction : B₀.ω.comp Q.M.subtype = Q.L.ω
  neutral : Q.L.NeutralConjugacy
  twist : ∀ y, MatchedExpansion S y (B₀.R y) (B₀.levi y)
  tr : ∀ y, LieOrbitFactor.Transport (twist y).E.orbit d
  point : ∀ y v, coord (B₀.incl y v) = (tr y).point ((twist y).f v)
  chars : ∀ y, (tr y).PullsCharacter
  origin : ∀ y, d.base = (twist y).E.orbit.base
  multiplier : ∀ y, B₀.κ y = (twist y).scalar

namespace MatchedFamily
attribute [instance] grp gal adj act compat comm galt

variable (R : MatchedFamily S B₀)

/-- The same Levi factor is evaluated on every face. -/
def factor (c : X₀.I) : ℂ := R.d.factor (R.coord (X₀.point c))

/-- The equality of factors at the common representative follows from
transport of its cohomology class. -/
theorem at_index (y : Fin n) (c : Σ x, (B₀.R y).orbit x) :
    R.factor (B₀.index y c) = (R.twist y).E.orbit.factor
      ((R.twist y).f (scOrbitPoint (B₀.R y).π (B₀.R y).pr (B₀.R y).X c)) := by
  obtain ⟨g, hg⟩ := (R.twist y).transporter c
  rw [factor, B₀.point, R.point, hg]
  exact (R.tr y).factor_eq (R.chars y) (R.origin y) g

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
/-- All refined factors in the integral expansion, with the same alignment
of classes that defines the orbital integrals. -/
theorem expansion (N : W.Measures X₀ m) :
    (N.descent S (fun _ => R.factor) B₀).FactorExpansion := by
  intro y
  exact MatchedExpansion.factors (N.descent S (fun _ => R.factor) B₀) y (R.twist y)
    R.restriction R.neutral (fun _ c => R.at_index y c) (R.multiplier y)

def Normalized : Prop := ∀ y, (R.twist y).Normalized

theorem normalized_one (h : R.Normalized) (y : Fin n) : B₀.κ y = 1 :=
  (R.multiplier y).trans ((R.twist y).scalar_one (h y))

end MatchedFamily

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)] {V : TwistedUnit Q.R.space}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Group the regular transfer terms by centralizer faces. The scaled and
absolutely normalized versions use the very same quotient measures. -/
theorem matched_descent (hc : ToralOrbitClosedStatement.{0})
    (hp : CoverLieProjectionStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (R : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (E y) (R y x)) (K : ∀ y x, Level (Y y x))
    (hag : ClassChart.Agrees R)
    (ev : ∀ y x (O : OrbitPair S (E y) (R y x)), (K y x).Evaluation Z O)
    (Δ : MatchedFamily S B₀) :
    ∃ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
        (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized R m ∧
      LieDescentRow.Groups (N.descent S (fun _ => Δ.factor) B₀).scaled (Q.transferTerm q) ∧
      (Δ.Normalized → LieDescentRow.Groups (N.family (fun _ => Δ.factor)).W (Q.transferTerm q)) := by
  obtain ⟨W, m, N, hm, hJ⟩ := original_expansion hc hp hr ht h hq Z E R Y K hag ev
  obtain ⟨h₁, h₂⟩ := classDescentStatement (N.descent S (fun _ => Δ.factor) B₀)
    hq (hJ _) (Δ.expansion N)
  exact ⟨W, m, N, hm, h₁, fun hn => h₂ (Δ.normalized_one hn)⟩

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
