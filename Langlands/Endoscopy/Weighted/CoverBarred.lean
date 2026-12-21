import Langlands.Endoscopy.Weighted.OrbitBase
import Langlands.Endoscopy.Weighted.CoverTransfer
import Langlands.Endoscopy.Weighted.RowIdentification
import Langlands.Endoscopy.Weighted.RegularDescent
import Langlands.Endoscopy.Weighted.CoverAgreement
import Langlands.Endoscopy.Weighted.LieClassConjugation
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! # Identifying the cover expansion with the barred Lie rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {E : Type} [Field E] [ValuativeRel E] {U₀ : ModelField E} [CharZero U₀.F]
variable
  {G M : GroupScheme (Spec (CommRingCat.of U₀.F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} U₀.F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

open StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor
local notation "Γ" => Gal(SeparableClosure U₀.F/U₀.F)

variable {p : ℕ} {R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p} (Δ : MatchedFamily S B₀)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Each label on the cover lies in the rational part of the common orbit. -/
theorem MatchedFamily.mem (c : X₀.I) :
    Δ.coord (X₀.point c) ∈ orbit Δ.group Δ.base.val ∩ fixedPoints Γ Δ.lie := by
  let y : Fin n := ⟨0, S.pos⟩
  obtain ⟨a, rfl⟩ := (B₀.index y).surjective c
  obtain ⟨g, hg⟩ := (Δ.twist y).transporter a
  rw [B₀.point, Δ.point, hg, (Δ.tr y).point_smul]
  exact ⟨⟨_, rfl⟩, ((Δ.tr y).move g).property⟩

/-- The ordinary character in positive transporter coordinates, with the
inversion of the endoscopic point on the dual side. -/
structure OrdinaryOrigin (R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p) (r : R.Λ)
    (e : X₀.I ≃ (R.barredRow r).D.C) where
  Y : Type
  [abelian : AddCommGroup Y]
  ρ : Representation ℤ Γ Y
  f : LocallyConstantH1 Γ Δ.torus ≃* Multiplicative (TorsionCoinvariants ρ)
  κ : fixedDual ρ
  dual : Δ.d.χ = (torsionRestriction ρ κ⁻¹).comp f.toMonoidHom
  u : Transporter Δ.group Δ.base
  normalized : Δ.d.value u = 1
  g : X₀.I → Transporter Δ.group (newBase u)
  conjugate : ∀ c, Δ.coord (X₀.point c) ∈ orbit (fixedGroup Γ Δ.group)
    ((g c).val • (newBase u).val)
  weight : ∀ c, (R.row r).X.character (R.row r).b (e c) =
    transporterWeight Δ.d.h (Δ.d.rebase u).e (Δ.d.rebase u).he f κ⁻¹ (g c)

attribute [instance] OrdinaryOrigin.abelian

variable {Δ}

theorem OrdinaryOrigin.factor {r : R.Λ} {e : X₀.I ≃ (R.barredRow r).D.C}
    (O : OrdinaryOrigin Δ R r e) (c : X₀.I) :
    (R.barredRow r).factor (e c) = Δ.factor c := by
  have hz : (O.g c).val • (newBase O.u).val ∈ orbit Δ.group Δ.base.val ∩ fixedPoints Γ Δ.lie :=
    ⟨⟨(O.g c).val * O.u.val, mul_smul _ _ _⟩, (O.g c).property⟩
  exact (O.weight c).trans ((Δ.d.factor_at_newBase O.u O.f O.κ O.dual O.normalized (O.g c)).symm.trans
    (Δ.d.factor_of_orbit (Δ.mem c) hz (O.conjugate c)).symm)

open RootRestriction

/-- The four subspaces entering the descent determinant, in common
Euclidean coordinates. -/
structure BarredSpaces (A : CentralizerArrangement.{0,v,w,w'} L)
    (R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p) where
  faces : R.Λ ≃ A.faceIndices
  φ : A.E →ₗᵢ[ℝ] R.V
  levi : mapSub (φ := φ) (A.Rr'.subtorusSpace A.V'.f) = R.X.aM
  center : mapSub (φ := φ) (centralSpace A.R') = R.X.aG
  small : mapSub (φ := φ) (A.Rr.subtorusSpace A.V.f) = R.X.aR
  face : ∀ r, mapSub (φ := φ) (faces r).val = R.X.aL r

omit [CharZero U₀.F] in
theorem BarredSpaces.scalar (T₀ : BarredSpaces A R) (r : R.Λ) :
    (R.barredRow r).scalar = A.faceScalar (T₀.faces r) := by
  change (↑(dDescent R.X.aM R.X.aG R.X.aR (R.X.aL r)) : ℂ) = _
  rw [← T₀.levi, ← T₀.center, ← T₀.small, ← T₀.face, dDescent_mapSub]
  rfl

variable {N : W.Measures X₀ m}

/-- Match parabolic vertices, lattices and quotient measures only for
faces with nonzero coefficient. -/
structure BarredCharts (Δ : MatchedFamily S B₀) (N : W.Measures X₀ m)
    (R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p) extends BarredSpaces A R where
  classes : ∀ r, X₀.I ≃ (R.barredRow r).D.C
  origin : ∀ r, A.faceScalar (faces r) ≠ 0 → OrdinaryOrigin Δ R r (classes r)
  coord : ∀ r, A.faceScalar (faces r) ≠ 0 → ∀ c, LieDescentRow.Coordinates
    ((N.family (fun _ => Δ.factor)).W (faces r)) (R.barredRow r) c (classes r c)

namespace BarredCharts
variable (T₀ : BarredCharts Δ N R)

def identification (r : R.Λ) : LieDescentRow.Identification
    ((N.family (fun _ => Δ.factor)).W (T₀.faces r)) (R.barredRow r) where
  scalar := T₀.scalar r
  classes := T₀.classes r
  factor h := (T₀.origin r h).factor
  coord := T₀.coord r

include T₀ in
theorem groups (h : LieDescentRow.Groups (N.family (fun _ => Δ.factor)).W (Q.transferTerm q)) :
    LieDescentRow.Groups R.barredRow (Q.transferTerm q) :=
  h.reindex T₀.faces T₀.identification

end BarredCharts

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)] {V : TwistedUnit Q.R.space}

/-- The transferred branch of compact descent, with the comparison made
against the ordinary rows of the two Lie inputs. -/
theorem barred_descent (hc : ToralOrbitClosedStatement.{0})
    (hp : CoverLieProjectionStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (I : Fin n → TwistChart U V) (B₁ : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (I y) (B₁ y x)) (K : ∀ y x, Level (Y y x))
    (hvol : ∀ y x, CompactUnit (B₁ y x).orbit.dh)
    (ev : ∀ y x (O : OrbitPair S (I y) (B₁ y x)), (K y x).Evaluation Z O)
    (Δ : MatchedFamily S B₀) (hn : Δ.Normalized)
    (charts : ∀ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
      (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized B₁ m → Nonempty (BarredCharts Δ N R)) :
    LieDescentRow.Groups R.barredRow (Q.transferTerm q) := by
  obtain ⟨W, m, N, hm, _, hJ⟩ := matched_descent hc hp hr ht h hq Z I B₁ Y K
    (ClassChart.agrees_of_standard D hp B₁ hvol) ev Δ
  obtain ⟨T₀⟩ := charts W m N hm
  exact T₀.groups (hJ hn)

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
