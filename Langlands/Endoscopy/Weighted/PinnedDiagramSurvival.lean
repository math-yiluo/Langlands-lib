import Langlands.Endoscopy.Weighted.PinnedDiagramPairs

/-! # The twist index and the count at an arbitrary rational diagram point -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.PositionedDiagram.Matching
open Langlands.Geometry.Building TwistedConjugacy LeviRealization MatchingFibresCount
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {Q : DiagramJordan D (W.point (P.L.q j.val))} {Z : W.PositionedDiagram j Q}
  (S : Z.Matching hp) (row : W.Row j)

local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))
local notation "ι₀" => twistRationalMap F D.G
local notation "V₀" => S.full
local notation "D₀" => S.descent.covered.matching.twists
local notation "R₀" => S.descent.covered.refined
local notation "T₀" => Z.diagram.point.twist
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- All pairs over a rational class have the same twist index. -/
def twistIndex (δ : Δ₀) : (D₀).index := (Classical.choice (S.covers row δ)).val.val.1

theorem twistIndex_eq {δ : Δ₀} (q : S.allFibre δ) :
    S.twistIndex row δ = q.val.val.1 := by
  let p := Classical.choice (S.covers row δ)
  have h := isConjugate_trans _ (isConjugate_symm _ q.property) p.property
  rw [W.rowEquiv_levi_iff j hp row, S.leviPoint_product, S.leviPoint_product] at h
  exact (V₀).same_twist h

theorem twistIndex_congr {δ δ' : Δ₀}
    (h : (space T).IsConjugate (ι₀).range δ.val δ'.val) :
    S.twistIndex row δ = S.twistIndex row δ' := by
  obtain ⟨q⟩ := S.covers row δ'
  exact (S.twistIndex_eq row (δ := δ) ⟨q.val, isConjugate_trans _ h q.property⟩).trans
    (S.twistIndex_eq row q).symm

/-- The torsion class attached to the rational point meets the Levi unit. -/
def retained (δ : Δ₀) : Prop :=
  twistSurvives Γ (space T) ⊤ (T₀).base (T₀).unit ((D₀).t (S.twistIndex row δ))

theorem retained_iff_survives {δ : Δ₀} (q : S.allFibre δ) :
    S.retained row δ ↔ (V₀).survives q.val := by
  unfold retained
  rw [S.twistIndex_eq row q]
  rfl

theorem retained_iff (δ : Δ₀) : S.retained row δ ↔ Nonempty (S.fibre δ) := by
  constructor
  · intro h
    obtain ⟨q⟩ := S.covers row δ
    obtain ⟨p, hp⟩ := ((V₀).restrictEquiv (R₀)).surjective
      ⟨q.val, (S.retained_iff_survives row q).mp h⟩
    refine ⟨p, ?_⟩
    unfold phi
    rw [hp]
    exact q.property
  · rintro ⟨p, hp⟩
    exact (S.retained_iff_survives row (δ := δ)
      ⟨((V₀).restrictEquiv (R₀) p).val, hp⟩).mpr ((V₀).restrictEquiv (R₀) p).property

/-- Restriction preserves the full count on a retained torsion class,
and the component index divides the number of surviving twists. -/
theorem retained_count {δ : Δ₀} (h : S.retained row δ) :
    let m := W.diagramIndex j hp δ
    let n := Nat.card (DiagramSurvivors (T₀) (D₀).t)
    m ≠ 0 ∧ m ∣ n ∧ Nat.card (S.allFibre δ) = Nat.card (S.fibre δ) ∧
      Nat.card (S.fibre δ) * m = n ∧ Nat.card (S.fibre δ) = n / m := by
  have hf := (S.retained_iff row δ).mp h
  obtain ⟨hm, he | hne⟩ := S.multiplicity row δ
  · exact (he.1.false (Classical.choice hf)).elim
  exact ⟨hm, ⟨_, hne.2.1.symm.trans (Nat.mul_comm _ _)⟩,
    (Nat.card_congr (S.allFibreEquiv row δ hf)).symm, hne.2⟩

theorem discarded {δ : Δ₀} (h : ¬ S.retained row δ) :
    IsEmpty (S.fibre δ) ∧ ∀ a, P.R.space.conj a (W.rowEquiv j hp row δ).val ∉ P.R.coset := by
  exact (S.multiplicity row δ).2.resolve_right fun hf => h ((S.retained_iff row δ).mpr hf.1)

end PinnedLevi.GeometricTarget.PositionedDiagram.Matching
end Langlands.Endoscopy.Weighted.Unramified
