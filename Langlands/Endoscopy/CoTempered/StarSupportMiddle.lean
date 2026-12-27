import Langlands.Endoscopy.CoTempered.StarSupportVanishing
import Langlands.Endoscopy.CoTempered.StarMiddleJacquet
import Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor
import Langlands.Representation.Induction.SmoothModuleTransport

/-! # Middle orbit of the Jacquet support filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient HaarModulus ClosedSemidirect
open scoped NNReal
universe t v k i g r o u

/-- Geometric data for the orbit exchanging two equal linear blocks.
`R` is the intersection in the upper Levi, with radical `N` and Levi `A`.
The projection followed by conjugation swaps the linear coordinates. -/
structure TableLevi.Middle {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} {n : ℕ} (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
    (w : (B.Y.group H).X) where
  R : Subgroup L.M
  A : Subgroup L.M
  N : Subgroup L.M
  d : IsSemidirectDecomposition R A N
  closed : IsClosed (N : Set L.M)
  compact : CompactSpace (Induction.LeftQuotient R)
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups N
  intersection : ∀ l : L.M, l ∈ R ↔ w⁻¹ * (l : (B.Y.group H).X) * w ∈ L.P
  projects : L.ProjectsAt w
  toRadical : ∀ x : L.M, x ∈ N → w * (x : (B.Y.group H).X) * w⁻¹ ∈ L.U
  fromRadical : ∀ p : L.P, w * (p : (B.Y.group H).X) * w⁻¹ ∈ L.U → L.decomp.projection p ∈ N
  inverseRadical : ∀ x : L.M, x ∈ N → w⁻¹ * (x : (B.Y.group H).X) * w ∈ L.U
  c : A ≃ₜ* A
  conjugates : ∀ a : A, ((c a : L.M) : (B.Y.group H).X) =
    w⁻¹ * ((a : L.M) : (B.Y.group H).X) * w
  product : ∀ l : L.M, l ∈ R ↔ L.equiv l ∈ P.middleParabolic
  e : N ≃ₜ* P.U
  radical : ∀ x : N, L.equiv x.val = (1,(e x).val)
  f : A →* P.M
  residual : ∀ a : A, (L.equiv a.val).2 = (f a).val
  swap : ∀ x : R, L.residualCoordinates f (c (d.projection x)) =
    P.middleProjection (transportSubgroupEquiv L.equiv product x)
  modulus : ∀ [LocallyCompactSpace L.M] (hP : IsClosed (L.P : Set (B.Y.group H).X)) (l : R),
    (closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer (l : L.M) : ℝ≥0) *
        closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer (c (d.projection l) : L.M) *
        closedRestrictCharacter N closed A d.levi_le_normalizer (c (d.projection l)) =
      (closedNormalizerCharacter (L.U ⊓ L.P.map (MulAut.conj w).toMonoidHom)
          (L.closed.inter (isClosed_conjMap w hP))
          ⟨((l : L.M) : (B.Y.group H).X), survivor_mem_normalizer L.decomp w intersection l.val l.2⟩ :
            ℝ≥0) ^ 2 * closedRestrictCharacter N closed R d.le_normalizer l

/-- The middle support grade is induced from the lower normalized Jacquet module. -/
def StarSupportMiddleStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} [SigmaCompactSpace (B.Y.group H).X] {n : ℕ}
    [IsTopologicalGroup (GeneralLinear n E)] (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
    {m : ℕ} (s : Geometric.OrderedDoubleCosets L.P L.P m)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') (j : Fin m),
    L.InductionTopology → Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
    L.Middle P (s.representative j) →
    Nonempty (((P.middleFunctor L Y).obj (jacquet P ((B.Y.group H').model τ))).representation.Equiv
      ((L.supportSeries s Y τ).gradedRepresentation j).ρ)

end Langlands.Endoscopy.CoTempered
