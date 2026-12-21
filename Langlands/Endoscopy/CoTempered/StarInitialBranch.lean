import Langlands.Endoscopy.CoTempered.InitialLanglands
import Langlands.Endoscopy.CoTempered.JacquetHead

/-! # The initial branch at a chosen Jacquet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s q
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,s} c.blocks T.L)

local notation "F₀" => c.X.D.factors

/-- Standard module comparisons and derivative rules on the chosen Jacquet table.
The permutation `U` runs from co-tempered labels to tempered labels. -/
structure InitialBranchComparison (M : InitialSegmentLabels c) (U : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ)) where
  standard : Comparison S M.f B
  models : InitialDualModels S M.f T U.symm N I
  moves : Moves S M.f N
  head : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    Even c.X.D.b → ¬(∃ d, (c.X.block,d) ∈ c.X.φ₀ ∧ c.X.D.b ≤ d) →
    0 < (c.X.D.b - lowerNeighbor c.X.φ₀ c.X.block c.X.D.b)/2 → HeadAt S M.f (initialAmbientCode c)
  negative : NegativeModels (fieldData (F₀).F (F₀).E) (tableDualCode D.dual D.occ)
    N c.X.dim c.X.φ₀
  parabolics : HEq negative.C P
  nobad : ∀ (x : TableOcc B) (y : Key K) (i : (B.packet y).Occ), y.G.Tempered y.ψ →
    x.code = ⟨(B.P y).group,(B.packet y).label i⟩ → (B.P y).bad = 0
  even : T.EvenPreviousAt D.occ
  zero : ∀ b, (b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
      (b,1) ∉ c.X.φ₀) →
    InitialZero T.system T.spectrum.code (T.jac b 1) b ∧
    (∀ p q, T.jac b 1 (single p 1) q = N b 1 (single (U.symm p) 1) (U.symm q)) ∧
    ∀ t, PairRestriction T.system T.spectrum.code t (I b) (Multiset.replicate 2 (b,1))
  isolated : ∀ b, (b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
      (∀ d, (b,d) ∉ c.X.φ₀)) →
    (∀ p q, I b (single p 1) q = I b (single (U.symm p) 1) (U.symm q)) ∧
    InitialRankOne T.system T.spectrum.code U.symm b (T.jac b 1) (I b)

/-- The comparisons at the chosen row suffice for the initial input of the scalar induction. -/
def StarInitialBranchStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,s} c.blocks T.L)
    (M : InitialSegmentLabels c) (U : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ)),
    (∀ x, B.Presents x) → T.Previous → BlockTraceCatalog B → JacquetHead.Action D.dual U →
    (∀ (x : Key K), x.G.Tempered x.ψ → ∀ e : StarCoordinates c.X.D.factors x.G c.T.base,
      Nonempty (InitialTemperedLabels T c x e)) →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (JacquetAmbient c T D)) →
    (c.X.Almost P → Nonempty (InitialBranchComparison c P T D M U N I)) →
    c.X.Almost P → ∃ H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,s,q} c P T D,
      Nonempty (InitialOrdinaryRow c P T D H) ∧
      (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (InitialSameTable c P T D H))

end Langlands.Endoscopy.CoTempered
