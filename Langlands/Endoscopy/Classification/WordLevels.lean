import Langlands.Endoscopy.Classification.WordCosets
import Langlands.Endoscopy.Classification.WordOrdered
import Langlands.Endoscopy.Classification.ResidualPath

/-! # Character levels and residual paths in the word calculation -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
universe u t v k i g r o a l f b d z
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable.Transfers.Operators
open Presentation
variable {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {chart : ∀ y, B.Presentation y → Prop}
    {H : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- Geometric data are needed along one chain from each actual proper
residual key of a full even orthogonal target. -/
structure LevelTests (R : D.Operators) (chart : ∀ y, B.Presentation y → Prop) (x : Key K)
    (H : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x H where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = H 0 h.val
  empty : R.EmptyGeometry x
  identity : ∀ p : B.Presentation x, p.t = 0 → (∀ c, R.NormalizedUnit p c) ∧ R.ResidualExtension p
  proper : ∀ p : B.Presentation x, 0 < p.t → R.MarkedCoordinates.{t,v,k,i,g,r,o,a} p ∧ chart x p
  even : B.C.kind (B.P x).group = .evenO → ∃ C : B.CharacterLevel x, C.Orthogonal
  countable : B.C.kind (B.P x).group = .evenO → (¬ ∃ p : B.Presentation x, 0 < p.t) →
    SecondCountableTopology (B.group x).X
  path : B.C.kind (B.P x).group = .evenO → ∀ p : B.Presentation x, 0 < p.t →
    B.ResidualPath chart p.residual

namespace LevelTests
variable (T : R.LevelTests.{t,v,k,i,g,r,o,a} chart x H)
include T

theorem second (he : B.C.kind (B.P x).group = .evenO) : SecondCountableTopology (B.group x).X := by
  by_cases h : ∃ p : B.Presentation x, 0 < p.t
  · obtain ⟨p,ht⟩ := h
    obtain ⟨_,_,sc,_⟩ := (T.proper p ht).1
    exact sc
  exact T.countable he h

theorem generators (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (he : B.C.kind (B.P x).group = .evenO) : R.GeneratorTests (whole B x) := by
  obtain ⟨C,hC⟩ := T.even he
  obtain ⟨unit,ext⟩ := T.identity (whole B x) rfl
  have law := ext.empty rfl unit
  have desc := law.descent (T.toWordComparisons.kernelTraces (central_det_evenO hd) _)
  exact ((desc.wholeModel T.empty.wholeModelGeometry).generatorTests_iff_orthogonal C).mpr hC

end LevelTests
end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
open private ordered_signed ordered_reflect from Langlands.Endoscopy.Classification.WordOrdered

section
variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} W} {G : Index (Quadratic W)}
    {x : Key K} {chart : ∀ y, (L.table K).Presentation y → Prop}

theorem level_reflectionTests
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,r,o,a,l,f,b,d,z})
    (hp : L.PacketInput G) (ep : (L.table K).TrivialEndpoint) (I : Reflections (L.table K))
    (hd : ∀ j, (L.table K).C.dim ((L.table K).C.dualConj j) = (L.table K).C.dim j)
    (lower : ∀ y : Key K, y.G.Smaller G → (L.ops K).ALIR y ∧ (L.ops K).Scalar y ∧
      ((L.table K).packet y).ConstantOnFibers)
    (charts : ∀ y : Key K, y.G.degree ≤ G.degree → ∀ p : (L.table K).Presentation y,
      0 < p.t → chart y p → (L.ops K).OrderedChart.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} p)
    (le : x.G.degree ≤ G.degree)
    {H : A ((L.table K).P x).I → (L.table K).S.Test ((L.table K).P x).group → ℂ}
    (T : (L.ops K).LevelTests.{t,v,k,i,g,r,o,a} chart x H) : (L.ops K).ReflectionTests x H := by
  have cmp (y : Key K) (hy : y.G.degree ≤ G.degree) (q : (L.table K).Presentation y)
      (ht : 0 < q.t) (c : chart y q) :=
    ordered_reflect ordered rules hp ep I hd lower hy ht (charts y hy q ht c)
  have act (q : (L.table K).Presentation x) (ht : 0 < q.t) : (L.table K).HasDetAction q.residual := by
    intro he
    have path := T.path ((q.proper ht).residual_kind.symm.trans he) q ht
    exact (path.evenAction ep hd lower (fun y hy => cmp y (Nat.le_of_lt hy))
      (Nat.lt_of_lt_of_le (q.proper ht).smaller le)).hasDetAction he
  have signed (q : (L.table K).Presentation x) (ht : 0 < q.t) :=
    ordered_signed ordered rules hp ep I le ht (charts x le q ht (T.proper q ht).2) (act q ht)
  refine ⟨T.toWordComparisons,T.principal,T.empty,?_,fun q hq => (T.identity q hq).2,?_,
    T.second,T.generators hd,?_⟩
  · intro q c
    rcases Nat.eq_zero_or_pos q.t with ht | ht
    · exact (T.identity q ht).1 c
    exact ((signed q ht).1 c).1
  · intro q ht
    exact ⟨(T.proper q ht).1.normalized,(signed q ht).2,fun c => ((signed q ht).1 c).2⟩
  · intro he q ht
    exact (cmp x le q ht (T.proper q ht).2 he).signedPairs ht he
      (PacketTable.central_det_evenO hd he) (act q ht)

end

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C : Comparisons (localWeilGroup F)}
    {chart : ∀ y, (L.table G.extension).Presentation y → Prop}

theorem wordAt_of_levels
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (P : L.PureRange C G) (ht : ¬ G.Tempered ψ)
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (charts : ∀ y : Key G.extension, y.G.degree ≤ G.degree → ∀ q : (L.table G.extension).Presentation y,
      0 < q.t → chart y q → (L.row.ops G.extension).OrderedChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z} q)
    (tests : ∃ H, (L.row.ops G.extension).LevelTests.{t,v,k,i,t,max (t+1) r,o,a} chart (G.key ψ) H) :
    L.WordAt F G ψ := by
  obtain ⟨H,T⟩ := tests
  refine wordAt_of_reflections ht smaller strings ⟨H,?_⟩
  refine level_reflectionTests ordered rules P.packet (P.endpoint _) I ?_
    (WordPacket.lowerOperators smaller) charts le_rfl T
  obtain ⟨_,_,M,_⟩ := strings
  exact fun j => (M.dual G rfl j).dim

end LocalSystem
end Langlands.Endoscopy.Classification
