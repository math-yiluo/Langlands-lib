import Langlands.Endoscopy.Classification.CommonSectionLevel
import Langlands.Endoscopy.Classification.ProperReduction

/-! # A common level and a total bound on simple-side overlap tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.PacketCoordinates CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u t v k i g r o a l f b d z s m

namespace PacketTable
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {x : Key K} {q : B.Presentation x}

/-- Store the shifted representative on the residual positions and on just
one position in each inserted pair. -/
def SimpleSides.code (q : B.Presentation x) (s : {s // B.SimpleSides x s}) :
    A (B.P q.residual).I × A (Fin q.t) :=
  (fun j => (s.val + (B.P x).sArthur) (q.places (.inl j)),
   fun j => (s.val + (B.P x).sArthur) (q.places (.inr (⟨j,(s.property.fresh q).good j⟩,false))))

theorem SimpleSides.injective_code (q : B.Presentation x) :
    Function.Injective (SimpleSides.code q) := by
  have pair (s : {s // B.SimpleSides x s}) (j : {j // B.C.goodType (B.P x).group (q.gl j)}) :
      (s.val + (B.P x).sArthur) (q.places (.inr (j,true))) +
        (s.val + (B.P x).sArthur) (q.places (.inr (j,false))) = 1 := by
    have e := s.property.flip _ (q.pairWord_class (s.val + (B.P x).sArthur)) j.val
    simpa only [Presentation.pairWord,dite_eq_left j.property] using e
  intro s t h
  have right (j : {j // B.C.goodType (B.P x).group (q.gl j)}) :
      (s.val + (B.P x).sArthur) (q.places (.inr (j,false))) =
        (t.val + (B.P x).sArthur) (q.places (.inr (j,false))) :=
    congrFun (congrArg Prod.snd h) j.val
  apply Subtype.ext
  apply add_right_cancel (b := (B.P x).sArthur)
  funext l
  obtain ⟨j,rfl⟩ := q.places.surjective l
  rcases j with j | ⟨j,_|_⟩
  · exact congrFun (congrArg Prod.fst h) j
  · exact right j
  · exact add_right_cancel ((pair s j).trans (by rw [right j]; exact (pair t j).symm))

theorem SimpleSides.card_bound (q : B.Presentation x) :
    Fintype.card {s // B.SimpleSides x s} ≤ 2 ^ (Fintype.card (B.P q.residual).I + q.t) := by
  simpa only [A,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_add]
    using Fintype.card_le_of_injective _ (SimpleSides.injective_code q)

namespace Transfers.Operators
variable {D : B.Transfers.{t,v,k,i,g,max g r,o,a}} {R : D.Operators}
    (C : ∀ s : {s // B.SimpleSides x s}, FlipBasis.{t,v,k,i,g,r,o,a} R q s.val)

theorem FlipSamples.iff_fixed : R.FlipSamples.{t,v,k,i,g,r,o,a} q ↔ ∀ s, (C s).Tests := by
  constructor
  · intro h s
    obtain ⟨c,hc⟩ := h s.val s.property
    exact (C s).tests_iff.mpr (c.tests_iff.mp hc)
  · exact fun h s hs => ⟨C ⟨s,hs⟩,h _⟩

theorem FlipBasis.total_le (n : ℕ) (h : ∀ s, (C s).n ≤ n) :
    (∑ s, (C s).n) ≤ 2 ^ (Fintype.card (B.P q.residual).I + q.t) * n := by
  calc
    _ ≤ ∑ _s : {s // B.SimpleSides x s}, n := Finset.sum_le_sum fun s _ => h s
    _ = Fintype.card {s // B.SimpleSides x s} * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right n (SimpleSides.card_bound q)

theorem FlipBasis.total_bound :
    (∑ s, (C s).n) ≤ 2 ^ (Fintype.card (B.P q.residual).I + q.t) * (1 + Fintype.card q.Class) :=
  total_le C _ fun s => (C s).bound

theorem FlipBasis.total_of_tests (h : ∀ s, (C s).Tests) :
    (∑ s, (C s).n) ≤ 2 ^ (Fintype.card (B.P q.residual).I + q.t) * Fintype.card q.Class :=
  total_le C _ fun s => (C s).bound_of_tests (h s)

/-- Overlap pairs can be chosen independently of the common subgroup. -/
def FlipBasis.family (R : D.Operators) (q : B.Presentation x) (s : {s // B.SimpleSides x s}) :
    FlipBasis.{t,v,k,i,g,r,o,a} R q s.val :=
  Classical.choice (FlipBasis.exists_basis.{t,v,k,i,g,r,o,a} R q s.val)

/-- For each sufficiently small subgroup, choose the cosets before testing
any overlap basis. The same cosets also detect existence of the model alone. -/
def FiniteCriterion (R : D.Operators) (q : B.Presentation x) : Prop :=
  ∀ U : OpenSubgroup (B.group x).X,
    ∃ L : OpenSubgroup (B.group x).X, L ≤ U ∧ L ≤ (B.group x).identity ∧
      IsCompact (L : Set (B.group x).X) ∧
      ∀ V : OpenSubgroup (B.group x).X, V ≤ L → ∀ hv : IsCompact (V : Set (B.group x).X),
        ∃ S : Finset (B.group x).X,
          S.card ≤ Nat.card (B.Presentation x) * Nat.card (B.P x).family.Full ∧
          ∀ S' : Finset (B.group x).X, S ⊆ S' →
            ((∃ Q, R.ProperModel.{t,v,k,i,g,r,o,a} x Q) ↔ R.SectionChecks q V hv S') ∧
            ∀ C : ∀ s : {s // B.SimpleSides x s}, FlipBasis.{t,v,k,i,g,r,o,a} R q s.val,
              ((∃ Q, R.ProperPacket.{t,v,k,i,g,r,o,a} x (R.sectionValue q) Q) ↔
                R.SectionChecks q V hv S' ∧ ∀ s, (C s).Tests)

theorem FiniteCriterion.of_samples (ss : SemisimpleParameters K) (pres : ∀ y, B.Presents y)
    (laws : ∀ p : B.Presentation x, 0 < p.t → R.ActionLaws p)
    (model : (∃ Q, R.ProperModel.{t,v,k,i,g,r,o,a} x Q) ↔ R.SectionLevels q)
    (packet : (∃ Q, R.ProperPacket.{t,v,k,i,g,r,o,a} x (R.sectionValue q) Q) ↔
      R.SectionLevels q ∧ R.FlipSamples.{t,v,k,i,g,r,o,a} q) :
    R.FiniteCriterion.{t,v,k,i,g,r,o,a} q := by
  intro U
  obtain ⟨L,hL,hi,hc,H⟩ := common_section_checks.{t,v,k,i,g,r,o,a} ss pres R q laws U
  refine ⟨L,hL,hi,hc,?_⟩
  intro V hV hv
  obtain ⟨S,b,h⟩ := H V hV hv
  refine ⟨S,b,?_⟩
  intro S' hS
  exact ⟨model.trans (h S' hS),fun C => packet.trans (and_congr (h S' hS) (FlipSamples.iff_fixed C))⟩

end Transfers.Operators
end PacketTable

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}

universe α β γ
/-- The p-adic proper packet problem at a fixed positive reference. -/
theorem proper_finite_checks (ss : PacketTable.SemisimpleParameters G.extension)
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    (descent : (L.row.ops G.extension).ProperDescent.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} (G.key ψ))
    (ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r})
    (ind : SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{t,t,max (t+1) r,max (t+1) r})
    {q : (L.table G.extension).Presentation (G.key ψ)} (hq : 0 < q.t) :
    (L.row.ops G.extension).FiniteCriterion.{t,v,k,i,t,max (t+1) r,o,a} q := by
  let B := L.table G.extension
  have hd : ∀ j, B.C.dim (B.C.dualConj j) = B.C.dim j := by
    obtain ⟨_,_,M,_⟩ := strings
    exact fun j => (M.dual G rfl j).dim
  have ops := proper_operators.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z} ordered rules P.packet (P.endpoint _) I hd
    (WordPacket.lowerOperators smaller) (fun _ _ _ _ c => ProperChart.ordered.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} c reflection) le_rfl T
  apply FiniteCriterion.of_samples.{t,v,k,i,t,max (t+1) r,o,a} ss (L.row.presents _) (fun w hw => (ops w hw).1)
  · exact (proper_criterion.{u,t,v,k,i,r,o,a,l,f,b,d,z,s,m} ordered rules reflection P below
      smaller I strings T hq).1
  · exact proper_samples.{u,t,v,k,i,r,o,a,l,f,b,d,z,s,m,α,β,γ} ordered rules reflection P below
      smaller I strings T descent ord ind hq

end LocalSystem
end Langlands.Endoscopy.Classification
