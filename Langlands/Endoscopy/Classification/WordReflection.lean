import Langlands.Endoscopy.Classification.FiberGenerators

/-! # Word tests from the whole presentation and proper reflection pairs -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Induction Langlands.Weil.Local Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Operators
open Presentation
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {x : Key K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- An actual sign character with a compatible family of reflection equivalences. -/
def SignedPairs (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∃ (χ : (B.group x).X →* ℂˣ) (hz : (B.P x).family.det (z _) = 0),
    (∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1) ∧ R.ReflectionPairs p χ hz

theorem EmptyGeometry.signedPairs (h : R.EmptyGeometry x) (act : B.EvenAction x)
    (he : B.C.kind (B.P x).group = .evenO) (hz : (B.P x).family.det (z _) = 0)
    (p : B.Presentation x) (ht : p.t = 0) : R.SignedPairs p := by
  have hr := p.empty ht
  rcases p with ⟨y,same,t,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  change t = 0 at ht
  change y = x at hr
  subst t y
  let p : B.Presentation x := ⟨x,same,0,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  have H : (R.model p).IsIdentity := h p rfl
  let T := R.linear
  let U := fun j : Fin p.t => (T.group (B.C.dim (p.gl j))).model (T.rep (p.gl j))
  let σ := FiniteTensor.external fun j => (U j).representation
  have : IsEmpty (Fin p.t) := ⟨fun j => Fin.elim0 j⟩
  let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun j => U j) (Fin p.t)
  let E (c : p.Class) : ((B.group x).model c.val).representation.Equiv (R.ind p c) :=
    let ρ := (B.group x).model c.val
    (H.evaluation σ e ρ.representation ρ.isSmooth).1.some
  obtain ⟨χ,d,hχ,rep,⟨a⟩⟩ := act he
  change R.SignedPairs p
  refine ⟨χ,hz,hχ,d,a,?_⟩
  intro j
  let c := (B.packet x).toSupport
  have eq : Nonempty (((B.group x).model ((B.packet x).label (a.perm j))).representation.Equiv
      (twist χ ((B.group x).model ((B.packet x).label j)).representation)) := by
    rw [a.label]
    exact rep _
  exact ⟨((twistEquiv χ (E (c j)).symm).trans eq.some.symm).trans (E (c (a.perm j))),
    fun k => Fin.elim0 k⟩

/-- Only the whole presentation is tested for opposite-component vanishing.
At positive length we instead use the action on the inducing classes and
covariance at the good block reflections. -/
structure ReflectionTests (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x F where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  empty : R.EmptyGeometry x
  unit : ∀ (p : B.Presentation x) c, R.NormalizedUnit p c
  extension : ∀ p : B.Presentation x, p.t = 0 → R.ResidualExtension p
  positive : ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x) ∧ R.ProductTests p
  countable : B.C.kind (B.P x).group = .evenO → SecondCountableTopology (B.group x).X
  generators : B.C.kind (B.P x).group = .evenO → R.GeneratorTests (whole B x)
  pairs : B.C.kind (B.P x).group = .evenO → ∀ p : B.Presentation x, 0 < p.t → R.SignedPairs p

namespace ReflectionTests
variable (T : R.ReflectionTests x F)
    (res : ∀ y : Key K, y.G.Smaller x.G → D.ECR2 y ∧ (B.packet y).ConstantOnFibers)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
include T res hd

theorem descent (p : B.Presentation x) : R.Descent p := by
  have laws : R.ActionLaws p := by
    rcases Nat.eq_zero_or_pos p.t with he | ht
    · exact (T.extension p he).empty he (T.unit p)
    obtain ⟨hr,hf⟩ := res p.residual (p.proper ht).smaller
    exact (T.positive p ht).2.laws (T.unit p) hr hf
  exact laws.descent (T.toWordComparisons.kernelTraces (central_det_evenO hd) p)

theorem wordTests (hp : 0 < x.G.degree) : R.WordTests x F := by
  refine ⟨T.toWordComparisons,T.principal,T.empty,T.unit,T.extension,T.positive,?_⟩
  have reg (he : B.C.kind (B.P x).group = .evenO) : (B.group x).haar.Regular := by
    let _ := T.countable he
    infer_instance
  intro he
  refine ⟨hp,reg he,?_⟩
  intro p
  have pairs : R.SignedPairs p := by
    rcases Nat.eq_zero_or_pos p.t with ht | ht
    · have m := (T.descent res hd (whole B x)).wholeModel T.empty.wholeModelGeometry
      exact T.empty.signedPairs (m.evenAction hp reg hd T.generators) he (central_det_evenO hd he) p ht
    exact T.pairs he p ht
  obtain ⟨χ,hz,hχ,h⟩ := pairs
  exact h.vanish (T.descent res hd p) hχ

end ReflectionTests
end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param}

theorem wordAt_of_reflections (ht : ¬ G.Tempered ψ)
    (smaller : ∀ H : Index (Quadratic (localWeilGroup F)), H.Smaller G → ∀ φ, L.WordPacket H φ)
    (strings : L.row.TowerStrings.{u,v,w,i,max (u+1) r,o,a} F G.extension)
    (tests : ∃ f, PacketTable.Transfers.Operators.ReflectionTests.{u,v,w,i,u,max (u+1) r,o,a}
      (L.row.ops G.extension) (G.key ψ) f) : L.WordAt F G ψ := by
  obtain ⟨f,T⟩ := tests
  refine .inr ⟨strings,f,T.wordTests (WordPacket.residual smaller) ?_ (Index.degree_pos_of_not_tempered ht)⟩
  obtain ⟨_,_,M,_⟩ := strings
  exact fun b => (M.dual G rfl b).dim

end LocalSystem
end Langlands.Endoscopy.Classification
