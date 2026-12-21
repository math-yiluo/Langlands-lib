import Langlands.Endoscopy.CoTempered.MixedDualSequence

/-! # Exactness on ordinary terminal models of the isolated block -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.InputSequence
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep
universe u v
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n k : ℕ}
    {X Y Z U V : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- The ordinary cut complex with identity operator for the chain map formalism. -/
def ordinary (h : letI := D.topology; X.HasFiniteLength) : letI := D.topology
    TraceDiagram.{u,max u v} (GeneralLinear n E.Carrier) :=
  letI := D.topology
  { V := (diagram D X.representation).Degree
    ρ := degreeRepresentation D X.representation
    adm := fun i => glFiniteLengthAdmissibility E D n (degreeObject D X.representation i)
      (degree_hasFiniteLength.{u,v} E D X h i)
    d := differential D X.representation
    op := fun _ => LinearMap.id
    comm := fun _ _ => rfl }

def ordinaryMap (hX : letI := D.topology; X.HasFiniteLength)
    (hY : letI := D.topology; Y.HasFiniteLength)
    (f : letI := D.topology; X.representation.IntertwiningMap Y.representation) : letI := D.topology
    TraceDiagram.ChainMap (ordinary.{u,v} (D := D) hX) (ordinary.{u,v} (D := D) hY) :=
  letI := D.topology
  ⟨ActualCutComplex.degreeMap D f, ActualCutComplex.degreeMap_d D f⟩

theorem ordinary_resolves (hn : 0 < n) (hX : letI := D.topology; X.HasFiniteLength)
    (h : SupportAt.{u,v} D X k) : letI := D.topology
    (ordinary.{u,v} (D := D) hX).Resolves k (terminalProjection.{u,v} D hX k) := by
  let := D.topology
  have hc := (h.concentrated hn hX).2
  refine ⟨?_,?_,terminalProjection_surjective.{u,v} D hX k⟩
  · intro i hi
    cases i with
    | zero => exact (LinearMap.ker_eq_bot.mpr (hc.1 hi)).symm
    | succ j => exact hc.2.1 j hi
  · cases k with
    | zero => exact (LinearMap.ker_eq_bot.mpr Function.injective_id).symm
    | succ i => exact (Submodule.ker_mkQ
        (SmoothRep.hom (finiteDifferential.{u,v} E D X hX i)).range.toSubmodule).symm

variable (s : InputSequence.{u,v} D n X Y Z)

open ActualCutComplex in
private theorem exactTerm (c : Finset (Fin (n - 1))) : letI := D.topology
    let i := ActualCutComplex.termMap D s.i c
    let q := ActualCutComplex.termMap D s.q c
    Function.Injective i ∧ i.toLinearMap.range = q.toLinearMap.ker ∧ Function.Surjective q := by
  let := D.topology
  let B := shape c
  have e := D.normalizedJacquetMap_exact B s.i s.q Y.isSmooth s.exact.1 s.exact.2.1 s.exact.2.2
  exact Parabolic.normalizedInductionExactness E D B
    (B.JacquetModule X.representation) (B.JacquetModule Y.representation)
    (B.JacquetModule Z.representation) (D.normalizedJacquet B X.representation)
    (D.normalizedJacquet B Y.representation) (D.normalizedJacquet B Z.representation)
    (D.normalizedJacquetMap B s.i) (D.normalizedJacquetMap B s.q)
    (D.isSmooth_normalizedJacquet B X.isSmooth) (D.isSmooth_normalizedJacquet B Y.isSmooth)
    (D.isSmooth_normalizedJacquet B Z.isSmooth) e.1 e.2.2 e.2.1

theorem ordinary_exact : letI := D.topology
    TraceDiagram.ChainMap.Exact (ordinaryMap.{u,v} (D := D) s.finiteX s.finiteY s.i)
      (ordinaryMap.{u,v} (D := D) s.finiteY s.finiteZ s.q) := by
  let := D.topology
  refine ⟨fun j x y h => ?_,fun j => ?_,fun j y => ?_⟩
  · funext c
    exact (s.exactTerm c.1).1 (congrFun h c)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext c
      change (ActualCutComplex.termMap D s.q c.1).toLinearMap
        ((ActualCutComplex.termMap D s.i c.1).toLinearMap (x c)) = 0
      rw [← LinearMap.mem_ker, ← (s.exactTerm c.1).2.1]
      exact ⟨x c,rfl⟩
    · intro h
      have hy (c : {c : Finset (Fin (n - 1)) // c.card = j}) :
          ∃ x : (diagram D X.representation).Obj c.1,
            ActualCutComplex.termMap D s.i c.1 x = y c := by
        change y c ∈ (ActualCutComplex.termMap D s.i c.1).toLinearMap.range
        rw [(s.exactTerm c.1).2.1]
        have hq : (ActualCutComplex.degreeMap D s.q j).toLinearMap y = 0 := h
        exact congrFun hq c
      choose x hx using hy
      exact ⟨x,funext hx⟩
  · choose x hx using fun c : {c : Finset (Fin (n - 1)) // c.card = j} =>
      (s.exactTerm c.1).2.2 (y c)
    exact ⟨x,funext hx⟩

/-- In the common support degree the ordinary terminal functor preserves the
short exact sequence, with the actual quotient maps of the cut complexes. -/
theorem terminal_exact (hn : 0 < n) (h : SupportAt.{u,v} D Y k) : letI := D.topology
    IsShortExact (terminalMap.{u,v} D s.finiteX s.finiteY s.i k)
      (terminalMap.{u,v} D s.finiteY s.finiteZ s.q k) := by
  let := D.topology
  have hx := ordinary_resolves hn s.finiteX (s.supportLeft h)
  have hy := ordinary_resolves hn s.finiteY h
  have hz := ordinary_resolves hn s.finiteZ (s.supportRight h)
  have he := s.ordinary_exact.induced hx hy hz
  have hi : (ordinaryMap.{u,v} (D := D) s.finiteX s.finiteY s.i).induced hx hy =
      terminalMap.{u,v} D s.finiteX s.finiteY s.i k := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := hx.2.2 a
    exact (TraceDiagram.ChainMap.induced_apply _ hx hy x).trans
      (terminalMap_projection.{u,v} D s.finiteX s.finiteY s.i k x).symm
  have hq : (ordinaryMap.{u,v} (D := D) s.finiteY s.finiteZ s.q).induced hy hz =
      terminalMap.{u,v} D s.finiteY s.finiteZ s.q k := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := hy.2.2 a
    exact (TraceDiagram.ChainMap.induced_apply _ hy hz x).trans
      (terminalMap_projection.{u,v} D s.finiteY s.finiteZ s.q k x).symm
  rw [hi,hq] at he
  exact ⟨he.1,he.2.2,he.2.1⟩

include s in
/-- The isolated injection on prescribed models needs no twist on the quotient. -/
theorem embedding (hn : 0 < n) (h : SupportAt.{u,v} D Y k)
    (x : DualAt.{u,v} D X U k) (y : DualAt.{u,v} D Y V k) : letI := D.topology
    ∃ j : U.representation.IntertwiningMap V.representation, Function.Injective j := by
  let := D.topology
  obtain ⟨_,⟨a⟩⟩ := x
  obtain ⟨_,⟨b⟩⟩ := y
  exact ⟨b.toIntertwiningMap.comp ((terminalMap.{u,v} D s.finiteX s.finiteY s.i k).comp
    a.symm.toIntertwiningMap), b.injective.comp ((s.terminal_exact hn h).1.comp a.symm.injective)⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex.InputSequence
