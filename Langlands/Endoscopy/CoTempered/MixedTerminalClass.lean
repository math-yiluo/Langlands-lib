import Langlands.Endoscopy.CoTempered.MixedOrdinarySequence
import Langlands.Endoscopy.CoTempered.MixedCuspidal
import Langlands.Representation.Aubert.SupportGrading
import Langlands.Representation.Smooth.ClassPredicateCount

/-! # The adjusted class of an ordinary terminal quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear SmoothRep Aubert Aubert.ActualCutComplex
open SmoothRep.ClassCount SmoothRep.IrreducibleGrothendieckProof
open InputSequence
universe u v
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n k l : ℕ}
    {X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

namespace SupportAt

private theorem degree_le (s : SupportAt.{u,v} D X k) (t : SupportAt.{u,v} D X l)
    (hn : 0 < n) (hi : letI := D.topology; X.IsIrreducible) : k ≤ l := by
  let := D.topology
  by_contra! h
  have hX := hasFiniteLength_of_isIrreducible hi
  obtain ⟨W,hW,he⟩ := irreducibleImage.{u,v} E D n X hi
  obtain ⟨_,⟨f⟩⟩ := (s.dualAt_iff hn hX hW).mpr he
  have := (t.concentrated hn hX).2.2.2 k h
  let := hW
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
    W.representation.asModule
  obtain ⟨x,y,hxy⟩ := exists_pair_ne W
  obtain ⟨a,rfl⟩ := (f.surjective.comp (terminalProjection_surjective.{u,v} D hX k)) x
  obtain ⟨b,rfl⟩ := (f.surjective.comp (terminalProjection_surjective.{u,v} D hX k)) y
  exact hxy (congrArg _ (Subsingleton.elim a b))

/-- The support degree of a simple factor is the one from a product of
individual supercuspidals, even for a reducible Levi presentation. -/
theorem cuspidal (s : SupportAt.{u,v} D X k) (hn : 0 < n)
    (hi : letI := D.topology; X.IsIrreducible) : CuspidalAt.{u,v} D X k := by
  let := D.topology
  have c := CuspidalAt.ofSupport.{u,v} (D := D)
    (SupportGrading.isSupercuspidalSupport_supercuspidalSupport' X hi)
  have t := c.support hn
  rw [le_antisymm (s.degree_le t hn hi) (t.degree_le s hn hi)]
  exact c

/-- Induction through short exact sequences in one support degree. -/
theorem inductionOn (s : SupportAt.{u,v} D X k) (hX : letI := D.topology; X.HasFiniteLength)
    (P : letI := D.topology; ∀ A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier),
      A.HasFiniteLength → Prop)
    (zero : letI := D.topology; ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
      hA, Subsingleton A → P A hA)
    (simple : letI := D.topology; ∀ (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
      hA, A.IsIrreducible → SupportAt.{u,v} D A k → P A hA)
    (ext : letI := D.topology; ∀ {A B C} (e : InputSequence.{u,v} D n A B C),
      P A e.finiteX → P C e.finiteZ → P B e.finiteY) : P X hX := by
  let := D.topology
  generalize hm : (count (fun _ => True) ⟨X,hX⟩).toNat = m
  induction m using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    by_cases ht : Nontrivial X
    · obtain ⟨A,hA,j,hj⟩ := Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hX
      obtain ⟨ha,hq,hs⟩ := count_sub_add_quotient (fun _ => True) ⟨X,hX⟩ A j hj
      let Q := quotient X (hom j).range
      have he := Derivative.LevelCalculus.isShortExact_mkQ j hj
      let e : InputSequence.{u,v} D n A X Q := ⟨ha,hX,hq,hom j,hom (mkQ X (hom j).range),
        ⟨he.injective, he.surjective, he.exact⟩⟩
      apply ext e (simple A ha hA (e.supportLeft s))
      have h1 : count (fun _ => True) ⟨A,ha⟩ = 1 := by
        rw [count_irreducible _ A hA]
        simp
      have h0 := count_nonneg (fun _ => True) ⟨Q,hq⟩
      change count _ ⟨X,hX⟩ = _ + count (fun _ => True) ⟨Q,hq⟩ at hs
      exact ih _ (show (count (fun _ => True) ⟨Q,hq⟩).toNat < m by omega) (e.supportRight s) hq rfl
    · exact zero X hX (not_nontrivial_iff_subsingleton.mp ht)

end SupportAt

/-- Exactness before the specified degree together with the class of the
actual cokernel there. These conditions pass to extensions. -/
structure TerminalClass (D : E.TopologicalData) {n : ℕ}
    (X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
    (hX : letI := D.topology; X.HasFiniteLength) (k : ℕ) : Prop where
  resolves : letI := D.topology
    (ordinary.{u,v} (D := D) hX).Resolves k (terminalProjection.{u,v} D hX k)
  eq : letI := D.topology
    adjustedOperator.{u,v} E D n (GeneralLinear.finiteLengthClass n E.Carrier X hX) =
      FiniteLengthGrothendieckGroup.ofObject (terminalObject.{u,v} E D X hX k)

namespace TerminalClass

private theorem resolvesOfExact (hX : letI := D.topology; X.HasFiniteLength)
    (h : letI := D.topology; (ordinary.{u,v} (D := D) hX).ExactBelow k) : letI := D.topology
    (ordinary.{u,v} (D := D) hX).Resolves k (terminalProjection.{u,v} D hX k) := by
  let := D.topology
  refine ⟨h,?_,terminalProjection_surjective.{u,v} D hX k⟩
  cases k with
  | zero => exact (LinearMap.ker_eq_bot.mpr Function.injective_id).symm
  | succ i => exact (Submodule.ker_mkQ
      (hom (finiteDifferential.{u,v} E D X hX i)).range.toSubmodule).symm

theorem zero (hX : letI := D.topology; X.HasFiniteLength) (h0 : Subsingleton X) :
    TerminalClass.{u,v} D X hX k := by
  let := D.topology
  have hz (i : ℕ) : Subsingleton ((diagram D X.representation).Degree i) := by
    have e : Representation.IntertwiningMap.id X.representation = 0 := by
      ext x
      exact Subsingleton.elim _ _
    have f (x : (diagram D X.representation).Degree i) : x = 0 := by
      rw [← degreeMap_id D i x,e,degreeMap_zero]
    exact ⟨fun x y => (f x).trans (f y).symm⟩
  have : Subsingleton (terminalObject.{u,v} E D X hX k).val :=
    (terminalProjection_surjective.{u,v} D hX k).subsingleton
  refine ⟨resolvesOfExact hX ?_,?_⟩
  · intro i hi
    have : Subsingleton ((ordinary.{u,v} (D := D) hX).V i) := hz i
    exact Subsingleton.elim _ _
  · rw [GeneralLinear.finiteLengthClass,ofRepresentation_eq_zero_of_subsingleton _ _,map_zero]
    exact (ofRepresentation_eq_zero_of_subsingleton (terminalObject.{u,v} E D X hX k).val
      (terminalObject.{u,v} E D X hX k).property).symm

theorem middle (s : InputSequence.{u,v} D n X Y Z)
    (x : TerminalClass.{u,v} D X s.finiteX k) (z : TerminalClass.{u,v} D Z s.finiteZ k) :
    TerminalClass.{u,v} D Y s.finiteY k := by
  let := D.topology
  have hy := resolvesOfExact s.finiteY (s.ordinary_exact.middle x.resolves.1 z.resolves.1
    (fun i v => (diagram D Y.representation).degreeDifferential_square i v))
  have h := s.ordinary_exact.induced x.resolves hy z.resolves
  refine ⟨hy,?_⟩
  change adjustedOperator.{u,v} E D n (FiniteLengthGrothendieckGroup.ofRepresentation Y _) = _
  rw [FiniteLengthGrothendieckGroup.ofRepresentation_shortExact s.finiteX s.finiteY s.finiteZ
    s.exact,map_add]
  exact (congrArg₂ (· + ·) x.eq z.eq).trans
    (FiniteLengthGrothendieckGroup.ofObject_shortExact
      (A := terminalObject.{u,v} E D X s.finiteX k) (B := terminalObject.{u,v} E D Y s.finiteY k)
      (C := terminalObject.{u,v} E D Z s.finiteZ k)
      (f := _) (g := _) ⟨h.1,h.2.2,h.2.1⟩).symm

end TerminalClass

/-- The actual terminal quotient realizes the additive adjustment on all
finite-length representations with a single quasicuspidal support degree. -/
theorem SupportAt.terminalClass (s : SupportAt.{u,v} D X k) (hn : 0 < n)
    (hX : letI := D.topology; X.HasFiniteLength) : TerminalClass.{u,v} D X hX k := by
  let := D.topology
  refine s.inductionOn hX (fun A hA => TerminalClass.{u,v} D A hA k)
    (fun _ h h0 => TerminalClass.zero h h0) ?_ (fun e => TerminalClass.middle e)
  intro A hA hi ha
  refine ⟨ordinary_resolves hn hA ha,?_⟩
  obtain ⟨hk,hc⟩ := ha.concentrated hn hA
  have hs : supportSign.{u,v} E D n (SmoothRep.irreducibleIsoClass A hi) =
      (-1 : ℤ) ^ (n - (k+1)) := by
    apply supportSign_eq_of_effective.{u,v} E D n _ _ (neg_one_pow_eq_or ℤ _)
    have he := effective_of_concentration.{u,v} E D k hk A hA hc
    rw [map_zsmul] at he
    simpa only [SmoothRep.IrreducibleOperator.onIrreducibles, LinearMap.comp_apply,
      GeneralLinear.finiteLengthClass, SmoothRep.realizeIrreducibles_generator_irreducibleIsoClass
        A hi hA] using he
  rw [adjustedOperator_irreducible E D n A hi,hs]
  exact signed_alternating_terminal_class.{u,v} E D k hk A hA hc

end Langlands.Endoscopy.TwistedAubert.GLComplex
