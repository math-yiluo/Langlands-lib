import Langlands.Endoscopy.TwistedAubert.StandardQuotient
import Langlands.Endoscopy.TwistedAubert.GeometricTrace
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Endoscopy.CoTempered.MixedTerminal
import Langlands.Representation.Aubert.QuasicuspidalEigenvalue

/-! # Multiplicity one and the two exclusions for the standard module -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open SmoothRep SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.FiniteLengthGrothendieckGroup
universe u v

section
variable {G : Type u} [Group G] [TopologicalSpace G]
  {I K : FiniteLengthObject.{0,u,v} ℂ G} {P : SmoothRep.{0,u,v} ℂ G}

/-- An actual irreducible quotient, occurring once among all composition factors. -/
structure SimpleHead (I : FiniteLengthObject.{0,u,v} ℂ G) (P : SmoothRep.{0,u,v} ℂ G) where
  q : I.val.representation.IntertwiningMap P.representation
  onto : Function.Surjective q
  irreducible : P.IsIrreducible
  once : compositionMultiplicity I P = 1

namespace SimpleHead
variable (H : SimpleHead I P)

/-- A complement to the class of the head cannot have another such subquotient. -/
theorem absent (he : ofObject I = ofObject K + ofRepresentation P
    (hasFiniteLength_of_isIrreducible H.irreducible)) :
    ¬ WeylBranchPieces.IsSubquotient K.val.representation P.representation := by
  rintro ⟨S,f,hf⟩
  have hs : SmoothRep.IsSubquotient P K.val := isSubquotient_iff_exists.mpr
    ⟨subrepresentation K.val S, subtype K.val S, ofHom f, subtype_injective K.val S, hf⟩
  have hp := (compositionMultiplicity_pos_iff_isSubquotient K P H.irreducible).mpr hs
  have eq := congrArg (fun z => factorMap z (irreducibleIsoClass P H.irreducible)) he
  change factorMap (ofRepresentation I.val I.property) _ =
    factorMap (ofRepresentation K.val K.property + _) _ at eq
  rw [map_add,Finsupp.add_apply,factorMap_ofRepresentation,factorMap_ofRepresentation,
    factorMap_ofRepresentation,compositionFactors_irreducible P H.irreducible,
    compositionFactors_apply,compositionFactors_apply,H.once] at eq
  simp only [VirtualRepresentation.generator,Finsupp.single_eq_same] at eq
  change (1 : ℤ) = ↑(compositionMultiplicity K P) + 1 at eq
  omega

abbrev ker : FiniteLengthObject.{0,u,v} ℂ G :=
  ⟨subrepresentation I.val H.q.ker,subrepresentation_hasFiniteLength I.property _⟩

abbrev incl : H.ker.val.representation.IntertwiningMap I.val.representation :=
  hom (subtype I.val H.q.ker)

theorem exact : IsShortExact H.incl H.q :=
  ⟨subtype_injective I.val _, H.onto, Submodule.range_subtype _⟩

/-- Restrict the standard operator to the actual kernel. -/
def quotient (T : Module.End ℂ I.val) (A : Module.End ℂ P)
    (h : ∀ x, H.q (T x) = A (H.q x)) :
    SingleQuotient H.ker.val.representation I.val.representation P.representation A where
  incl := H.incl
  proj := H.q
  inj := H.exact.1
  onto := H.onto
  exactness := H.exact.2.2
  absent := H.absent (ofObject_shortExact (A := H.ker) (B := I)
    (C := ⟨P,hasFiniteLength_of_isIrreducible H.irreducible⟩) H.exact)
  op := T
  kerOp := T.restrict (p := H.q.toLinearMap.ker) (by
    intro x hx
    change H.q (T x) = 0
    rw [h,show H.q x = 0 from hx,map_zero])
  sub := rfl
  quot := LinearMap.ext h

end SimpleHead
end

namespace GLComplex
open Aubert Aubert.ActualCutComplex GeneralLinear CuspidalSupport Parabolic
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
  {X Y Z : GLComplex.{u,v} D n} {B : BlockShape n}

/-- The entire input is induced from the indicated quasicuspidal representation. -/
def Induced (Y : GLComplex.{u,v} D n) (B : BlockShape n) : Prop :=
  letI := D.topology
  ∃ σ : SmoothRep.{0,u,max u v} ℂ (B.Levi E.Carrier),
    σ.HasFiniteLength ∧ IsLeviQuasicuspidal B σ.representation ∧
      Nonempty (Y.A.representation.Equiv ((D.normalizedParabolicInductionFunctor B).obj σ).representation)

theorem Induced.supported (h : Y.Induced B) : Y.Supported B := by
  let := D.topology
  obtain ⟨σ,hσ,hc,⟨e⟩⟩ := h
  exact ⟨σ,hσ,hc,isSubquotient_iff_exists.mpr
    ⟨Y.A,ofHom e.toIntertwiningMap,ofHom (Representation.IntertwiningMap.id _),
      e.injective,Function.surjective_id⟩⟩

/-- The two support signs cancel on the exact class of a cuspidal induction. -/
theorem Induced.last_class (h : Y.Induced B) : letI := D.topology
    ofObject (Y.last (B.length - 1)) = ofRepresentation Y.A Y.finite := by
  let := D.topology
  rw [← Y.signed_class B h.supported]
  obtain ⟨σ,hσ,hc,⟨e⟩⟩ := h
  have hind := normalizedInductionK0_hasFiniteLength.{u,v} E D B σ hσ
  have hy : GeneralLinear.finiteLengthClass n E.Carrier Y.A Y.finite =
      normalizedInductionK0.{u,v} E D B (B.finiteLengthClass E.Carrier σ hσ) := by
    rw [normalizedInductionK0_finiteLengthClass E D B σ hσ hind]
    exact ofRepresentation_eq_of_equiv Y.finite hind e
  change _ = GeneralLinear.finiteLengthClass n E.Carrier Y.A Y.finite
  rw [hy,alternatingOperator_normalizedInductionK0_quasicuspidal E D B σ hσ hc,
    smul_smul,← mul_pow]
  simp

/-- In the terminal exact sequence a copy of the head on the left rules
out another copy in the rightmost quotient. -/
theorem Sequence.absent (s : Sequence X Y Z) (hY : Y.Induced B) :
    letI := D.topology
    ∀ {P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)},
    SimpleHead ⟨Y.A,Y.finite⟩ P →
    ∀ t : (X.last (B.length - 1)).val.representation.IntertwiningMap P.representation,
    X.traceDiagram.Resolves (B.length - 1) (t.comp (X.projection _)) →
    ¬ WeylBranchPieces.IsSubquotient (Z.last (B.length - 1)).val.representation
      P.representation := by
  let := D.topology
  intro P H t ht
  have hy := Y.resolves B hY.supported
  have hz := Z.resolves B (s.supported hY.supported).2
  obtain ⟨hi,he,hq⟩ := s.exact.induced ht hy hz
  apply H.absent
  rw [add_comm,show ofObject ⟨Y.A,Y.finite⟩ = ofObject (Y.last (B.length - 1)) from
    hY.last_class.symm]
  exact ofObject_shortExact (A := ⟨P,hasFiniteLength_of_isIrreducible H.irreducible⟩)
    (B := Y.last (B.length - 1)) (C := Z.last (B.length - 1))
    (f := (X.chainMap Y s.i).induced ht hy) (g := (Y.chainMap Z s.q).induced hy hz)
    ⟨hi,hq,he⟩

open MeasureTheory

set_option maxHeartbeats 1200000 in
/-- The signed comparison on the terminal quotient of the irreducible
submodule, with the degree read from any of its support witnesses. -/
theorem Sequence.detects {r : ℕ} {C : BlockShape n}
    (s : Sequence X Y Z) (hY : Y.Induced B) (sizes : PairSizes n r)
    (geo : Y.Geometric sizes) (hs : X.Supported C) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure],
    Function.Involutive X.θ → X.A.representation.IsIrreducible →
    ∀ {P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}
      (H : SimpleHead ⟨Y.A,Y.finite⟩ P) (A : P ≃ₗ[ℂ] P),
    (∀ y, H.q (Y.T y) = A (H.q y)) →
    ∀ t : (X.last (C.length - 1)).val.representation.IntertwiningMap P.representation,
    t ≠ 0 → X.traceDiagram.Detects (C.length - 1) (t.comp (X.projection _))
      A.toLinearMap ((-1 : ℂ)^r) := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ hθ hX P H A hA
  obtain ⟨hx,hz⟩ := s.supported hY.supported
  rw [degree_eq hs hx hX]
  intro t ht
  let m := B.length - 1
  have hp := X.resolves_comp B hx hX H.irreducible t ht
  have ha := glFiniteLengthAdmissibility E D n P (hasFiniteLength_of_isIrreducible H.irreducible)
  have hb := glFiniteLengthAdmissibility E D n (Y.last m).val (Y.last m).property
  have hc := glFiniteLengthAdmissibility E D n (Z.last m).val (Z.last m).property
  have hi := glFiniteLengthAdmissibility E D n Y.A Y.finite
  have hk := glFiniteLengthAdmissibility E D n H.ker.val H.ker.property
  let Q := H.quotient Y.T.toLinearMap A.toLinearMap hA
  refine Q.detects μ H.irreducible ha hb hc hi hk s.exact hp (Y.resolves B hY.supported)
    (Z.resolves B hz) (X.degreeMap_op Y s.i s.left s.sub m)
    (Y.degreeMap_op Z s.q s.right s.quot m) (s.absent hY H t hp)
    (Y.geometric_sign B hY.supported sizes geo μ hi) X.θ.toMulEquiv X.θ.continuous hθ
    (X.equivariant m) ?_
  intro g v
  obtain ⟨y,rfl⟩ := H.onto v
  change A (P.representation g (H.q y)) = P.representation (X.θ g) (A (H.q y))
  have hq (g) (w : Y.A) : H.q (action D Y.A g w) = P.representation g (H.q w) :=
    Representation.IntertwiningMap.isIntertwining _ _ H.q g w
  rw [← hq, ← hA, ← hA, s.left, Y.ht, hq]

end GLComplex
end Langlands.Endoscopy.TwistedAubert
