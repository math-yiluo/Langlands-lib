import Langlands.Endoscopy.TwistedAubert.CuspidalReversal
import Langlands.Endoscopy.TwistedAubert.StandardMultiplicity
import Langlands.Endoscopy.TwistedAubert.CutRows
import Langlands.Endoscopy.TwistedAubert.ReversalSigns
import Langlands.Endoscopy.TwistedAubert.GLTrace
import Langlands.Representation.CuspidalSupport.AssociationForwardFactorsProof
import Langlands.Representation.CuspidalSupport.BlockPermutationTensor
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Smooth.JordanHolderGrothendieck
import Langlands.Representation.Aubert.General.SharpIrreducibleReduction
import Langlands.Representation.Derivative.LevelCalculus

/-! # Terminal comparison from a single symmetric cut -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open Aubert Aubert.ActualCutComplex Aubert.Twisted CuspidalSupport Parabolic
universe u v
set_option maxHeartbeats 1200000

section
variable {G : Type u} [Group G] [TopologicalSpace G] {X Y : SmoothRep.{0,u,v} ℂ G}

private theorem bijective_of_class (hX : X.HasFiniteLength) (hY : Y.HasFiniteLength)
    (e : ofRepresentation X hX = ofRepresentation Y hY)
    (q : X.representation.IntertwiningMap Y.representation) (hq : Function.Surjective q) :
    Function.Bijective q := by
  obtain ⟨m,hm,hc⟩ := exists_compositionLength_ofRepresentation X hX
  obtain ⟨n,hn,hd⟩ := exists_compositionLength_ofRepresentation Y hY
  rw [e,hd] at hc
  have hnm : n = m := by exact_mod_cast hc
  subst n
  have hs := Derivative.LevelCalculus.isShortExact_kernelι (ofHom q) hq
  have he := repLength_eq_add_of_exact (hom (kernelι (ofHom q))) q hs.injective hq hs.exact
  change repLength X.representation = repLength q.ker.toRepresentation + repLength Y.representation at he
  rw [hm,hn,add_comm] at he
  have hz := ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top m)
    (he.symm.trans (add_zero _).symm)
  have ht : Subsingleton q.ker.toSubmodule := repLength_eq_zero_iff.mp hz
  refine ⟨?_, hq⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact congrArg Subtype.val (ht.elim (⟨x,hx⟩ : q.ker.toSubmodule) 0)
end

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n k : ℕ}

namespace CuspidalWord
variable (W : CuspidalWord.{u,v} D n k)

theorem induced_finite (hn : 0 < n) : letI := D.topology
    W.induced.HasFiniteLength := by
  let := D.topology
  have h := glCuspidalTensor.{max u v,u} p E D n hn (D.cuspidalShape W.label W.total)
    (fun i => (W.label i).representative)
  exact normalizedInductionK0_hasFiniteLength.{u,v} E D (D.cuspidalShape W.label W.total) _
    (hasFiniteLength_of_isIrreducible h.1)

theorem reverse_class (hn : 0 < n) : letI := D.topology
    ofRepresentation W.induced (W.induced_finite hn) =
      ofRepresentation W.reverse.induced (W.reverse.induced_finite hn) := by
  let := D.topology
  let B := D.cuspidalShape W.label W.total
  let e : Equiv.Perm (Fin B.length) := Fin.revPerm
  let A := fun i => (W.label i).representative
  let σ := FiniteTensor.externalSmoothObject (fun i => (A i).obj)
  let τ := FiniteTensor.externalSmoothObject (fun i => (A (e i)).obj)
  have hσ := glCuspidalTensor p E D n hn B A
  have hτ := glCuspidalTensor p E D n hn (B.permute e) (fun i => A (e i))
  have ha : RepresentationsAssociated B (B.permute e) σ.representation τ.representation :=
    ⟨B.blockPermutation e, conjugatesLevi_blockPermutation B e,
      ⟨blockPermutationTensorEquiv B e (conjugatesLevi_blockPermutation B e)
        (fun i => (A i).obj.representation)⟩⟩
  apply ofRepresentation_eq_of_haveSameJordanHolderFactors
  exact associatedCuspidalInductionFactorsTheorem p E D n hn
    B (B.permute e) σ τ hσ.1 hσ.2 hτ.1 hτ.2 ha

theorem isInduced (hn : 0 < n) {Z : GLComplex.{u,v} D n} : letI := D.topology
    Z.A.representation.Equiv W.induced.representation → Z.Induced (D.cuspidalShape W.label W.total) := by
  let := D.topology
  intro e
  obtain ⟨hirr,_,hc⟩ := glCuspidalTensor.{max u v,u} p E D n hn (D.cuspidalShape W.label W.total)
    (fun i => (W.label i).representative)
  exact ⟨_,hasFiniteLength_of_isIrreducible hirr,hc,⟨e⟩⟩

end CuspidalWord

private theorem signed_single (P : CutComplex.Diagram.{0,v} (Fin (n - 1)))
    (L : ∀ s : Cuts n, P.Obj (reflect s) ≃ₗ[ℂ] P.Obj s)
    (s : {s : Cuts n // s.card = k}) (hs : reflect s.1 = s.1) (v : P.Obj s.1) :
    signedDegree P L k (Pi.single s v) =
      orientationSign (roots n) s.1 • Pi.single s (cutOperator P L s.1 v) := by
  funext t
  let r : {s : Cuts n // s.card = k} := ⟨reflect t.1, (Finset.card_map _).trans t.2⟩
  change orientationSign (roots n) r.1 • L t.1 ((Pi.single s v : P.Degree k) r) =
    orientationSign (roots n) s.1 • (Pi.single s (cutOperator P L s.1 v) : P.Degree k) t
  by_cases h : t = s
  · subst t
    have hc : (Pi.single s v : P.Degree k) r = (Pi.single s.val v : P.Total) (reflect s.val) := by
      change _ = (Pi.single s.val v : P.Total) r.val
      rw [show r = s from Subtype.ext hs, Pi.single_eq_same, Pi.single_eq_same]
    rw [hc, Pi.single_eq_same, show r.val = s.val from hs]
    rfl
  · have hr : r ≠ s := by
      intro he
      apply h
      apply Subtype.ext
      apply Finset.map_injective (roots n).toEmbedding
      exact (congrArg Subtype.val he).trans hs.symm
    rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne h, map_zero, smul_zero, smul_zero]

theorem symmetric_orientation (B : BlockShape n) (hB : B.reverse = B) :
    orientationSign (roots n) B.cuts = (-1 : ℂ)^(B.length-1) * (-1 : ℂ)^(B.length/2) := by
  have hs : reflect B.cuts = B.cuts := (RowOrbits.reverse_cuts B).symm.trans (congrArg _ hB)
  have h := traceWeight_eq_orbit_sign B.cuts hs
  change (-1 : ℂ)^B.cuts.card * _ = (-1 : ℂ)^(RowOrbits.leftCuts B.cuts).card at h
  rw [B.cuts_card, RowOrbits.leftCuts_eq hB, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  rw [← h, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

namespace GLComplex
variable (Z : GLComplex.{u,v} D n)

/-- Inclusion of the term indexed by the boundaries of `B`. -/
def insertTerm (B : BlockShape n) : letI := D.topology
    (Z.termRep B.cuts).IntertwiningMap (Z.traceDiagram.ρ (B.length - 1)) := by
  let := D.topology
  let ι := {s : Cuts n // s.card = B.length - 1}
  let j : ι := ⟨B.cuts,B.cuts_card⟩
  let π := fun i : ι => Z.termRep i.val
  exact { toLinearMap := LinearMap.single ℂ (fun i : ι => (diagram D (action D Z.A)).Obj i.val) j
          isIntertwining' := fun g => LinearMap.ext fun v =>
            (FiniteProduct.representation_single π g j v).symm }

/-- Unsigned diagonal operator on one term. -/
abbrev onTerm (B : BlockShape n) :=
  cutOperator (diagram D (action D Z.A)) (unsigned D Z.θ Z.A Z.T Z.ht Z.m Z.c) B.cuts

theorem op_insertTerm (B : BlockShape n) (hB : B.reverse = B) : letI := D.topology
    ∀ v, Z.traceDiagram.op (B.length - 1) (Z.insertTerm B v) =
      ((-1 : ℂ)^(B.length-1) * (-1 : ℂ)^(B.length/2)) • Z.insertTerm B (Z.onTerm B v) := by
  let := D.topology
  intro v
  rw [← symmetric_orientation B hB]
  exact signed_single (diagram D (action D Z.A)) (unsigned D Z.θ Z.A Z.T Z.ht Z.m Z.c)
    ⟨B.cuts,B.cuts_card⟩ ((RowOrbits.reverse_cuts B).symm.trans (congrArg _ hB)) v

/-- Comparison on a symmetric cuspidal induction. The map from the reversed
induction only has to be onto after passage to the terminal quotient. -/
theorem compare_reversed (hn : 0 < n) (W : CuspidalWord.{u,v} D n k)
    :
    letI := D.topology
    let B := D.cuspidalShape W.label W.total
    B.reverse = B →
    ∀ (_ : Z.A.representation.Equiv W.induced.representation)
      (T : W.reverse.induced ≃ₗ[ℂ] W.reverse.induced)
      (j : W.reverse.induced.representation.IntertwiningMap (Z.termRep B.cuts)),
      (∀ v, Z.onTerm B (j v) = j (T v)) →
      Function.Surjective ((Z.projection (k-1)).comp ((Z.insertTerm B).comp j)) →
      ∃ e : (Z.last (k-1)).val.representation.Equiv W.reverse.induced.representation,
        ∀ x, e (Z.projection (k-1) (Z.traceDiagram.op (k-1) x)) =
          ((-1 : ℂ)^(k-1) * (-1 : ℂ)^(k/2)) • T (e (Z.projection (k-1) x)) := by
  let := D.topology
  intro B hB i T j hj hq
  let m := k-1
  let p := Z.projection m
  let q := p.comp ((Z.insertTerm B).comp j)
  have hi := W.isInduced hn i
  have he : ofRepresentation W.reverse.induced (W.reverse.induced_finite hn) =
      ofObject (Z.last m) :=
    (W.reverse_class hn).symm.trans
      ((ofRepresentation_eq_of_equiv Z.finite (W.induced_finite hn) i).symm.trans
        hi.last_class.symm)
  let e := (q.ofBijective
    (bijective_of_class (W.reverse.induced_finite hn) (Z.last m).property he q hq)).symm
  have hleft (v) : e (p (Z.insertTerm B (j v))) = v :=
    e.toLinearEquiv.apply_symm_apply v
  refine ⟨e,fun x => ?_⟩
  obtain ⟨v,hv⟩ := hq (p x)
  change p (Z.insertTerm B (j v)) = p x at hv
  have hc := Z.traceDiagram.op_quotient m p (Z.resolves B hi.supported) hv.symm
  change e (p (Z.traceDiagram.op m x)) = _ • T (e (p x))
  rw [hc, ← hv, hleft]
  have hop : Z.traceDiagram.op m (Z.insertTerm B (j v)) =
      ((-1 : ℂ)^(k-1) * (-1 : ℂ)^(k/2)) • Z.insertTerm B (Z.onTerm B (j v)) :=
    Z.op_insertTerm B hB (j v)
  rw [hop,hj]
  erw [map_smul p, map_smul e, hleft]

end GLComplex
end Langlands.Endoscopy.TwistedAubert
