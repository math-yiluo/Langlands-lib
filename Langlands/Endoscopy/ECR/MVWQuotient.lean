import Langlands.Endoscopy.CoTempered.MixedInduction
import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Unitary.HermitianAdmissibleProof

/-! # From a negative segment embedding to the positive standard quotient -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open SmoothRep CoTempered Langlands.Endoscopy.Classification Langlands.Classification
universe g r s

variable {G : LocalGroup.{g}} (θ : G.X ≃ₜ* G.X)

/-- Pull back the smooth contragredient along the automorphism. -/
abbrev twistedDual (V : SmoothRep.{0,g,r} ℂ G.X) :
    Representation ℂ G.X (SmoothDual V.representation) :=
  (smoothContragredient V.representation).comp θ.toMonoidHom

/-- The two isomorphisms used in the MVW argument. The first is the
contragredient theorem on irreducibles. The second identifies the twisted
dual of the negative induction with the positive standard module. -/
structure MVWExchange (N : SmoothRep.{0,g,s} ℂ G.X) (P : StandardModule.{g,r} G.X) : Prop where
  fixed : ∀ z : LocalGroup.Irr.{g,r} G, Nonempty ((twistedDual θ (G.model z)).Equiv (G.model z).representation)
  exchange : Nonempty (P.rep.representation.Equiv (twistedDual θ N))

namespace MVWExchange
variable {θ} {N : SmoothRep.{0,g,s} ℂ G.X} {P : StandardModule.{g,r} G.X}
    (H : MVWExchange θ N P) {z : LocalGroup.Irr.{g,r} G}
include H

/-- Form the quotient map itself by transposing the inclusion and transporting
both ends. The source and target of the inclusion can have different universes. -/
theorem quotient (i : (G.model z).representation.IntertwiningMap N.representation)
    (hi : Function.Injective i) :
    ∃ q : P.rep.representation.IntertwiningMap (G.model z).representation,
      Function.Surjective q := by
  obtain ⟨e⟩ := H.exchange
  obtain ⟨a⟩ := H.fixed z
  have hs := contragredientMap_surjective_of_injective_of_compact_cofinal
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal G.X)
    (G.model z).isSmooth N.isSmooth i hi
  exact ⟨a.toIntertwiningMap.comp ((pullbackMap θ (contragredientMap i)).comp e.toIntertwiningMap),
    a.surjective.comp (hs.comp e.surjective)⟩

/-- A nonzero intertwiner into the negative induction identifies the
irreducible class with the head of the positive standard module. -/
theorem head (i : (G.model z).representation.IntertwiningMap N.representation) (hi : i ≠ 0) :
    Function.Injective i ∧ z.val = P.label := by
  obtain ⟨hz,he⟩ := z.val.exists_eq.choose_spec
  let _ : (G.model z).representation.IsIrreducible := hz
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right hi
  obtain ⟨q,hq⟩ := H.quotient (z := z) i hinj
  have hk := P.simpleHead.headKernel_eq _ hz q hq
  obtain ⟨e⟩ := P.simpleHead.nonempty_headEquiv
  exact ⟨hinj,he.symm.trans (irreducibleIsoClass_eq_of_equiv hz P.simpleHead.1
    ((headEquivOfSurjective q hq hk).symm.trans e))⟩

end MVWExchange
end Langlands.Endoscopy.ECR
