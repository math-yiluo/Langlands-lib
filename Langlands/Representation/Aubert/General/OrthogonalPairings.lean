import Langlands.Representation.Aubert.General.TerminalAdjunction
import Langlands.Representation.Aubert.General.StandardComplex
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.DisjointConstituentCoproduct
import Langlands.Representation.Category.CoproductSize

/-! # Orthogonality of invariant pairings via transposition -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General
open SmoothRep

section Pairing
variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : SmoothRep.{0,uG,uV} ℂ G}

/-- All invariant bilinear forms on this pair are zero. -/
abbrev PairingOrthogonal (X Y : SmoothRep.{0,uG,uV} ℂ G) : Prop :=
  Subsingleton (X ⟶ Y.contragredient)

theorem PairingOrthogonal.symm (e : PairingOrthogonal X Y) : PairingOrthogonal Y X := by
  constructor
  intro f g
  simpa only [reverseForm_reverseForm] using
    congrArg reverseForm (e.elim (reverseForm f) (reverseForm g))

theorem PairingOrthogonal.of_iso (a : X ≅ Z) (e : PairingOrthogonal X Y) :
    PairingOrthogonal Z Y :=
  ⟨fun _ _ => (cancel_epi a.hom).mp (e.elim _ _)⟩

/-- It suffices to exclude pairings with the irreducible subquotients of a
finite-length first argument. A nonzero image would contain a simple subobject. -/
theorem PairingOrthogonal.of_finiteLength (hX : X.HasFiniteLength)
    (h : ∀ S : SmoothRep.{0,uG,uV} ℂ G, S.IsIrreducible → IsSubquotient S X → PairingOrthogonal S Y) :
    PairingOrthogonal X Y := by
  have hz (f : X ⟶ Y.contragredient) : f = 0 := by
    by_contra hf
    have hv : ∃ v : X, hom f v ≠ 0 := by
      by_contra hn
      apply hf
      exact hom_ext' (Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
        Classical.not_not.mp (not_exists.mp hn v)))
    obtain ⟨v, hv⟩ := hv
    let W := SmoothRep.image f
    have hq := image_isQuotient f
    have hW : W.HasFiniteLength := hX.of_surjective
      (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom hq.choose)) hq.choose_spec
    have : IsArtinian (MonoidAlgebra ℂ G) W.representation.asModule :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hW).2
    let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := W.representation)
    have : IsAtomic (Subrepresentation W.representation) := e.isAtomic_iff.mpr inferInstance
    have htop : (⊤ : Subrepresentation W.representation) ≠ ⊥ := by
      intro he
      let w : W := ⟨hom f v, v, rfl⟩
      have hmem : w ∈ (⊤ : Subrepresentation W.representation).toSubmodule := Submodule.mem_top
      rw [he] at hmem
      have hw0 : w = (0 : W) := (Submodule.mem_bot ℂ).mp hmem
      exact hv (congrArg (fun z : W => z.val) hw0)
    obtain ⟨U, hU, -⟩ := (eq_bot_or_exists_atom_le _).resolve_left htop
    let S := subrepresentation W U
    have hS : S.IsIrreducible := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hU
    have hsX : IsSubquotient S X := smoothSubquotientTransitivity ℂ G X W S
      (subrepresentation_isSubrepresentation U).isSubquotient hq.isSubquotient
    have he : subtype W U ≫ imageι f = 0 := (h S hS hsX).elim _ _
    apply hU.ne_bot
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm _ bot_le
    intro w hw
    have hw0 : w = (0 : W) := Subtype.ext (congrArg
      (fun t : S ⟶ Y.contragredient => hom t (⟨w, hw⟩ : S)) he)
    exact (Submodule.mem_bot ℂ).mpr hw0
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

/-- When the contragredient of `F` is right self-adjoint, every object
annihilated by `F` pairs trivially with every value of `F`. -/
theorem PairingOrthogonal.of_adjoint
    (F : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uG,uV} ℂ G)
    (a : (F.op ⋙ contragredientFunctor).rightOp ⊣ F.op ⋙ contragredientFunctor)
    (hX : Subsingleton (F.obj X)) (Y : SmoothRep.{0,uG,uV} ℂ G) :
    PairingOrthogonal X (F.obj Y) := by
  have e : PairingOrthogonal (F.obj X) Y :=
    ⟨fun _ _ => ((SmoothRep.isZero_iff_subsingleton _).mpr hX).eq_of_src _ _⟩
  constructor
  intro f g
  apply (a.homEquiv X (Opposite.op Y)).symm.injective
  exact Quiver.Hom.unop_inj (e.symm.elim _ _)

end Pairing

namespace StandardComplex
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable (hP : Monotone P) (hU : Antitone U)

/-- Vanishing of the Jacquet modules at one support size kills the corresponding
terminal quotient. -/
theorem sharp_subsingleton (I : Finset ι) (X : SmoothRep.{0,uG,max uG uV} ℂ G)
    (hz : ∀ J : Finset ι, J.card = I.card →
      Subsingleton ((jacquetFunctor.{uG,max uG uV} (h J) (hc J)).obj X)) :
    Subsingleton (sharpObject.{uI,uG,uV} P M U h hc hδ hP hU X I) := by
  let k := Complex.terminalDegree I
  have he : Function.Surjective (terminalProjection P M U h hc hδ hP hU X k) :=
    Complex.terminalProjection_surjective _ _ _ _ _ _ _ _ X k
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := he a
  obtain ⟨y, rfl⟩ := he b
  apply congrArg (terminalProjection P M U h hc hδ hP hU X k)
  funext s
  let J := Finset.univ \ s.val
  have hJ : J.card = I.card := by
    have hs := s.property
    have hi := Finset.card_le_univ I
    unfold J
    rw [Finset.card_univ_sdiff, hs]
    exact Nat.sub_sub_self hi
  let A := (jacquetFunctor.{uG,max uG uV} (h J) (hc J)).obj X
  let : Subsingleton A := hz J hJ
  have hsub : Subsingleton (Induction.SmoothFunctions (P J) (inducingRepresentation (h J) (hc J) A)) :=
    inferInstance
  exact hsub.elim _ _

end StandardComplex
end Langlands.Aubert.General
