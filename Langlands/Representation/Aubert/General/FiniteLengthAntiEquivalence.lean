import Langlands.Representation.Aubert.General.FiniteLengthAction
import Langlands.Representation.Aubert.General.FiniteLengthComparison
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Endoscopy.CoTempered.AubertInductionSelfAdjoint
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Anti-equivalence from a faithful length-preserving self-adjoint duality -/

noncomputable section
open CategoryTheory
universe u v

namespace Langlands.SmoothRep

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The smooth dual has the same length when finite-length representations
are admissible and compact open subgroups are cofinal. -/
theorem repLength_contragredient [IsTopologicalGroup G] (hc : CompactOpenCofinal G)
    (ha : ∀ A : SmoothRep.{0,u,v} ℂ G, A.HasFiniteLength → A.IsAdmissible)
    (X : SmoothRep.{0,u,v} ℂ G) (hX : X.HasFiniteLength) :
    repLength X.contragredient.representation = repLength X.representation := by
  induction hn : repLength X.representation using WellFoundedLT.induction generalizing X with
  | ind n ih =>
    cases subsingleton_or_nontrivial X with
    | inl h =>
      rw [← hn, repLength_eq_zero_iff.mpr h]
      apply repLength_eq_zero_iff.mpr
      change Subsingleton (SmoothDual X.representation)
      infer_instance
    | inr h =>
      obtain ⟨Q, hQ, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hX
      let K := (hom q).ker
      let j := X.subtype K
      have hj := subtype_injective X K
      have he : LinearMap.range (hom j).toLinearMap = LinearMap.ker (hom q).toLinearMap :=
        Submodule.range_subtype _
      have hlen := hn.symm.trans (repLength_eq_add_of_exact (hom j) (hom q) hj hq he)
      have hK : (X.subrepresentation K).HasFiniteLength :=
        Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective j hj hX
      have hlt : repLength (X.subrepresentation K).representation < n := by
        rw [hlen, repLength_eq_one_iff.mpr hQ]
        have hf : repLength (X.subrepresentation K).representation ≠ ⊤ :=
          Module.length_ne_top_iff.mpr hK
        simpa only [add_zero] using (ENat.add_lt_add_iff_left hf).mpr zero_lt_one
      have he' : Function.Exact (hom j) (hom q) :=
        (LinearMap.exact_iff (f := (hom j).toLinearMap) (g := (hom q).toLinearMap)).mpr he.symm
      obtain ⟨hi, hex, hs⟩ := smoothContragredientShortExact hc _ _ _
        (X.subrepresentation K).isSmooth X.isSmooth (hom j) (hom q) hj he' hq
      have hQ' := (isIrreducible_contragredient_iff hc Q
        (ha Q (hasFiniteLength_of_isIrreducible hQ))).mpr hQ
      have hadd := repLength_eq_add_of_exact (contragredientMap (hom q))
        (contragredientMap (hom j)) hi hs ((LinearMap.exact_iff (f :=
          (contragredientMap (hom q)).toLinearMap) (g :=
          (contragredientMap (hom j)).toLinearMap)).mp hex).symm
      refine hadd.trans ?_
      change repLength Q.contragredient.representation +
        repLength (X.subrepresentation K).contragredient.representation = n
      rw [ih _ hlt _ hK rfl, repLength_eq_one_iff.mpr hQ', hlen,
        repLength_eq_one_iff.mpr hQ, add_comm]

private theorem injective_of_finiteLength_mono
    {A B : (finiteLengthProperty.{u,v} G).FullSubcategory} (f : A ⟶ B) [Mono f] :
    Function.Injective (hom f.hom) := by
  let S := (hom f.hom).ker
  let K : (finiteLengthProperty.{u,v} G).FullSubcategory := ⟨A.obj.subrepresentation S,
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective
      (A.obj.subtype S) (subtype_injective _ _) A.property⟩
  let j : K ⟶ A := ObjectProperty.homMk (A.obj.subtype S)
  let z : K ⟶ A := ObjectProperty.homMk 0
  have h : j = z := by
    apply (cancel_mono f).mp
    apply ObjectProperty.hom_ext
    apply hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change hom f.hom x.val = hom f.hom 0
    rw [map_zero]
    exact x.property
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact congrArg (fun g : K ⟶ A => hom g.hom (⟨x, hx⟩ : S.toSubmodule)) h

/-- A monomorphism in the full finite-length category between objects of
equal length is invertible. -/
theorem isIso_of_finiteLength_mono {A B : (finiteLengthProperty.{u,v} G).FullSubcategory}
    (f : A ⟶ B) [Mono f]
    (hlen : repLength A.obj.representation = repLength B.obj.representation) :
    IsIso f := by
  have hi := injective_of_finiteLength_mono f
  let l := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f.hom)
  have he := Module.length_eq_add_of_exact l (LinearMap.range l).mkQ hi
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range l)
  have hz : Module.length (MonoidAlgebra ℂ G)
      (B.obj.representation.asModule ⧸ LinearMap.range l) = 0 := by
    have hf : repLength A.obj.representation ≠ ⊤ := Module.length_ne_top_iff.mpr A.property
    apply ENat.add_right_injective_of_ne_top hf
    dsimp only
    rw [add_zero]
    exact he.symm.trans hlen.symm
  have hs : Function.Surjective l :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
      (Module.length_eq_zero_iff.mp hz))
  have : Mono f.hom := (mono_iff_injective f.hom).mpr hi
  have : Epi f.hom := (epi_iff_surjective f.hom).mpr hs
  exact (ObjectProperty.isIso_hom_iff f).mp (isIso_of_mono_of_epi f.hom)

/-- For a faithful contravariant endofunctor preserving length, the unit
of a right self-adjunction gives a bidual isomorphism. -/
def finiteLengthDualUnitIso (H : (finiteLengthProperty.{u,v} G).FullSubcategoryᵒᵖ ⥤
      (finiteLengthProperty.{u,v} G).FullSubcategory) [H.Faithful] (a : H.rightOp ⊣ H)
    (hl : ∀ X, repLength (H.obj (.op X)).obj.representation = repLength X.obj.representation) :
    𝟭 _ ≅ H.rightOp ⋙ H := by
  have : ∀ X, IsIso (a.unit.app X) := fun X =>
    isIso_of_finiteLength_mono (a.unit.app X) ((hl (H.obj (.op X))).trans (hl X)).symm
  exact NatIso.ofComponents (fun X => asIso (a.unit.app X)) (fun f => a.unit.naturality f)

/-- A faithful length-preserving duality with a right self-adjunction is an
anti-equivalence on the full finite-length category. -/
def finiteLengthAntiEquivalence (H : (finiteLengthProperty.{u,v} G).FullSubcategoryᵒᵖ ⥤
      (finiteLengthProperty.{u,v} G).FullSubcategory) [H.Faithful] (a : H.rightOp ⊣ H)
    (hl : ∀ X, repLength (H.obj (.op X)).obj.representation = repLength X.obj.representation) :
    (finiteLengthProperty.{u,v} G).FullSubcategory ≌
      (finiteLengthProperty.{u,v} G).FullSubcategoryᵒᵖ :=
  Endoscopy.CoTempered.antiEquivalenceOfBidual H (finiteLengthDualUnitIso H a hl)

end Langlands.SmoothRep
