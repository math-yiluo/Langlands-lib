import Langlands.Endoscopy.CoTempered.StarTableQuotient
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Endoscopy.CoTempered.StarCuspidalSliceProof
import Langlands.Endoscopy.CoTempered.StarProductQuotientProof
import Langlands.Endoscopy.CoTempered.TableOccurs
import Langlands.Representation.Filtration.LengthCriterionProof
import Langlands.Representation.Filtration.SimpleMapMultiplicityDetectionProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear WeylBranchPieces
open scoped TensorProduct
universe t v k i g r o u

namespace StarTableQuotient
open TensorMultiplicity

section Transport
variable {M G H : Type*} [Group M] [Group G] [Group H] [TopologicalSpace M]
  [TopologicalSpace G] [TopologicalSpace H] (e : M ≃ₜ* G × H)
  (J : SmoothRep.{0,_,r} ℂ M) (ρ : SmoothRep.{0,_,r} ℂ G) (τ : SmoothRep.{0,_,r} ℂ H)

/-- Project a tensor constituent onto its simple first factor after transport. -/
theorem project (hi : ρ.IsIrreducible) (ht : τ.IsIrreducible)
    (hs : IsSubquotient J.representation
      ((outerTensor ρ.representation τ.representation).comp e.toMonoidHom)) :
    IsSubquotient (restrictLeft (SmoothRep.pullback e.symm J).representation) ρ.representation := by
  classical
  let j := e.symm.toMonoidHom.comp (MonoidHom.inl G H)
  apply (hs.comp j).trans
  have hirr : ρ.representation.IsIrreducible := hi
  obtain ⟨v, hv⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hi
  obtain ⟨w, hw⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible ht
  obtain ⟨i, hi'⟩ := exists_coefficient_ne_zero ρ.representation (tmul_ne_zero hv hw)
  let p := coefficient ρ.representation (Module.Free.chooseBasis ℂ τ) i
  let f : Representation.IntertwiningMap
      (((outerTensor ρ.representation τ.representation).comp e.toMonoidHom).comp j)
      ρ.representation :=
    { toLinearMap := p.toLinearMap
      isIntertwining' := fun g => by
        change p.toLinearMap.comp ((outerTensor ρ.representation τ.representation)
          (e (e.symm (g, 1)))) = _
        rw [e.apply_symm_apply]
        simpa [outerTensor, Representation.tprod_apply, Representation.trivial]
          using p.isIntertwining' g }
  apply IsSubquotient.of_surjective f
  apply (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right
  intro h
  exact hi' (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h) (v ⊗ₜ w))

/-- Return to the table Levi and replace the residual representation by its model. -/
theorem transport {τ' : SmoothRep.{0,_,r} ℂ H} (d : τ.representation.Equiv τ'.representation)
    (f : (SmoothRep.pullback e.symm J).representation.IntertwiningMap
      (outerTensor ρ.representation τ.representation)) (hf : Function.Surjective f) :
    ∃ q : J.representation.IntertwiningMap
      (show Representation ℂ M (TensorProduct ℂ ρ τ') from
        (outerTensor ρ.representation τ'.representation).comp e.toMonoidHom), Function.Surjective q := by
  let E : (outerTensor ρ.representation τ.representation).Equiv
      (outerTensor ρ.representation τ'.representation) :=
    Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ ρ) d.toLinearEquiv)
      (fun g => TensorProduct.ext' fun x b => by
        simp [outerTensor, Representation.tprod_apply, d.isIntertwining])
  let p := E.toIntertwiningMap.comp f
  refine ⟨{ toLinearMap := p.toLinearMap, isIntertwining' := ?_ }, E.surjective.comp hf⟩
  intro m
  have h := p.isIntertwining' (e m)
  change p.toLinearMap.comp (J.representation (e.symm (e m))) = _ at h
  rw [e.symm_apply_apply] at h
  exact h

end Transport

/-- Use the representative selected for the residual irreducible class. -/
theorem model (L : LocalGroup.{g}) (τ : SmoothRep.{0,g,r} ℂ L.X) (ha : IsAdmissible τ.representation)
    (hi : τ.IsIrreducible) : ∃ b : L.Irr.{g,r}, Nonempty (τ.representation.Equiv
      (L.model b).representation) := by
  let c := SmoothRep.irreducibleIsoClass τ hi
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
  exact ⟨⟨c, isAdmissible_of_equiv e.symm ha⟩, ⟨e.symm⟩⟩

end StarTableQuotient
open StarTableQuotient

theorem starTableQuotient : StarTableQuotientStatement.{t,v,k,i,g,r,o,u} := by
  intro V _ _ K B E _ T
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro H H' n L hn π ρ a hJ hi hc m hm h
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let J := jacquet L π
  let W := SmoothRep.pullback L.equiv.symm J
  let R := B.Y.group H'
  change HasJordanHolderMultiplicity J.obj (Rep.of (tensor L ρ (R.model a))) m at h
  have hfin : J.HasFiniteLength := by
    obtain ⟨l, s, hs, _⟩ := h
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
      (show HasCompositionSeriesLength J.obj l from ⟨s, hs⟩)
  have hWfin : W.HasFiniteLength :=
    SmoothRep.pullbackFunctor_preservesFiniteLength L.equiv.symm J hfin
  have hW : IsAdmissible W.representation :=
    isAdmissible_comp_continuousMulEquiv _ L.equiv.symm hJ
  have hocc := project L.equiv J ρ (R.model a) hi a.val.exists_eq.choose_spec.choose
    (isSubquotient_of_positive_multiplicity h hm)
  have hq := starCuspidalSlice T hn W.representation ρ.representation hW hi hc hocc
  obtain ⟨τ, hτ, hτi, f, hf⟩ := starProductQuotient W ρ hWfin hW hc.1 hi hq
  obtain ⟨b, ⟨d⟩⟩ := model R τ hτ hτi
  obtain ⟨q, hq'⟩ := transport L.equiv J ρ τ d f hf
  refine ⟨b, ⟨q, hq'⟩, ?_⟩
  intro l hl
  change HasJordanHolderMultiplicity J.obj (Rep.of (tensor L ρ (R.model b))) l at hl
  have ht : (tensor L ρ (R.model b)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ L.equiv).mpr
      ((admissibleExternalTensor _ _ _ _ ρ.representation (R.model b).representation
        hc.1 b.property).2 hi b.val.exists_eq.choose_spec.choose)
  apply SimpleMapMultiplicityDetectionProof.positive_of_simple_map ht l hl
  refine Or.inr ⟨q, ?_⟩
  intro he
  obtain ⟨x, hx⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hi
  obtain ⟨y, hy⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible
    b.val.exists_eq.choose_spec.choose
  obtain ⟨v, hv⟩ := hq' (x ⊗ₜ[ℂ] y)
  have hxy : x ⊗ₜ[ℂ] y ≠ 0 := TensorMultiplicity.tmul_ne_zero hx hy
  apply hxy
  rw [← hv, he]
  rfl

end Langlands.Endoscopy.CoTempered
