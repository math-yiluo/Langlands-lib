import Langlands.Endoscopy.CoTempered.AubertLeviSlice
import Langlands.Endoscopy.CoTempered.AubertLeviEvaluation
import Langlands.Representation.Smooth.Factorization.CyclicExtractionProof
import Langlands.Representation.Tensor.ProductFiltration

/-! # Recovering the supercuspidal GL factor of a Levi Aubert term -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear WeylBranchPieces Aubert Aubert.General FiniteTensorFiltration

universe u v

open TwoFactorExistence in
/-- Factorization with prescribed first factor, using its embedding to choose the
subrepresentation for the multiplicity space construction. -/
theorem factor_of_embedding {A H : Type u} [Group A] [Group H]
    [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup A] [IsTopologicalGroup H]
    {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (X : Representation ℂ (A × H) V) (ρ : Representation ℂ A W)
    (hi : X.IsIrreducible) (ha : IsAdmissible X) (hr : ρ.IsIrreducible) (had : IsAdmissible ρ)
    (i : ρ.IntertwiningMap (X.comp (MonoidHom.inl _ H))) (hin : Function.Injective i) :
    ∃ σ : SmoothRep.{0,u,v} ℂ H, σ.IsIrreducible ∧ σ.IsAdmissible ∧
      Nonempty (X.Equiv (Representation.tprod (ρ.comp (MonoidHom.fst A H))
        (σ.representation.comp (MonoidHom.snd A H)))) := by
  let U : Subrepresentation (TwoFactorExistence.first X) := i.range
  let d : ρ.Equiv U.toRepresentation := Classification.JuxtaposedShuffle.rangeEquivOfInjective i hin
  have hUi : U.toRepresentation.IsIrreducible := CyclicExtraction.irreducible_of_equiv d hr
  have hUa := isAdmissible_of_equiv d had
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) ρ.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let x := d w
  have hx : x ≠ 0 := fun h => hw (d.injective (h.trans (map_zero d).symm))
  obtain ⟨K, hK⟩ := isSmooth_first ha.1 x.1
  have hS : ∀ f : U.toRepresentation.IntertwiningMap U.toRepresentation,
      ∃ c : ℂ, f = c • Representation.IntertwiningMap.id U.toRepresentation :=
    fun f => (admissibleSchur_scalarEndomorphism U.toRepresentation hUa hUi f).exists
  have hσ := isAdmissible_multRep U ha hx K hK
  have hsurj := eval_surjective U x (subtypeHom U) (fun hz => hx (Subtype.ext hz))
  let r := Representation.IntertwiningMap.ofBijective (evalHom U) ⟨eval_injective U hS, hsurj⟩
  exact ⟨SmoothRep.of (multRep U) hσ.1, isIrreducible_multRep U hS hx, hσ,
    ⟨r.symm.trans (tprodCongr (compCongr d.symm (MonoidHom.fst A H))
      (Representation.Equiv.refl _))⟩⟩

/-- The support implication for one normalized term. -/
theorem cuspidalTerm : CuspidalTermStatement.{u,v} := by
  intro E _ T n hn G H _ _ _ _ _ _ _ _ _ _
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro e P M U h hU hδ hb X ρ hi ha hr hc had hs
  let Y := (inductionJacquetFunctor.{u,v} h hU).obj X
  have hYa := isAdmissible_comp_continuousMulEquiv Y.representation e.symm had
  obtain ⟨i, hin⟩ := cuspidal_embedding_prod T hn _ ρ.representation hYa hr hc hs
  have hterm : ∃ f : ρ.representation.IntertwiningMap
      ((SubgroupTransition.term P U h.le_normalizer X.representation).comp (first e)),
      Function.Injective f := by
    unfold SubgroupTransition.term
    rw [← inducingRepresentation_jacquet_eq h hU hδ X]
    exact ⟨i, hin⟩
  obtain ⟨f, hf⟩ := hterm
  obtain ⟨hnosplit, hsub⟩ := term_subquotient e h.le_normalizer X.representation ρ.representation
    h.unipotent_le hb hr hc f hf
  have hXa := isAdmissible_comp_continuousMulEquiv X.representation e.symm ha
  have hXi := (isIrreducible_comp_continuousMulEquiv_iff X.representation e.symm).mpr hi
  obtain ⟨j, hj⟩ := cuspidal_embedding_prod T hn _ ρ.representation hXa hr hc hsub
  obtain ⟨σ, hσ, hσa, ⟨r⟩⟩ := factor_of_embedding _ ρ.representation hXi hXa hr hc.1 j hj
  exact ⟨hnosplit, σ, hσ, hσa,
    ⟨(compSymmComp X.representation e.symm.toMulEquiv).symm.trans (compCongr r e.toMonoidHom)⟩⟩

end Langlands.Endoscopy.CoTempered.AubertLevi
