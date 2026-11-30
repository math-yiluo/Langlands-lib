import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedCharacter.CompactDomination
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Representation.Plancherel.CompactInductionGeneration
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Restriction of good twisted trace forms to a block Levi -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory Induction TopologicalSpace

universe u v z w

section Carriers

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SeparableSpace G]

private theorem exists_finiteLength_smoothRep_equiv_of_separable
    (A : SmoothRep.{0,v,w} ℂ G) (hA : A.HasFiniteLength) :
    ∃ B : SmoothRep.{0,v,z} ℂ G, Nonempty (A.representation.Equiv B.representation) := by
  classical
  obtain ⟨r, x, hx⟩ := Plancherel.exists_orbit_generators A hA
  let S := Set.range fun y : G × Fin r => A.representation y.1 (x y.2)
  have hS : S = ⋃ i, Set.range (fun g => A.representation g (x i)) := by
    ext y
    constructor
    · rintro ⟨⟨g, i⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, g, rfl⟩
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨i, g, rfl⟩
      exact ⟨⟨g, i⟩, rfl⟩
  have hCount : S.Countable := by
    rw [hS]
    exact Set.countable_iUnion (fun i => countable_range_orbit (A.isSmooth (x i)))
  have hSpan : Submodule.span ℂ S = ⊤ := top_unique fun y _ => hx y
  obtain ⟨b, hb, hbSpan, hLine⟩ := exists_linearIndependent ℂ S
  let : Countable b := (hCount.mono hb).to_subtype
  let basis : Module.Basis b ℂ A :=
    Module.Basis.mk hLine (le_of_eq (by rw [Subtype.range_coe, hbSpan, hSpan]))
  let e : A ≃ₗ[ℂ] (Shrink.{z} b →₀ ℂ) :=
    basis.repr.trans (Finsupp.domLCongr (equivShrink.{z} b))
  let φ := transportRepresentationEquiv A.representation e
  exact ⟨SmoothRep.of (transportRepresentation A.representation e)
    (isSmooth_of_surjective φ.toIntertwiningMap e.surjective A.isSmooth), ⟨φ⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SeparableSpace G] in
private theorem irreducible_finiteLength {X : Type w} [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ G X) (hirr : π.IsIrreducible) :
    IsFiniteLength ℂ[G] π.asModule := by
  let : IsSimpleModule ℂ[G] π.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule π).mp hirr
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

variable {X : Type w} {Y : Type z} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G X} {π : Representation ℂ G Y}

private def transportTwistingEquiv (θ : MulAut G) (e : ρ.Equiv π)
    (A : ρ.Equiv (ρ.comp θ.toMonoidHom)) :
    π.Equiv (π.comp θ.toMonoidHom) :=
  (e.symm.trans A).trans
    (Representation.Equiv.mk e.toLinearEquiv (fun g => e.isIntertwining' (θ g)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SeparableSpace G] in
private theorem transportTwistingEquiv_apply (θ : MulAut G) (e : ρ.Equiv π)
    (A : ρ.Equiv (ρ.comp θ.toMonoidHom)) (x : X) :
    transportTwistingEquiv θ e A (e x) = e (A x) := by
  change e (A (e.symm (e x))) = _
  rw [e.symm_apply_apply]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] (θ : MulAut G)

private theorem compactlyDominatedFunctional_changeUniverse
    (Φ : Module.Dual ℂ (Distribution G))
    (hΦ : IsCompactlyDominatedFunctional.{v,z} θ μ Φ) :
    IsCompactlyDominatedFunctional.{v,w} θ μ Φ := by
  obtain ⟨K, hK, hVan⟩ := hΦ
  refine ⟨K, hK, ?_⟩
  intro V _ _ π hπ hIrr hFix A
  obtain ⟨R, hR, ⟨e⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{v,w,z}
    (SmoothRep.of π hπ.1) hIrr
  have hRAdm := isAdmissible_of_equiv e hπ
  let A' := transportTwistingEquiv θ e A
  have he := twistedDistribution_eq_of_equivariant μ _ hπ _ hRAdm A.toLinearMap A'.toLinearMap
    e.toLinearEquiv (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
    (fun x => (transportTwistingEquiv_apply θ e A x).symm)
  have hRFix : fixedVectors R.representation K.toSubgroup = ⊥ := by
    by_contra h
    exact ((fixedVectors_ne_bot_iff_of_equiv e K.toSubgroup).mpr h) hFix
  rw [he]
  exact hVan R R.representation hRAdm hR hRFix A'

end Carriers

section Transfer

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  [Algebra F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
  {n : ℕ} (B C : BlockShape n)
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
  [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
  [SeparableSpace (C.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure] (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]

private theorem inductionTransfer_of_finiteLength
    (CT : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.Levi E))
    (hCT : IsLeviInductionTransfer.{u,v,z} σ B μ C ν CT)
    {X : Type w} [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (C.Levi E) X)
    (hΞ : IsAdmissible Ξ) (hFin : IsFiniteLength ℂ[C.Levi E] Ξ.asModule)
    (A : Ξ.Equiv (Ξ.comp (leviAut σ C).toMonoidHom))
    (hI : IsAdmissible (smoothInduced (relParabolic E B C) (Ξ.comp (relProjection E B C)))) :
    twistedDistribution ν Ξ hΞ A.toLinearMap ∘ₗ CT =
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C Ξ A).toLinearMap := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_finiteLength_smoothRep_equiv_of_separable.{v,z,w}
    (SmoothRep.of Ξ hΞ.1) hFin
  let ρ := Y.representation
  let A' := transportTwistingEquiv (leviAut σ C) e A
  let P := relParabolic E B C
  let p := relProjection E B C
  let ep : Representation.Equiv (Ξ.comp p) (ρ.comp p) :=
    Representation.Equiv.mk e.toLinearEquiv (fun g => e.isIntertwining' (p g))
  let eI := smoothInducedEquiv P ep
  have hY := isAdmissible_of_equiv e hΞ
  have hI' := isAdmissible_of_equiv eI hI
  have htr := twistedDistribution_eq_of_equivariant ν _ hΞ _ hY A.toLinearMap A'.toLinearMap
    e.toLinearEquiv (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
    (fun x => (transportTwistingEquiv_apply (leviAut σ C) e A x).symm)
  have htrI := twistedDistribution_eq_of_equivariant μ _ hI _ hI'
    (relInducedSigmaIntertwiner σ B C Ξ A).toLinearMap
    (relInducedSigmaIntertwiner σ B C ρ A').toLinearMap
    eI.toLinearEquiv (fun g x => eI.toIntertwiningMap.isIntertwining _ _ g x) (by
      intro f
      apply Subtype.ext
      apply Subtype.ext
      funext g
      change e (A (eval P (Ξ.comp p) f ((leviAut σ B).symm g))) =
        A' (e (eval P (Ξ.comp p) f ((leviAut σ B).symm g)))
      exact (transportTwistingEquiv_apply (leviAut σ C) e A _).symm)
  rw [htr, htrI]
  exact hCT Y ρ hY A' hI'

end Transfer

set_option maxHeartbeats 1000000 in
/-- Compact domination and induced-family regularity are preserved by restriction. -/
theorem twistedLeviGoodRestriction : TwistedLeviGoodRestrictionStatement.{u,v,z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : ∀ D : BlockShape n, MeasurableSpace (D.Levi E) := fun _ => borel _
  let : ∀ D : BlockShape n, BorelSpace (D.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ D : BlockShape n, T2Space (D.Levi E) := levi_t2Space_of_finite F E
  let : ∀ D : BlockShape n, LocallyCompactSpace (D.Levi E) :=
    levi_locallyCompactSpace_of_finite F E
  let : ∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  let : ∀ D : BlockShape n, SecondCountableTopology (D.Levi E) := fun D => by
    let : ∀ i, SecondCountableTopology (GeneralLinear (D.size i) E) :=
      fun i => LocalFieldTopology.generalLinear_secondCountableTopology E (D.size i)
    infer_instance
  intro B C hCB μ _ ν _ CT hCT Φ hc hr
  constructor
  · let := compactSpace_relParabolic_quotient (E := E) B C
    refine compactlyDominatedFunctional_comp_induction.{v,v,z} μ (leviAut σ B)
      ν (leviAut σ C) (continuous_leviAut σ B) (continuous_leviAut_symm σ B)
      (relParabolic E B C) (leviAut_mem_relParabolic_iff σ B C)
      (relProjection E B C) (isOpenMap_relProjection hCB) (relProjection_leviAut σ B C)
      (Module.Dual.transpose CT) ?_ Φ
      (compactlyDominatedFunctional_changeUniverse.{v,z,max v z} μ (leviAut σ B) Φ hc)
    intro X _ _ Ξ hΞ hIrr A
    have hI := relInduced_isAdmissible hCB Ξ hΞ
    exact ⟨hI, relInduced_finiteLength hCB Ξ hΞ.1 (irreducible_finiteLength Ξ hIrr),
      hCT X Ξ hΞ A hI⟩
  · intro D hDC X _ _ Ξ hΞ hirr A
    obtain ⟨s, c, hReg⟩ := hr D (hDC.trans hCB) X Ξ hΞ hirr A
    refine ⟨s, c, ?_⟩
    intro ψ hψ hInv hI
    let Ξψ := twist ψ Ξ
    let Aψ := twistTwistedIntertwiner (leviAut σ D) ψ hInv A
    have hΞψ := (isAdmissible_twist_iff ψ Ξ hψ.isOpen_ker).mpr hΞ
    let induced := smoothInduced (relParabolic E C D) (Ξψ.comp (relProjection E C D))
    let inducedTwist := relInducedSigmaIntertwiner σ C D Ξψ Aψ
    have hLength := relInduced_finiteLength hDC Ξψ hΞψ.1
      ((finiteLength_twist_iff ψ Ξ).mpr (irreducible_finiteLength Ξ hirr))
    have hIter := relInduced_isAdmissible hCB induced hI
    have hDirect := relInduced_isAdmissible (hDC.trans hCB) Ξψ hΞψ
    have hTransfer := inductionTransfer_of_finiteLength.{u,v,z,max v z} σ B C μ ν CT hCT
      induced hI hLength inducedTwist hIter
    let e := relInductionStagesEquiv hCB hDC Ξψ
    have hTrace := twistedDistribution_eq_of_equivariant μ _ hIter _ hDirect
      (relInducedSigmaIntertwiner σ B C induced inducedTwist).toLinearMap
      (relInducedSigmaIntertwiner σ B D Ξψ Aψ).toLinearMap e.toLinearEquiv
      (fun g x => e.toIntertwiningMap.isIntertwining _ _ g x)
      (relInductionStagesEquiv_twist σ hCB hDC Ξψ Aψ)
    change Φ (twistedDistribution ν induced hI inducedTwist.toLinearMap ∘ₗ CT) = _
    rw [hTransfer, hTrace]
    exact hReg ψ hψ hInv hDirect

end Langlands.BaseChange.TwistedLeviPaleyWiener
