import Langlands.Covering.KazhdanPatterson.KPRankTwoMeticQuotient
import Langlands.Representation.IsotypicRestriction
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.HarmonicAnalysis CompactSplitting

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem map_to_type {G U V W : Type} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G U) (π : Representation ℂ G V) (σ : Representation ℂ G W)
    [π.IsIrreducible] (h : isotypicPart π σ = ⊤)
    (f : τ.IntertwiningMap σ) (hf : f.toLinearMap ≠ 0) :
    ∃ g : τ.IntertwiningMap π, g ≠ 0 := by
  let m := Representation.IntertwiningMap.equivLinearMapAsModule τ σ f
  have hm (x : τ.asModule) : m x ∈ isotypicModulePart π σ := by
    change σ.asModuleEquiv.symm (f (τ.asModuleEquiv x)) ∈ _
    rw [← mem_isotypicPart_iff_modulePart, h]
    exact Submodule.mem_top
  let u := m.codRestrict (isotypicComponent (_root_.MonoidAlgebra ℂ G) σ.asModule π.asModule) hm
  have hi := IsIsotypicOfType.isotypicComponent (_root_.MonoidAlgebra ℂ G) σ.asModule π.asModule
  obtain ⟨ι, ⟨e⟩⟩ := hi.linearEquiv_finsupp
  by_contra! hz
  apply hf
  apply LinearMap.ext
  intro x
  suffices hu : u (τ.asModuleEquiv.symm x) = 0 from congrArg Subtype.val hu
  apply e.injective
  rw [map_zero]
  ext i
  let l := (Finsupp.lapply i).comp (e.toLinearMap.comp u)
  exact DFunLike.congr_fun (hz ((Representation.IntertwiningMap.equivLinearMapAsModule τ π).symm l)) x

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

attribute [local instance] localRealizationRationalAddCommGroup
  localRealizationContinuousAddCommGroup localRealizationSmoothAddCommGroup
  localRealizationFormsAddCommGroup LocalRealization.localRealizationSpaceAddCommGroup

local instance refinementStable {n : ℕ} : AddCommGroup (StableAutomorphicFunctions K n) :=
  Submodule.addCommGroup _

local instance refinementSpace {n : ℕ} (S : OperatorRealization K n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1300000 in
private theorem exists_generic_component (S : CuspidalOperatorRealization K 1)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (FiniteLocalGL K 2 v) V) (ψ : UnitaryAdditiveCharacter (FiniteCompletion K v)),
      IsCuspidalRealizationLocalComponent S v π ∧ Whittaker.IsGeneric ψ 1 π := by
  obtain ⟨A, hAI, hAA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K 1 S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hAI hAA
  let L := P.localComponent v
  have hne : CuspidalWhittaker.localCharacter K v ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := CuspidalWhittaker.exists_localCharacter_ne_one K v
    exact ht (by rw [h, AddChar.one_apply])
  obtain ⟨ℓ, hℓ, heq⟩ := CuspidalWhittaker.exists_localWhittakerFunctional L
    (P.localComponent_isCuspidal v) (P.localComponent_ne_bot v)
  let Fv := CompletionPadic.padicField v
  let T := Fv.canonicalTopologicalData
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists Fv T
  have hg := L.isGeneric_of_integerTrivial_character (hP v).1 (hP v).2
    (CuspidalWhittaker.localCharacter K v) hne
    (fun _ hx => CuspidalWhittaker.localCharacter_eq_one K hx) ℓ hℓ heq ψ
  let gen (t : TopologicalSpace (FiniteCompletion K v)) : Prop :=
    letI := t
    ∃ χ : UnitaryAdditiveCharacter (FiniteCompletion K v), Whittaker.IsGeneric χ 1 L.representation
  have hc : gen T.topology := ⟨ψ, hg⟩
  obtain ⟨χ, hχ⟩ := (congrArg gen (CompletionPadic.completion_topology_eq v)).mpr hc
  refine ⟨L.Space, _, _, L.representation, χ, ⟨?_, P.localComponent_isotypicPart_eq_top v⟩, hχ⟩
  let i := S.realization.localSubspaceInclusion v L (P.localComponent_le_full v)
  refine ⟨i, fun hi => ?_⟩
  obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_ne_zero_of_ne_bot L (P.localComponent_ne_bot v)
  apply hx
  apply S.realization.localSubspaceInclusion_injective v L (P.localComponent_le_full v)
  change i.toLinearMap x = i.toLinearMap 0
  rw [hi, LinearMap.zero_apply, LinearMap.zero_apply]

/-- In rank two every metic local component of a cuspidal realization has an
irreducible metic witness over the specified model of the completion. -/
def KPRankTwoMeticComponentRefinementStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) (S : CuspidalOperatorRealization K 1) (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    Continuous ev → Continuous ev.symm → IsKPMeticLocalComponent n S v ev →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion) V),
        IsCuspidalRealizationLocalComponent S v
            (MonoidHom.comp π (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
          IsKPMeticRepresentation n π ∧ π.IsIrreducible

set_option maxHeartbeats 1500000 in
theorem kpRankTwoMeticComponentRefinement : KPRankTwoMeticComponentRefinementStatement := by
  rintro K _ _ _ n S v ev he he' ⟨U, hU, mU, τ, ⟨⟨f, hf⟩, _⟩, hm⟩
  obtain ⟨V, hV, mV, π, ψ, hloc, hg⟩ := exists_generic_component S v
  have hi := hg.1
  let a := Matrix.GeneralLinearGroup.map (n := Fin 2) ev.toRingHom
  let b := Matrix.GeneralLinearGroup.map (n := Fin 2) ev.symm.toRingHom
  have hba (x) : b (a x) = x := by ext i j; simp [a, b]
  have hab (x) : a (b x) = x := by ext i j; simp [a, b]
  obtain ⟨g, hg0⟩ := map_to_type (τ.comp a) π _ hloc.2 f hf
  let π' := π.comp b
  have hgen := TraceFormula.isGeneric_of_ringEquiv ev.symm he' he π π' (fun _ => rfl) ψ hg
  refine ⟨V, hV, mV, π', ?_, ?_, hgen.1⟩
  · have hcomp : π'.comp a = π := MonoidHom.ext fun x => congrArg π (hba x)
    change IsCuspidalRealizationLocalComponent S v (π'.comp a)
    rwa [hcomp]
  · let g' : τ.IntertwiningMap π' := ⟨g.toLinearMap, fun x => by
      have hx := g.isIntertwining' (b x)
      change g.toLinearMap ∘ₗ τ (a (b x)) = π' x ∘ₗ g.toLinearMap at hx
      rwa [hab] at hx⟩
    have : CharZero (HeightOneSpectrum.adicAbv K v).Completion := by
      constructor
      intro a b h
      exact Nat.cast_injective (R := FiniteCompletion K v) (by simpa using congrArg ev.symm h)
    refine kpRankTwoMeticQuotient _ n _ U V τ π' hm hgen g' ?_
    intro hz
    apply hg0
    ext x
    exact DFunLike.congr_fun hz x

end Langlands.KazhdanPatterson
