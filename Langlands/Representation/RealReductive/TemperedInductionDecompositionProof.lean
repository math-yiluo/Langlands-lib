import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.HilbertSubrepresentationDescentProof
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.NormalizedInductionCentralCharacterProof
import Langlands.Representation.RealReductive.TemperedInductionDecompositionStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.UnitaryFiniteLengthDecompositionProof
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof
import Langlands.Representation.RealReductive.ZeroLeviZeroGroupProof
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-!
# The finite decomposition of unitary tempered induction
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean
open Langlands.TraceFormula.IsotypicTrace (restrictAction restrictAction_irreducible)
open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section HilbertRestriction

variable {G : Type v} [Group G] [TopologicalSpace G]

private def restrictHilbert (π : HilbertRepresentation.{v, w} G)
    (W : Submodule ℂ π.Space) (hW : IsClosed (W : Set π.Space))
    (hInv : ∀ g, ∀ x ∈ W, π.action g x ∈ W) : HilbertRepresentation.{v, w} G := by
  letI : CompleteSpace W := completeSpace_coe_iff_isComplete.mpr hW.isComplete
  exact
    { Space := W
      action := restrictAction π.action W hInv
      continuous_action := by
        refine Continuous.subtype_mk ?_ _
        exact π.continuous_action.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) }

end HilbertRestriction

section HarishChandraCharacter

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem characterOfScalarAction (R : RealReductiveGroup 𝔸 G)
    {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : HasInfinitesimalCharacter dπ) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ := by
  let scalar : ℂ →ₐ[ℂ] Module.End ℂ V := Algebra.ofId ℂ (Module.End ℂ V)
  let e := AlgEquiv.ofInjectiveField scalar
  let restricted := ((envelopingAction dπ).comp R.envelopingCenter.val).codRestrict scalar.range
    (fun z => by
      obtain ⟨c, hc⟩ := h z.val z.property
      exact ⟨c, hc.symm⟩)
  refine ⟨e.symm.toAlgHom.comp restricted, fun z => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (restricted z))).symm

private theorem bundleInfinitesimalCharacter (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v, w} G) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (h : HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet χ) :
    ∃ X : GKModule.{u, v, w} R,
      X.IsOfHilbertRepresentation π ∧ X.HasInfinitesimalCharacter χ := by
  obtain ⟨ρ, dπ, hHC, hχ⟩ := h
  let X := GKModule.ofRepresentation π.toFrechet ρ dπ hHC
  exact ⟨X, ⟨ρ, dπ, hHC, LinearEquiv.refl ℂ X.Space,
    fun _ _ => rfl, fun _ _ => rfl⟩, hχ⟩

end HarishChandraCharacter

/-- Normalized induction at an imaginary exponent splits orthogonally into finitely
many irreducible tempered summands with the same central and infinitesimal characters. -/
theorem temperedInductionDecomposition :
    TemperedInductionDecompositionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P _ _ _ _ μM _ μG _ σ ν hconn hσirr hσtemp hν
  let induced := P.normalizedInduction σ ν
  have hR := connectedRealPointsInnerType 𝔸 G R hconn
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition 𝔸 G R P hR).2.2.1
  have hσunit : σ.IsUnitary := by
    intro m x y
    have hm : m ∈ P.zeroLevi.zeroGroup := by
      rw [zeroLeviZeroGroup 𝔸 G R P]
      exact Subgroup.mem_top m
    exact hσtemp.1 ⟨m, hm⟩ x y
  have hσadm : IsAdmissibleLC σ.toFrechet.action P.zeroLevi.maximalCompact :=
    P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hσirr hσunit
  have hσchar := irreducibleAdmissibleCharacters 𝔸 P.zeroLeviSubgroup P.zeroLevi
    σ.toFrechet hσirr hσadm
  obtain ⟨ωM, _, hωM⟩ := hσchar.1
  obtain ⟨ω, hω⟩ := normalizedInductionCentralCharacter 𝔸 G R P σ ν ωM hωM
  have hσHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet
  have hσscalar := (hσchar.2 _ _ hσHC).1 hM
  have : Nontrivial σ.toFrechet.Space := hσirr.1
  have : Nontrivial (harishChandraSpace P.zeroLevi σ.toFrechet) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun hbot => by
      have hclosed : IsClosed ((⊥ : Submodule ℂ σ.toFrechet.Space) : Set σ.toFrechet.Space) := by
        rw [Submodule.bot_coe]
        exact isClosed_singleton
      have hdense := topologicalClosure_harishChandraSpace P.zeroLevi σ.toFrechet
      rw [hbot, hclosed.submodule_topologicalClosure_eq] at hdense
      exact bot_ne_top hdense)
  obtain ⟨χM, hχM⟩ := characterOfScalarAction P.zeroLevi _ hσscalar
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ)
    (L := P.zeroLevi.lieAlgebra)
  obtain ⟨g, hT⟩ := P.zeroLevi.exists_thetaStableCartan_conj hM hX
  obtain ⟨H, e, _, _, hTC, _, _, _, _, hInf⟩ :=
    inducedInfinitesimalCharacter 𝔸 G R P hR _ hT
  obtain ⟨ΛM, hΛM⟩ := harishChandraParameterExistence _ _ hTC χM
  obtain ⟨Λ, χ, _, _, hχ⟩ := (hInf σ ΛM χM hΛM ⟨_, _, hσHC, hχM⟩).1 ν
  obtain ⟨ρ, dπ, hHC, hscalar⟩ := hχ
  have hunit : induced.IsUnitary := P.isUnitary_normalizedInduction σ ν hR hσunit hν
  have hadm : IsAdmissibleLC induced.toFrechet.action R.maximalCompact :=
    P.isAdmissible_normalizedInduction σ ν hσadm
  have hadmHC : IsAdmissibleGKModule ρ :=
    fun d τ hτ => finiteDimensional_gkIntertwiners R induced.toFrechet hadm hHC.1 d τ hτ
  have hlength :=
    ((infinitesimalCharacterFiniteLength.{u, v, max v w} 𝔸 G R hR χ).2
      _ ρ dπ hHC.2.2 hadmHC hscalar).1
  have htemp : IsTempered R induced μG :=
    unitaryInductionTempered 𝔸 G R P μM μG σ ν hR hσunit hσtemp hν
  obtain ⟨n, W, hW, horth, hspan⟩ :=
    unitaryFiniteLengthDecomposition 𝔸 G R induced ρ dπ hunit hadm hHC hlength
  let summand (i : Fin n) : HilbertRepresentation.{v, max v w} G :=
    restrictHilbert induced (W i) (hW i).1 (hW i).2.2.1
  let ι (i : Fin n) : (summand i).Space →ₗᵢ[ℂ] induced.Space := (W i).subtypeₗᵢ
  have hι (i : Fin n) (g' : G) (x : (summand i).Space) :
      ι i ((summand i).action g' x) = induced.action g' (ι i x) := rfl
  refine ⟨n, summand, ι, ω, χ, hι, ?_, ?_, hω,
    bundleInfinitesimalCharacter R induced χ ⟨ρ, dπ, hHC, hscalar⟩, ?_⟩
  · intro i j hij x y
    exact (horth hij).inner_eq x.property y.property
  · change (⨆ i, LinearMap.range (W i).subtype) = ⊤
    simpa only [Submodule.range_subtype] using hspan
  · intro i
    have : CompleteSpace (W i) := completeSpace_coe_iff_isComplete.mpr (hW i).1.isComplete
    have hirr : (summand i).IsIrreducible :=
      ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW i).2.1,
        restrictAction_irreducible induced.action (W i) (hW i).2.2.1 (hW i).2.2.2⟩
    have hd := hilbertSubrepresentationDescent 𝔸 G R (summand i) induced (ι i) (hι i)
    exact ⟨hirr, hd.1 μG htemp, hd.2.1 ω hω,
      bundleInfinitesimalCharacter R (summand i) χ (hd.2.2 χ ⟨ρ, dπ, hHC, hscalar⟩)⟩

end Langlands.RealReductive
