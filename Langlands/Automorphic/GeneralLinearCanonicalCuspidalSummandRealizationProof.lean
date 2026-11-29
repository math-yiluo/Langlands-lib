import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationStatement
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearQuotientJointRecovery
import Langlands.Global.GeneralLinearLocalInclusionComparison

/-! # Cuspidal summand realizations on the canonical general linear quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open GroupSchemeFunctions PositiveRealTorus RestrictionSplitCentre AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "m" => GeneralLinearGroupPoints.adelicHomeomorph F n

local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "J" => canonicalL2Equiv F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG

local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _

/-- Under matrix coordinates the canonical local right action translates by insertion of the
same finite local matrix. -/
private theorem canonicalL2LocalAction_apply (p : Global.FinitePlace F)
    (g : FiniteLocalGL F n p) (x : H) :
    canonicalL2LocalAction F r p g x =
      π ((m).symm (AdelicGL.ofFinite F n (FiniteAdelicGL.localInclusion F n p g))) x := by
  let a := (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
    (placeCompletion F (.inr p))).symm g
  have ha : TraceFormula.localGLHomeomorph F n (.inr p) a = g :=
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (placeCompletion F (.inr p))).apply_symm_apply g
  have heq : ofPlace F G (.inr p) a =
      (m).symm (AdelicGL.ofFinite F n (FiniteAdelicGL.localInclusion F n p g)) := by
    apply (m).injective
    rw [(m).apply_symm_apply, GeneralLinearGroupPoints.adelicHomeomorph_ofPlace F n p a, ha]
  change π (ofPlace F G (.inr p) a) x = _
  rw [heq]

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 1600000 in
/-- Every irreducible summand contained in canonical cuspidal `L²` is the closure of a
faithful map sending forms to their canonical classes and intertwining the finite local actions. -/
private theorem canonicalCuspidalSummandRealization (P : Submodule ℂ H)
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation π P) (hP : P ≤ Cusp) :
    ∃ (S : CuspidalOperatorRealization F r) (j : S.Space →ₗ[ℂ] H),
      Function.Injective j ∧ (∀ f, IsCanonicalGeneralLinearFormClass F r (j f) (S.realization.toContinuous f)) ∧
      (LinearMap.range j).topologicalClosure = P ∧
      ∀ (p : Global.FinitePlace F) (g : FiniteLocalGL F n p) (f : S.Space),
        j (S.realization.localRepresentation p g f) = canonicalL2LocalAction F r p g (j f) := by
  let hs := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let C := fullAEL2CuspidalSubmodule F G parabolicDynamic hG T i hi I e hs.1.2
  let ρ := fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG T i hi I e hs.1.2
  let L : C →ₗᵢ[ℂ] H := (J).toLinearIsometry.comp C.subtypeₗᵢ
  have hLj (a : AdelicGroupPoints F G) (x : C) : L (ρ a x) = π a (L x) :=
    canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG
      (haarQuotientMeasureRightInvariant F G T i hi I e hs.1.2) a x.val
  have hclosed := L.isometry.isClosedEmbedding
  let W := P.comap L.toLinearMap
  have hWR : W.map L.toLinearMap = P := by
    apply Submodule.map_comap_eq_self
    intro x hx
    have hx' := (mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter
      parabolicDynamic hG x).mp (hP hx)
    let y : C := ⟨(J).symm x, hx'⟩
    exact ⟨y, (J).apply_symm_apply x⟩
  have hW0 : W ≠ ⊥ := by
    intro h
    exact hirr.2.1 (by rw [← hWR, h, Submodule.map_bot])
  have hWclosed : IsClosed (W : Set C) := hirr.1.preimage L.continuous
  have hWInv (a : AdelicGroupPoints F G) (x : C) (hx : x ∈ W) : ρ a x ∈ W := by
    change L (ρ a x) ∈ P
    rw [hLj]
    exact hirr.2.2.1 _ _ hx
  have hWMin (U : Submodule ℂ C) (hle : U ≤ W) (hcU : IsClosed (U : Set C))
      (hU : ∀ a, ∀ x ∈ U, ρ a x ∈ U) : U = ⊥ ∨ U = W := by
    have hsub : U.map L.toLinearMap ≤ P := hWR ▸ Submodule.map_mono hle
    have hcU' : IsClosed (U.map L.toLinearMap : Set H) := hclosed.isClosedMap _ hcU
    have hU' (a : AdelicGroupPoints F G) (x : H) (hx : x ∈ U.map L.toLinearMap) :
        π a x ∈ U.map L.toLinearMap := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨ρ a y, hU a y hy, hLj a y⟩
    rcases hirr.2.2.2 _ hsub hcU' hU' with h | h
    · left
      apply (Submodule.map_injective_of_injective L.injective)
      rwa [Submodule.map_bot]
    · right
      apply (Submodule.map_injective_of_injective L.injective)
      rwa [hWR]
  obtain ⟨S, Φ, hΦ, hdense⟩ := generalLinearCuspidalSummandRealization F r parabolicDynamic
    T i hi I e hs.1.2 W ⟨hW0, hWclosed, hWInv, hWMin⟩
  let Φ₀ := C.subtype.comp Φ
  refine ⟨S, L.toLinearMap.comp Φ, ?_, ?_, ?_, ?_⟩
  · apply L.injective.comp
    intro f g h
    apply S.realization.toContinuous_injective
    have hg := hΦ g
    rw [← h] at hg
    exact generalLinearFormClass_form_eq F r T i hi I e hs.1.2 (hΦ f) hg
  · intro f
    change IsGeneralLinearFormClass F r T i ((J).symm ((J) (Φ f : Lp ℂ 2 _)))
      (S.realization.toContinuous f)
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hΦ f
  · have heq : ((LinearMap.range Φ).topologicalClosure.map L.toLinearMap) = P :=
      hdense ▸ hWR
    rw [LinearMap.range_comp]
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe]
    change closure (L '' (LinearMap.range Φ : Set C)) = (P : Set H)
    rw [hclosed.isClosedMap.closure_image_eq_of_continuous L.continuous]
    exact congrArg (fun U : Submodule ℂ H => (U : Set H)) heq
  · intro p g f
    let d := FiniteAdelicGL.localInclusion F n p g
    have h := generalLinear_formClass_finiteRepresentation F r T i hi I e hs.1.2
      S.realization Φ₀ hΦ d f
    change (J) (Φ₀ (S.realization.finiteRepresentation d f)) =
      canonicalL2LocalAction F r p g ((J) (Φ₀ f))
    rw [h, canonicalL2LocalAction_apply]
    exact canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG
      (haarQuotientMeasureRightInvariant F G T i hi I e hs.1.2) _ (Φ₀ f)

/-- The faithful class realization of a canonical cuspidal `L²` summand. -/
theorem generalLinearCanonicalCuspidalSummandRealization :
    GeneralLinearCanonicalCuspidalSummandRealizationStatement :=
  fun K _ _ _ d P hirr hP => canonicalCuspidalSummandRealization K d P hirr hP

end Langlands.Automorphic.DiscreteHeckeIsolation
