import Langlands.Automorphic.GeneralLinearClosedSubspaceForms
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationStatement
import Langlands.Automorphic.GeneralLinearQuotientFormClassClosure
import Langlands.Global.GeneralLinearLocalInclusionComparison

/-! # Automorphic forms of an irreducible summand of canonical `L²([GL_n])`

Every irreducible closed invariant subspace `P` of `L²([GL_{r+1}])` for the canonical measure,
cuspidal or not, contains the classes of a nonzero operator realization: the stable automorphic
functions whose canonical class lies in `P`. The class map is linear and injective and
intertwines the actions of the finite local matrix groups. If `P` is not contained in the
cuspidal subspace, the realization contains no nonzero cuspidal function. See the paired
Markdown. -/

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

local instance canonicalSummandFormsAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance canonicalSummandFormsSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "J" => canonicalL2Equiv F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG

local instance canonicalSummandFormsRationalGroup :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance canonicalSummandFormsContinuousGroup :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalSummandFormsSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalSummandFormsFormsGroup :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance canonicalSummandFormsStableGroup :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance canonicalSummandFormsSpaceGroup (R : OperatorRealization F n) :
    AddCommGroup R.Space := Submodule.addCommGroup _

/-- Under matrix coordinates the canonical local right action translates by insertion of the
same finite local matrix. -/
theorem canonicalL2LocalAction_apply_localInclusion (p : Global.FinitePlace F)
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
/-- **The forms of an irreducible summand.** An irreducible closed invariant subspace `P` of
canonical `L²([GL_{r+1}])` has a nonzero operator realization `R` with an injective linear map
`j` to `P` sending every form to its canonical class and intertwining the finite local matrix
actions. If `P` is not contained in the cuspidal subspace, no nonzero form of `R` is
cuspidal. -/
theorem exists_canonicalSummandFormRealization (P : Submodule ℂ H)
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation π P) :
    ∃ (R : OperatorRealization F n) (j : R.Space →ₗ[ℂ] H),
      R ≠ ⊥ ∧ Function.Injective j ∧ (∀ f, j f ∈ P) ∧
      (∀ f, IsCanonicalGeneralLinearFormClass F r (j f) (R.toContinuous f)) ∧
      (∀ (p : Global.FinitePlace F) (g : FiniteLocalGL F n p) (f : R.Space),
        j (R.localRepresentation p g f) = canonicalL2LocalAction F r p g (j f)) ∧
      (¬ P ≤ Cusp → ∀ f : R.Space,
        Langlands.Automorphic.IsCuspidal F n (R.toContinuous f) → f = 0) := by
  let hs := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let ρ := haarQuotientL2BoundedRightAction F G T i hi I e hs.1.2
  have hLj (a : AdelicGroupPoints F G) (x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i)) :
      (J) (ρ a x) = π a ((J) x) :=
    canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG
      (haarQuotientMeasureRightInvariant F G T i hi I e hs.1.2) a x
  let L : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i) →ₗᵢ[ℂ] H := (J).toLinearIsometry
  have hclosed := L.isometry.isClosedEmbedding
  let A := P.comap L.toLinearMap
  have hAR : A.map L.toLinearMap = P := by
    apply Submodule.map_comap_eq_self
    intro x _
    exact ⟨(J).symm x, (J).apply_symm_apply x⟩
  have hA0 : A ≠ ⊥ := by
    intro h
    exact hirr.2.1 (by rw [← hAR, h, Submodule.map_bot])
  have hAc : IsClosed (A : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) :=
    hirr.1.preimage L.continuous
  have hAinv (a : AdelicGroupPoints F G) (x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))
      (hx : x ∈ A) : ρ a x ∈ A := by
    change (J) (ρ a x) ∈ P
    rw [hLj]
    exact hirr.2.2.1 _ _ hx
  have hAmin (U : Submodule ℂ (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) (hle : U ≤ A)
      (hcU : IsClosed (U : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))))
      (hU : ∀ a, ∀ x ∈ U, ρ a x ∈ U) : U = ⊥ ∨ U = A := by
    have hsub : U.map L.toLinearMap ≤ P := hAR ▸ Submodule.map_mono hle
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
      rwa [hAR]
  let R := closedSubspaceRealization F r T i hi I e hs.1.2 A hAc hAinv
  let Φ := closedSubspaceClassMap F r T i hi I e hs.1.2 A hAc hAinv
  have hΦ := closedSubspaceClassMap_isClass F r T i hi I e hs.1.2 A hAc hAinv
  have hΦA := closedSubspaceClassMap_mem F r T i hi I e hs.1.2 A hAc hAinv
  have hinj : Function.Injective (L.toLinearMap.comp Φ) :=
    L.injective.comp (closedSubspaceClassMap_injective F r T i hi I e hs.1.2 A hAc hAinv)
  refine ⟨R, L.toLinearMap.comp Φ,
    closedSubspaceRealization_ne_bot F r T i hi I e hs.1.2 A hAc hAinv hA0 hAmin, hinj,
    fun f => hΦA f, ?_, ?_, ?_⟩
  · intro f
    change IsGeneralLinearFormClass F r T i ((J).symm ((J) (Φ f))) (R.toContinuous f)
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hΦ f
  · intro p g f
    let d := FiniteAdelicGL.localInclusion F n p g
    have h := generalLinear_formClass_finiteRepresentation F r T i hi I e hs.1.2 R Φ hΦ d f
    change (J) (Φ (R.finiteRepresentation d f)) = canonicalL2LocalAction F r p g ((J) (Φ f))
    rw [h, canonicalL2LocalAction_apply_localInclusion]
    exact hLj _ (Φ f)
  · intro hP f hf
    apply hinj
    rw [map_zero]
    have hcusp : (J) (Φ f) ∈ Cusp := by
      rw [mem_canonicalFullAEL2CuspidalSubmodule_iff, LinearIsometryEquiv.symm_apply_apply]
      exact mem_fullAEL2CuspidalSubmodule_of_isCuspidal F r T i hi I e hs.1.2 parabolicDynamic
        (hΦ f) hf
    let W := P ⊓ Cusp
    have hWc : IsClosed (W : Set H) := hirr.1.inter
      (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG)
    have hWinv (a : AdelicGroupPoints F G) (x : H) (hx : x ∈ W) : π a x ∈ W :=
      ⟨hirr.2.2.1 a x hx.1,
        (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter parabolicDynamic
          hG).apply_mem_toSubmodule a hx.2⟩
    rcases hirr.2.2.2 W inf_le_left hWc hWinv with h | h
    · have hmem : (J) (Φ f) ∈ W := ⟨hΦA f, hcusp⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hmem
    · exact absurd (h ▸ inf_le_right) hP

end Langlands.Automorphic.DiscreteHeckeIsolation
