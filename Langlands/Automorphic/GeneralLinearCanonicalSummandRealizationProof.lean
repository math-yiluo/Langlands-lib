import Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationStatement
import Langlands.Automorphic.GeneralLinearCanonicalSummandForms
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationReduction
import Langlands.Automorphic.GeneralLinearQuotientJointRecovery
import Langlands.Automorphic.GeneratedFormAdmissibilityReduction
import Langlands.Automorphic.HarishChandraFinitenessProof
import Langlands.Automorphic.FullOperatorRealization

/-! # Irreducible summands of canonical `L²([GL_{r+1}])` are realized by automorphic forms

Proof of `GeneralLinearCanonicalSummandRealizationStatement` (Getz–Hahn, Theorem 6.6.4, on the
canonical quotient `[GL_{r+1}]`). For a nonzero closed invariant subspace `A` of `L²` of the
positive-central rational quotient, minimal among such subspaces, the stable automorphic
functions with class in `A` have classes dense in `A` and form an algebraically irreducible
operator realization. Transported to the canonical quotient, this realization with zero
denominator and its class map realize every irreducible summand. See the paired Markdown. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme

private local instance summandRealizationProofAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance summandRealizationProofSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

private local instance summandRealizationProofRationalGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance summandRealizationProofContinuousGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance summandRealizationProofSmoothGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance summandRealizationProofFormGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance summandRealizationProofStableGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance summandRealizationProofSpaceGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) (R : OperatorRealization F n) : AddCommGroup R.Space :=
  Submodule.addCommGroup R.toSubmodule

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (i : T.toGrp ⟶ GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).IsMulRightInvariant]

local notation "GLs" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "μQ" => positiveRationalQuotientHaarMeasure F GLs T i
local notation "E" => Lp ℂ 2 μQ
local notation "ρ" => haarQuotientL2BoundedRightAction F GLs T i hi I e hc

variable (A : Submodule ℂ (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i)))
  (hAc : IsClosed (A : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i))))
  (hAinv : ∀ a, ∀ φ ∈ A, haarQuotientL2BoundedRightAction F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i hi I e hc a φ ∈ A)

set_option maxHeartbeats 1600000 in
/-- **Density of the form classes.** For a nonzero closed invariant subspace `A` of the quotient
`L²`, minimal among such subspaces, the classes of the stable automorphic functions with class
in `A` are dense in `A`. -/
theorem closedSubspaceClassMap_closure (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ E, W ≤ A → IsClosed (W : Set E) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A) :
    (LinearMap.range (closedSubspaceClassMap F r T i hi I e hc A hAc hAinv)).topologicalClosure =
      A := by
  let R := closedSubspaceRealization F r T i hi I e hc A hAc hAinv
  let Φ := closedSubspaceClassMap F r T i hi I e hc A hAc hAinv
  have hΦ : ∀ f, IsGeneralLinearFormClass F r T i (Φ f) (R.toContinuous f) :=
    closedSubspaceClassMap_isClass F r T i hi I e hc A hAc hAinv
  let H := (LinearMap.range Φ).topologicalClosure
  have hHA : H ≤ A := by
    refine Submodule.topologicalClosure_minimal _ ?_ hAc
    rintro _ ⟨y, rfl⟩
    exact closedSubspaceClassMap_mem F r T i hi I e hc A hAc hAinv y
  have hHc : IsClosed (H : Set E) := Submodule.isClosed_topologicalClosure _
  have hHinv : ∀ a, ∀ φ ∈ H, ρ a φ ∈ H := fun a φ hφ =>
    generalLinearQuotientFormClassClosure F r T i hi I e hc R Φ hΦ a φ hφ
  have hRne : R ≠ ⊥ := closedSubspaceRealization_ne_bot F r T i hi I e hc A hAc hAinv hAne hAmin
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ R.toSubmodule, f ≠ 0 := by
    by_contra! h
    exact hRne (Subrepresentation.ext ((Submodule.eq_bot_iff _).mpr h))
  let y : R.Space := ⟨f, hf⟩
  have hy : Φ y ≠ 0 := by
    intro h0
    have hy0 : y = 0 :=
      closedSubspaceClassMap_injective F r T i hi I e hc A hAc hAinv (h0.trans (map_zero Φ).symm)
    exact hf0 (congrArg Subtype.val hy0)
  have hHne : H ≠ ⊥ := by
    intro h
    have hmem : Φ y ∈ H := (LinearMap.range Φ).le_topologicalClosure (LinearMap.mem_range_self Φ y)
    rw [h, Submodule.mem_bot] at hmem
    exact hy hmem
  exact (hAmin H hHA hHc hHinv).resolve_left hHne

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Algebraic irreducibility of the forms.** For a nonzero closed invariant subspace `A` of the
quotient `L²`, minimal among such subspaces, the operator realization formed by the stable
automorphic functions with class in `A` is irreducible under the whole automorphic operator
algebra. -/
theorem closedSubspaceRealization_isIrreducible (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ E, W ≤ A → IsClosed (W : Set E) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A) :
    (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).IsIrreducible := by
  let V := closedSubspaceRealization F r T i hi I e hc A hAc hAinv
  let jV := closedSubspaceClassMap F r T i hi I e hc A hAc hAinv
  have hjV : ∀ y, IsGeneralLinearFormClass F r T i (jV y) (V.toContinuous y) :=
    closedSubspaceClassMap_isClass F r T i hi I e hc A hAc hAinv
  have hjVA : ∀ y, jV y ∈ A := closedSubspaceClassMap_mem F r T i hi I e hc A hAc hAinv
  refine operatorRealization_isIrreducible_of F V
    (closedSubspaceRealization_ne_bot F r T i hi I e hc A hAc hAinv hAne hAmin) ?_
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  refine le_antisymm hW ?_
  -- a nonzero form of `W` and the realization it generates
  obtain ⟨f, hfW, hf0⟩ : ∃ f ∈ W.toSubmodule, f ≠ 0 := by
    by_contra! h
    exact hbot (Subrepresentation.ext ((Submodule.eq_bot_iff _).mpr h))
  let g := stableAutomorphicEquiv F (r + 1) f
  let R₀ := generatedFormOperatorRealization F (r + 1) g
  have hfR₀ : f ∈ R₀.toSubmodule := by
    have h := (R₀.mem_fullFormImage_iff g).mp (mem_generatedFormOperatorRealization F (r + 1) g)
    simp only [g, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have hR₀W : R₀ ≤ W := (generatedFormOperatorRealization_le_iff F (r + 1) g W).mpr
    ((W.mem_fullFormImage_iff g).mpr (by
      simp only [g, ContinuousLinearEquiv.symm_apply_apply]
      exact hfW))
  have hAd : R₀.IsJointlyAdmissible :=
    generatedFormAdmissibility_of_harishChandraFiniteness harishChandraFiniteness F (r + 1) g
  have hR₀V : R₀.toSubmodule ≤ V.toSubmodule := fun x hx => hW (hR₀W hx)
  let incl : R₀.Space →ₗ[ℂ] V.Space := Submodule.inclusion hR₀V
  let j₀ : R₀.Space →ₗ[ℂ] E := jV ∘ₗ incl
  have hj₀ : ∀ x, IsGeneralLinearFormClass F r T i (j₀ x) (R₀.toContinuous x) :=
    fun x => hjV (incl x)
  -- the closure of the class image of `R₀` is `A`
  let H₀ := (LinearMap.range j₀).topologicalClosure
  have hH₀A : H₀ ≤ A := by
    refine Submodule.topologicalClosure_minimal _ ?_ hAc
    rintro _ ⟨x, rfl⟩
    exact hjVA (incl x)
  have hH₀c : IsClosed (H₀ : Set E) := Submodule.isClosed_topologicalClosure _
  have hH₀inv : ∀ a, ∀ φ ∈ H₀, ρ a φ ∈ H₀ := fun a φ hφ =>
    generalLinearQuotientFormClassClosure F r T i hi I e hc R₀ j₀ hj₀ a φ hφ
  let x₀ : R₀.Space := ⟨f, hfR₀⟩
  have hx₀ : j₀ x₀ ≠ 0 := by
    intro h0
    have hy0 : incl x₀ = 0 :=
      closedSubspaceClassMap_injective F r T i hi I e hc A hAc hAinv (h0.trans (map_zero jV).symm)
    exact hf0 (congrArg Subtype.val hy0)
  have hH₀ne : H₀ ≠ ⊥ := by
    intro h
    have hmem : j₀ x₀ ∈ H₀ :=
      (LinearMap.range j₀).le_topologicalClosure (LinearMap.mem_range_self j₀ x₀)
    rw [h, Submodule.mem_bot] at hmem
    exact hx₀ hmem
  have hH₀eq : H₀ = A := (hAmin H₀ hH₀A hH₀c hH₀inv).resolve_left hH₀ne
  -- every class of a form of `V` is a class of a form of `R₀`
  have hle : LinearMap.range jV ≤ (LinearMap.range j₀).topologicalClosure := by
    rintro _ ⟨y, rfl⟩
    change jV y ∈ H₀
    rw [hH₀eq]
    exact hjVA y
  have hrec := generalLinearQuotientJointRecovery F r T i hi I e hc R₀ V hAd j₀ jV hj₀ hjV hle
  intro h hh
  let y : V.Space := ⟨h, hh⟩
  obtain ⟨x, hx⟩ := hrec (LinearMap.mem_range_self jV y)
  have hxy : incl x = y := closedSubspaceClassMap_injective F r T i hi I e hc A hAc hAinv hx
  have hval : (x : StableAutomorphicFunctions F (r + 1)) = h := congrArg Subtype.val hxy
  exact hR₀W (hval ▸ x.property)

end Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open GroupSchemeFunctions PositiveRealTorus RestrictionSplitCentre AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)

private local instance canonicalSummandRealizationAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance canonicalSummandRealizationSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "J" => canonicalL2Equiv F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG

private local instance canonicalSummandRealizationRationalGroup :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance canonicalSummandRealizationContinuousGroup :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance canonicalSummandRealizationSmoothGroup :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance canonicalSummandRealizationFormGroup :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance canonicalSummandRealizationStableGroup :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance canonicalSummandRealizationSpaceGroup (R : OperatorRealization F n) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 6400000 in
/-- Every irreducible summand of canonical `L²([GL_{r+1}])` is realized by the zero-denominator
quotient of the operator realization formed by the stable automorphic functions with class in
the summand. -/
private theorem canonicalSummandRealization (P : Submodule ℂ H)
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation π P) :
    ∃ (Q : IrreducibleOperatorSubquotient F r) (j : Q.Space →ₗ[ℂ] H),
      IsCanonicalL2SummandRealization P Q j := by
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
  -- the summand on the positive-central quotient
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
  -- the forms with class in the summand, their class map and the irreducible quotient
  let R := closedSubspaceRealization F r T i hi I e hs.1.2 A hAc hAinv
  let Φ := closedSubspaceClassMap F r T i hi I e hs.1.2 A hAc hAinv
  have hΦ := closedSubspaceClassMap_isClass F r T i hi I e hs.1.2 A hAc hAinv
  have hRirr : R.IsIrreducible :=
    closedSubspaceRealization_isIrreducible F r T i hi I e hs.1.2 A hAc hAinv hA0 hAmin
  have hdense : (LinearMap.range Φ).topologicalClosure = A :=
    closedSubspaceClassMap_closure F r T i hi I e hs.1.2 A hAc hAinv hA0 hAmin
  have hRloc (p : Langlands.Global.FinitePlace F) (g : FiniteLocalGL F n p) (f : R.Space) :
      (J) (Φ (R.localRepresentation p g f)) = canonicalL2LocalAction F r p g ((J) (Φ f)) := by
    let d := FiniteAdelicGL.localInclusion F n p g
    have h := generalLinear_formClass_finiteRepresentation F r T i hi I e hs.1.2 R Φ hΦ d f
    change (J) (Φ (R.finiteRepresentation d f)) = canonicalL2LocalAction F r p g ((J) (Φ f))
    rw [h, canonicalL2LocalAction_apply_localInclusion]
    exact hLj _ (Φ f)
  let Q : IrreducibleOperatorSubquotient F r :=
    ⟨R.toSubquotient, (R.toSubquotient_isIrreducible_iff).mpr hRirr⟩
  have hΦinj : Function.Injective Φ :=
    closedSubspaceClassMap_injective F r T i hi I e hs.1.2 A hAc hAinv
  -- the canonical class map on the numerator, descended to the zero-denominator quotient
  let j₁ : Q.subquotient.upper.Space →ₗ[ℂ] H :=
    { toFun := fun f => (J) (Φ f)
      map_add' := fun f g => (L.toLinearMap ∘ₗ Φ).map_add f g
      map_smul' := fun c f => (L.toLinearMap ∘ₗ Φ).map_smul c f }
  have hlow : Q.subquotient.lower.toSubmodule ≤ LinearMap.ker j₁ := by
    intro x hx
    have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
    rw [hx0]
    exact (LinearMap.ker j₁).zero_mem
  let j : Q.Space →ₗ[ℂ] H := Q.subquotient.lower.toSubmodule.liftQ j₁ hlow
  have hjproj (f : Q.subquotient.upper.Space) : j (Q.subquotient.projection f) = (J) (Φ f) :=
    rfl
  refine ⟨Q, j, rfl, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨f, rfl⟩ := Q.subquotient.projection_surjective x
    obtain ⟨g, rfl⟩ := Q.subquotient.projection_surjective y
    rw [hjproj, hjproj] at hxy
    have hfg : f = g := hΦinj ((J).injective hxy)
    rw [hfg]
  · intro f
    rw [hjproj]
    change IsGeneralLinearFormClass F r T i ((J).symm ((J) (Φ f))) (R.toContinuous f)
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hΦ f
  · have hrange : (LinearMap.range j : Set H) = L '' (LinearMap.range Φ : Set _) := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨f, rfl⟩ := Q.subquotient.projection_surjective x
        exact ⟨Φ f, ⟨f, rfl⟩, (hjproj f).symm⟩
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        exact ⟨Q.subquotient.projection f, hjproj f⟩
    have hclA : closure (LinearMap.range Φ : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) =
        (A : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) := by
      rw [← Submodule.topologicalClosure_coe, hdense]
    have hPA : (P : Set H) = L '' (A : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G T i))) := by
      rw [← hAR, Submodule.map_coe]
      rfl
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, hrange,
      hclosed.isClosedMap.closure_image_eq_of_continuous L.continuous, hclA, hPA]
  · intro p g x
    obtain ⟨f, rfl⟩ := Q.subquotient.projection_surjective x
    have hloc : Q.subquotient.localRepresentation p g (Q.subquotient.projection f) =
        Q.subquotient.projection (R.localRepresentation p g f) := rfl
    rw [hloc]
    refine (hjproj _).trans ?_
    rw [hjproj]
    exact hRloc p g f

/-- **Irreducible summands of canonical `L²([GL_{r+1}])` are realized by automorphic forms**
(Getz–Hahn, Theorem 6.6.4, on the canonical quotient). -/
theorem generalLinearCanonicalSummandRealization :
    GeneralLinearCanonicalSummandRealizationStatement :=
  fun K _ _ _ d P hirr => canonicalSummandRealization K d P hirr

end Langlands.Automorphic.DiscreteHeckeIsolation
