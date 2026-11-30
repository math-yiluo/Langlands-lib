import Langlands.Automorphic.GeneralLinearSummandFormsNonzero
import Langlands.Automorphic.GeneralLinearSummandFormsEnveloping
import Langlands.Automorphic.GroupSchemeQuotientL2ContinuousRepresentativeProof

/-! # Automorphic forms with classes in a closed invariant subspace of `L²` of `GL_n`

For a closed subspace `A` of `L²` of the positive-central rational quotient of `GL_{r+1}`,
invariant under right translation, the stable automorphic functions with an `L²` class in `A`
form an operator realization, and the class map from it to `A` is linear and injective. If `A`
is nonzero and has no closed invariant subspace other than `0` and itself, this realization is
nonzero. No cuspidality is assumed. A form with a class is cuspidal exactly when its class lies
in the full almost-everywhere cuspidal subspace; the module proves the direction used for
noncuspidal summands. See the paired Markdown. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Set Topology Filter
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.FiniteVectors

private local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (i : T.toGrp ⟶ GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))

local notation "GLs" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "K∞" => standardInfiniteCompact F (r + 1)
local notation "m" => GeneralLinearGroupPoints.adelicHomeomorph F (r + 1)
local notation "μQ" => positiveRationalQuotientHaarMeasure F GLs T i
local notation "hG" => GroupScheme.isConnectedReductive_generalLinear F (Fin (r + 1))

section Forms

/-- The stable automorphic functions on `GL_{r+1}(𝔸_F)` whose matrix-model function has an
`L²` class (`IsGeneralLinearFormClass`) lying in the submodule `A` of `L²` of the
positive-central rational quotient. -/
def closedSubspaceForms (A : Submodule ℂ (Lp ℂ 2 μQ)) :
    Submodule ℂ (Langlands.Automorphic.StableAutomorphicFunctions F (r + 1)) where
  carrier := {f | ∃ φ ∈ A, IsGeneralLinearFormClass F r T i φ (stableToContinuous F (r + 1) f)}
  zero_mem' := by
    refine ⟨0, A.zero_mem, ?_⟩
    rw [map_zero]
    exact isGeneralLinearFormClass_zero F r T i
  add_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    refine ⟨φ + ψ, A.add_mem hφ hψ, ?_⟩
    rw [map_add]
    exact hf.add hg
  smul_mem' := by
    rintro c f ⟨φ, hφ, hf⟩
    refine ⟨c • φ, A.smul_mem c hφ, ?_⟩
    rw [map_smul]
    exact hf.smul c

theorem mem_closedSubspaceForms (A : Submodule ℂ (Lp ℂ 2 μQ))
    (f : Langlands.Automorphic.StableAutomorphicFunctions F (r + 1)) :
    f ∈ closedSubspaceForms F r T i A ↔
      ∃ φ ∈ A, IsGeneralLinearFormClass F r T i φ (stableToContinuous F (r + 1) f) :=
  Iff.rfl

end Forms

variable (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).IsMulRightInvariant]

local notation "ρ" => haarQuotientL2BoundedRightAction F GLs T i hi I e hc

section Annihilation

variable [MeasurableSpace (InfiniteAdelicGL F (r + 1))] [BorelSpace (InfiniteAdelicGL F (r + 1))]
  (ν : Measure (InfiniteAdelicGL F (r + 1))) [ν.IsHaarMeasure]
  [SecondCountableTopology (InfiniteAdelicGL F (r + 1))]

open scoped Classical in
/-- **A common centre annihilator.** For a nonzero closed invariant subspace `A` of the quotient
`L²`, minimal among such subspaces, an ideal of finite codimension of the enveloping centre kills
every archimedean smoothing of every vector of `A` with a continuous representative invariant
under an open subgroup of the finite adelic points. -/
theorem exists_ideal_smoothedClass_eq_zero_of_closed (A : Submodule ℂ (Lp ℂ 2 μQ))
    (hAc : IsClosed (A : Set (Lp ℂ 2 μQ))) (hAinv : ∀ a, ∀ φ ∈ A, ρ a φ ∈ A) (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ (Lp ℂ 2 μQ), W ≤ A → IsClosed (W : Set (Lp ℂ 2 μQ)) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A) :
    ∃ J : Ideal (ArchimedeanGL.EnvelopingCenter F (r + 1)),
      Module.Finite ℂ (ArchimedeanGL.EnvelopingCenter F (r + 1) ⧸ J.restrictScalars ℂ) ∧
      ∀ (κ : ArchimedeanGL.SmoothCompactKernel F (r + 1)) (u : Lp ℂ 2 μQ), u ∈ A →
        ∀ (h : C(PositiveRationalQuotient F GLs T i, ℂ)),
          (u : PositiveRationalQuotient F GLs T i → ℂ) =ᵐ[μQ] h →
        ∀ L : OpenSubgroup (FiniteAdelicGL F (r + 1)),
          (∀ l : L.toSubgroup, ∀ q, h (LeftCosetSpace.rightTranslate
            (positiveRationalSubgroup F GLs T i)
            ((m).symm (AdelicGL.ofFinite F (r + 1) l)) q) = h q) →
        ∀ z ∈ J, smoothedClass F r T i ν hi I e hc
          (ArchimedeanGL.centerInclusion F (r + 1) z) κ u = 0 := by
  let : MeasurableSpace (ArchimedeanMatrix F (r + 1))ˣ := borel _
  have : BorelSpace (ArchimedeanMatrix F (r + 1))ˣ := ⟨rfl⟩
  obtain ⟨J, hJ, hJy⟩ := ArchimedeanGL.exists_ideal_smoothingFamily_eq_zero F (r + 1)
    (haarQuotientL2BoundedRightAction F GLs T i hi I e hc)
    (archimedeanUnitsPoint F r) (unitsHaar F r ν)
    (haarQuotientL2BoundedRightAction_archimedean_isContinuous F r T i hi I e hc)
    (haarQuotientL2BoundedRightAction_normalizes F r T i hi I e hc)
    (inner_haarQuotientL2BoundedRightAction F r T i hi I e hc)
    A hAc hAinv hAne hAmin
  exact ⟨J, hJ, fun κ u hu h hrep L hL z hz =>
    smoothedClass_family_eq_zero F r T i hi I e hc ν A hAc hAinv J hJy κ u hu h hrep L hL z hz⟩

/-- **A nonzero form from a regular compact-finite vector.** Let `A` be a nonzero closed
invariant subspace of the quotient `L²`, minimal among such subspaces. A regular vector of `A`,
invariant under a compact open subgroup and `K∞`-finite, gives a nonzero stable automorphic
function with class in `A`: smooth it at infinity by a kernel invariant under conjugation by
`K∞`. -/
theorem closedSubspaceForms_ne_bot_of_regular [CompactSpace (AdeleQuotient F)]
    (A : Submodule ℂ (Lp ℂ 2 μQ))
    (hAc : IsClosed (A : Set (Lp ℂ 2 μQ))) (hAinv : ∀ a, ∀ φ ∈ A, ρ a φ ∈ A) (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ (Lp ℂ 2 μQ), W ≤ A → IsClosed (W : Set (Lp ℂ 2 μQ)) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A)
    (hν : ∀ k : K∞, Measure.map (· * k.val) ν = ν)
    {K : OpenSubgroup (FiniteAdelicGroupPoints F GLs)} {u : Lp ℂ 2 μQ}
    (hu : IsRegularVector F GLs T i hi I e hc A K.toSubgroup u)
    (hfin : IsFiniteVector (compactAction F r T i hi I e hc) u) :
    closedSubspaceForms F r T i A ≠ ⊥ := by
  obtain ⟨κ, hκ, hne⟩ := exists_smoothedClass_ne_zero F r T i hi I e hc ν hu.ne_zero
  obtain ⟨h, S₀, C₀, hS₀, hC₀, hae, hMB, hL⟩ := hu.rep
  have hL' := IsFiniteInvariant.matrixLevel F r T i hL
  obtain ⟨f, hf⟩ := exists_finiteSmooth_smoothing F r T i ν κ h (matrixLevel F r K) hL'
  have hf1 : f.val = continuousGeneralLinearEquiv F (r + 1)
      (positiveQuotientContinuousPullback F GLs T i (smoothedQuotientFunction F r T i ν 1 κ h)) := by
    have := hf 1
    rwa [map_one, Module.End.one_apply] at this
  have hcls : IsGeneralLinearFormClass F r T i (smoothedClass F r T i ν hi I e hc 1 κ u) f.val := by
    rw [hf1]
    exact isGeneralLinearFormClass_smoothedClass F r T i ν hi I e hc 1 κ u h hae
  have hmemA : smoothedClass F r T i ν hi I e hc 1 κ u ∈ A :=
    smoothedClass_mem F r T i ν hi I e hc _ hAc hAinv 1 κ hu.mem
      (integrable_smoothingOrbit F r T i ν hi I e hc 1 κ u h hae)
  obtain ⟨J, hJ, hJy⟩ :=
    exists_ideal_smoothedClass_eq_zero_of_closed F r T i hi I e hc ν A hAc hAinv hAne hAmin
  have hauto : f ∈ Langlands.Automorphic.automorphicSubrepresentation F (r + 1) := by
    rw [Langlands.Automorphic.mem_automorphicSubrepresentation,
      Langlands.Automorphic.isAutomorphicForm_iff_source_conditions]
    refine ⟨(Langlands.Automorphic.hasFiniteLevel_iff_mem_finiteSmooth F (r + 1) f.val).mpr
      f.property.2, ?_, ⟨J, hJ, fun z hz b => ?_⟩, fun b => ?_⟩
    · exact isInfiniteFinite_of_isGeneralLinearFormClass F r T i hi I e hc hcls
        (isFiniteVector_smoothedClass F r T i hi I e hc ν κ hκ hν hfin)
    · apply centerAction_slice_eq_zero F r T i hi I e hc f z
      have h0 := hJy κ u hu.mem h hae (matrixLevel F r K) hL' z hz
      have hz' := isGeneralLinearFormClass_smoothedClass F r T i ν hi I e hc
        (ArchimedeanGL.centerInclusion F (r + 1) z) κ u h hae
      rw [h0, ← hf] at hz'
      exact hz'
    · have hMB3 := quotientMassBound_weightedQuotientOrbitIntegral F GLs T i hi I e hc ν
        (archimedeanAdelicPoint F r) (smoothingWeight F r 1 κ)
        (smoothingWeight_hasCompactSupport F r 1 κ) h hS₀ hC₀ hMB
      obtain ⟨C', hC', hb⟩ := QuotientMassBound.sliceGrowth F (r + 1) T i hi I e hc
        (isCompact_conjugateSet F GLs ((smoothingWeight_hasCompactSupport F r 1 κ).isCompact.image
          (archimedeanAdelicPoint F r).continuous) hS₀) (mul_nonneg hC₀ (sq_nonneg _)) hMB3 b
      refine ⟨C', hC', Module.finrank ℝ (ArchimedeanMatrix F (r + 1)), fun a => ?_⟩
      change ‖Langlands.Automorphic.ContinuousRationalFunctions.evaluate F (r + 1) f.val
        (AdelicGL.pair F (r + 1) a b)‖ ≤ _
      rw [hf1, evaluate_pullback]
      exact hb a
  let fS : Langlands.Automorphic.StableAutomorphicFunctions F (r + 1) := ⟨f, by
    change f ∈ (Langlands.Automorphic.automorphicOperatorCore F (r + 1)).toSubmodule
    rw [Langlands.Automorphic.automorphicOperatorCore_eq]
    exact hauto⟩
  intro hbot
  have hmem : fS ∈ closedSubspaceForms F r T i A := ⟨_, hmemA, hcls⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : f.val = 0 := by
    have := congrArg (stableToContinuous F (r + 1)) hmem
    rwa [map_zero] at this
  rw [h0] at hcls
  exact hne (hcls.unique (isGeneralLinearFormClass_zero F r T i))

end Annihilation

set_option maxHeartbeats 1000000 in
/-- **Nonzero forms.** Every nonzero closed invariant subspace of the quotient `L²` of
`GL_{r+1}`, minimal among such subspaces, contains the class of a nonzero stable automorphic
function. -/
theorem closedSubspaceForms_ne_bot [CompactSpace (AdeleQuotient F)]
    (A : Submodule ℂ (Lp ℂ 2 μQ))
    (hAc : IsClosed (A : Set (Lp ℂ 2 μQ))) (hAinv : ∀ a, ∀ φ ∈ A, ρ a φ ∈ A) (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ (Lp ℂ 2 μQ), W ≤ A → IsClosed (W : Set (Lp ℂ 2 μQ)) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A) :
    closedSubspaceForms F r T i A ≠ ⊥ := by
  obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
  obtain ⟨u₀, hu₀⟩ := exists_isRegularVector_convolution F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i hi I e hc
    groupSchemeQuotientL2ContinuousRepresentative A hAc hAinv hxA hx0
  obtain ⟨K, -, u₁, hu₁⟩ := exists_isRegularVector_level F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i hi I e hc A hAc
    hAinv hu₀
  obtain ⟨u₂, hu₂, hfin⟩ := exists_isRegularVector_compactFinite F r T i hi I e hc A hAc hAinv hu₁
  let : MeasurableSpace (InfiniteAdelicGL F (r + 1)) := borel _
  have : BorelSpace (InfiniteAdelicGL F (r + 1)) := ⟨rfl⟩
  have := secondCountableTopology_infiniteAdelicGL F r
  exact closedSubspaceForms_ne_bot_of_regular F r T i hi I e hc Measure.haar A hAc hAinv hAne hAmin
    (fun k => Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact _ _
      (isCompact_standardInfiniteCompact F (r + 1)) k.property) hu₂ hfin

section Realization

variable [CompactSpace (AdeleQuotient F)]
  (A : Submodule ℂ (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i)))
  (hAc : IsClosed (A : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i))))
  (hAinv : ∀ a, ∀ φ ∈ A, haarQuotientL2BoundedRightAction F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) T i hi I e hc a φ ∈ A)

omit [CompactSpace (AdeleQuotient F)] in
include hAinv in
/-- If a right translate of a form with class in an invariant subspace is a stable automorphic
function, its class lies in that subspace. -/
theorem closedSubspaceForms_rightTranslate (x : AdelicGL F (r + 1))
    (f f' : Langlands.Automorphic.StableAutomorphicFunctions F (r + 1))
    (hf' : stableToContinuous F (r + 1) f' =
      Langlands.Automorphic.continuousRightAction F (r + 1) x (stableToContinuous F (r + 1) f))
    (hf : f ∈ closedSubspaceForms F r T i A) : f' ∈ closedSubspaceForms F r T i A := by
  obtain ⟨φ, hφ, hcl⟩ := hf
  obtain ⟨g, rfl⟩ := (GeneralLinearGroupPoints.adelicHomeomorph F (r + 1)).surjective x
  refine ⟨ρ g φ, hAinv g φ hφ, ?_⟩
  exact (congrArg (IsGeneralLinearFormClass F r T i _) hf').mpr
    (hcl.rightTranslate (haarQuotientMeasureRightInvariant F GLs T i hi I e hc) g)

include hAc hAinv in
/-- The forms with class in a closed invariant subspace are stable under the whole concrete
operator algebra. -/
theorem closedSubspaceForms_operator_invariant
    (a : Langlands.Automorphic.automorphicOperatorAlgebra F (r + 1))
    (f : Langlands.Automorphic.StableAutomorphicFunctions F (r + 1))
    (hf : f ∈ closedSubspaceForms F r T i A) :
    Langlands.Automorphic.stableAutomorphicAction F (r + 1) a f ∈
      closedSubspaceForms F r T i A := by
  let W := closedSubspaceForms F r T i A
  let V : Submodule ℂ (Langlands.Automorphic.FiniteSmoothRationalFunctions F (r + 1)) :=
    W.map (Langlands.Automorphic.StableAutomorphicFunctions F (r + 1)).subtype
  have hV : ∀ (b : Langlands.Automorphic.automorphicOperatorAlgebra F (r + 1)) g,
      g ∈ V → b.val g ∈ V := by
    refine (Langlands.Automorphic.operator_invariant_iff F (r + 1) V).mpr ⟨?_, ?_, ?_⟩
    · rintro d _ ⟨g, hg, rfl⟩
      exact ⟨Langlands.Automorphic.stableAutomorphicFiniteAction F (r + 1) d g,
        closedSubspaceForms_rightTranslate F r T i hi I e hc A hAinv
          (AdelicGL.ofFinite F (r + 1) d) g _ rfl hg, rfl⟩
    · rintro k _ ⟨g, hg, rfl⟩
      exact ⟨Langlands.Automorphic.stableAutomorphicCompactAction F (r + 1) k g,
        closedSubspaceForms_rightTranslate F r T i hi I e hc A hAinv
          (AdelicGL.ofInfinite F (r + 1) k.val) g _ rfl hg, rfl⟩
    · rintro u _ ⟨g, ⟨φ, hφ, hcl⟩, rfl⟩
      exact ⟨Langlands.Automorphic.stableAutomorphicEnvelopingAction F (r + 1) u g,
        generalLinearClosedFormClassesEnveloping F r T i hi I e hc A hAc hAinv u g φ hφ hcl, rfl⟩
  obtain ⟨g, hg, hga⟩ := hV a f.val ⟨f, hf, rfl⟩
  have hgf : g = Langlands.Automorphic.stableAutomorphicAction F (r + 1) a f := Subtype.ext hga
  rw [← hgf]
  exact hg

/-- The operator realization formed by the stable automorphic functions with class in a closed
invariant subspace `A`. -/
def closedSubspaceRealization : Langlands.Automorphic.OperatorRealization F (r + 1) where
  toSubmodule := closedSubspaceForms F r T i A
  apply_mem_toSubmodule a f hf :=
    closedSubspaceForms_operator_invariant F r T i hi I e hc A hAc hAinv a f hf

theorem closedSubspaceRealization_toContinuous
    (f : (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).Space) :
    (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).toContinuous f =
      stableToContinuous F (r + 1) f.val :=
  rfl

theorem exists_closedSubspaceClass
    (f : (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).Space) :
    ∃ φ : Lp ℂ 2 μQ, φ ∈ A ∧ IsGeneralLinearFormClass F r T i φ
      ((closedSubspaceRealization F r T i hi I e hc A hAc hAinv).toContinuous f) :=
  f.property

/-- The linear map sending a form with class in `A` to its class. -/
def closedSubspaceClassMap :
    (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).Space →ₗ[ℂ] Lp ℂ 2 μQ where
  toFun f := Classical.choose (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv f)
  map_add' f g :=
    (Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv (f + g))).2.unique
      ((Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv f)).2.add
        (Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv g)).2)
  map_smul' c f :=
    (Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv (c • f))).2.unique
      ((Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv f)).2.smul c)

theorem closedSubspaceClassMap_isClass
    (f : (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).Space) :
    IsGeneralLinearFormClass F r T i (closedSubspaceClassMap F r T i hi I e hc A hAc hAinv f)
      ((closedSubspaceRealization F r T i hi I e hc A hAc hAinv).toContinuous f) :=
  (Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv f)).2

theorem closedSubspaceClassMap_mem
    (f : (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).Space) :
    closedSubspaceClassMap F r T i hi I e hc A hAc hAinv f ∈ A :=
  (Classical.choose_spec (exists_closedSubspaceClass F r T i hi I e hc A hAc hAinv f)).1

/-- A form is determined by its class. -/
theorem closedSubspaceClassMap_injective :
    Function.Injective (closedSubspaceClassMap F r T i hi I e hc A hAc hAinv) := by
  intro f g h
  apply (closedSubspaceRealization F r T i hi I e hc A hAc hAinv).toContinuous_injective
  have hg := closedSubspaceClassMap_isClass F r T i hi I e hc A hAc hAinv g
  rw [← h] at hg
  exact generalLinearFormClass_form_eq F r T i hi I e hc
    (closedSubspaceClassMap_isClass F r T i hi I e hc A hAc hAinv f) hg

/-- The realization attached to a nonzero minimal closed invariant subspace is nonzero. -/
theorem closedSubspaceRealization_ne_bot (hAne : A ≠ ⊥)
    (hAmin : ∀ W : Submodule ℂ (Lp ℂ 2 μQ), W ≤ A → IsClosed (W : Set (Lp ℂ 2 μQ)) →
      (∀ a, ∀ φ ∈ W, ρ a φ ∈ W) → W = ⊥ ∨ W = A) :
    closedSubspaceRealization F r T i hi I e hc A hAc hAinv ≠ ⊥ := fun h =>
  closedSubspaceForms_ne_bot F r T i hi I e hc A hAc hAinv hAne hAmin
    (congrArg Subrepresentation.toSubmodule h)

end Realization

omit [(Measure.haar : Measure (normOneSubgroup F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).IsMulRightInvariant] in
/-- **Cuspidal forms have cuspidal classes.** If a matrix-model continuous function is cuspidal
and has an `L²` class on the quotient, the class lies in the full almost-everywhere cuspidal
subspace. -/
theorem mem_fullAEL2CuspidalSubmodule_of_isCuspidal [CompactSpace (AdeleQuotient F)]
    (hPD : ParabolicDynamicStatement.{u}) {φ : Lp ℂ 2 μQ}
    {f : Langlands.Automorphic.ContinuousRationalFunctions F (r + 1)}
    (hφ : IsGeneralLinearFormClass F r T i φ f)
    (hf : Langlands.Automorphic.IsCuspidal F (r + 1) f) :
    φ ∈ fullAEL2CuspidalSubmodule F GLs hPD hG T i hi I e hc := by
  obtain ⟨h, hh, hae⟩ := hφ
  rw [← hh] at hf
  exact (groupSchemeFullAEL2ContinuousCuspidality F GLs hPD hG T i hi I e hc h φ hae).mpr
    ((mem_normalizedGeneralLinearParabolicCuspidal_iff F (r + 1) hPD hG _).mpr hf)

end Langlands.Automorphic.GroupSchemeFunctions
