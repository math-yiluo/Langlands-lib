import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicStatement
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalFormClassProof
import Langlands.Automorphic.GeneralLinearCuspidalRealizationSummandProof
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicGroupProduct
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # The closure of a cuspidal representation of `GL_n` is isotypic at the archimedean place

For a cuspidal realization `S` of `GL_n` over a number field `F` with compact adele quotient,
trivial on the positive split centre, the closure `V_S = cuspidalRealizationClosure F r S` of the
`L²` classes of its forms is an irreducible subrepresentation of the right regular representation
of `GL_n(𝔸_F)` on `L²([GL_n])` (`isIrreducibleSubrepresentation_cuspidalRealizationClosure`). Since
`GL_n(𝔸_F)` is the product of the commuting subgroups `GL_n(F_∞)` and `GL_n(𝔸_F^∞)`, any two
irreducible closed `GL_n(F_∞)`-invariant subspaces of `V_S` are unitarily equivalent
(`Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute`); this proves
`CuspidalRealizationArchimedeanIsotypicStatement`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation
open GroupSchemeFunctions PositiveRealTorus RestrictionSplitCentre AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)

local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance : LocallyOfFiniteType (G).X.hom := inferInstance

local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "J" => canonicalL2Equiv F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG

local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 1600000 in
/-- **The closure of a cuspidal representation is irreducible.** For a cuspidal realization `S`
of `GL_{r+1}` trivial on the positive split centre, `V_S = cuspidalRealizationClosure F r S` is a
nonzero closed `GL_{r+1}(𝔸_F)`-invariant subspace of `L²([GL_{r+1}])` without closed invariant
subspaces other than `0` and itself. -/
theorem isIrreducibleSubrepresentation_cuspidalRealizationClosure
    (S : CuspidalOperatorRealization F r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) :
    Langlands.Analysis.IsIrreducibleSubrepresentation π (cuspidalRealizationClosure F r S) := by
  let hs := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hdesc := hasPositiveDescent_of_isTrivialOnSplitCentre F r S hS
  obtain ⟨P, Φ, ⟨hP0, hPc, hPi, hPmin⟩, hΦ, hdense⟩ :=
    generalLinearCuspidalRealizationSummand F r parabolicDynamic T i hi I e hs.1.2 S hdesc
  let C := fullAEL2CuspidalSubmodule F G parabolicDynamic hG T i hi I e hs.1.2
  let ρ := fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG T i hi I e hs.1.2
  let L : C →ₗᵢ[ℂ] H := (J).toLinearIsometry.comp C.subtypeₗᵢ
  have hLj (a : AdelicGroupPoints F G) (x : C) : L (ρ a x) = π a (L x) :=
    canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG
      (haarQuotientMeasureRightInvariant F G T i hi I e hs.1.2) a x.val
  have hclosed := L.isometry.isClosedEmbedding
  -- the forms of `S` have the classes `L (Φ f)`
  have hset : {φ : H | ∃ f : S.Space,
      IsCanonicalGeneralLinearFormClass F r φ (S.realization.toContinuous f)} =
      (LinearMap.range (L.toLinearMap.comp Φ) : Set H) := by
    ext φ
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have hf' : IsGeneralLinearFormClass F r T i ((J).symm φ) (S.realization.toContinuous f) :=
        hf
      have h1 : (J).symm φ = (Φ f : Lp ℂ 2 _) := IsGeneralLinearFormClass.unique hf' (hΦ f)
      change (J) (Φ f : Lp ℂ 2 _) = φ
      rw [← h1, LinearIsometryEquiv.apply_symm_apply]
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      change IsGeneralLinearFormClass F r T i ((J).symm ((J) (Φ f : Lp ℂ 2 _)))
        (S.realization.toContinuous f)
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact hΦ f
  have hV : cuspidalRealizationClosure F r S = P.map L.toLinearMap := by
    have heq : (LinearMap.range Φ).topologicalClosure.map L.toLinearMap =
        P.map L.toLinearMap := by
      rw [hdense]
    unfold cuspidalRealizationClosure
    rw [hset, Submodule.span_eq, LinearMap.range_comp]
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe]
    change closure (L '' (LinearMap.range Φ : Set C)) = ((P.map L.toLinearMap : Submodule ℂ H) : Set H)
    rw [hclosed.isClosedMap.closure_image_eq_of_continuous L.continuous]
    exact congrArg (fun U : Submodule ℂ H => (U : Set H)) heq
  rw [hV]
  refine ⟨hclosed.isClosedMap _ hPc, ?_, ?_, ?_⟩
  · intro h
    apply hP0
    apply Submodule.map_injective_of_injective L.injective
    rwa [Submodule.map_bot]
  · rintro a _ ⟨x, hx, rfl⟩
    exact ⟨ρ a x, hPi a x hx, hLj a x⟩
  · intro U hU hUc hUi
    have hUr : U ≤ LinearMap.range L.toLinearMap := hU.trans (LinearMap.map_le_range)
    have hWU : (U.comap L.toLinearMap).map L.toLinearMap = U := Submodule.map_comap_eq_self hUr
    have hWP : U.comap L.toLinearMap ≤ P := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hU (show L.toLinearMap x ∈ U from hx)
      rwa [← L.injective hyx]
    have hWc : IsClosed ((U.comap L.toLinearMap : Submodule ℂ C) : Set C) :=
      hUc.preimage L.continuous
    have hWi : ∀ a, ∀ x ∈ U.comap L.toLinearMap, ρ a x ∈ U.comap L.toLinearMap := by
      intro a x hx
      change L (ρ a x) ∈ U
      rw [hLj]
      exact hUi a _ hx
    rcases hPmin _ hWP hWc hWi with h | h
    · left
      rw [← hWU, h, Submodule.map_bot]
    · right
      rw [← hWU, h]

/-- The inclusion of `GL_{r+1}(F_∞)` into the adelic points of `GL_{r+1}`. -/
abbrev infiniteInclusion : InfiniteAdelicGL F n →* AdelicGroupPoints F G :=
  (AdelicGroupPoints.ofInfinite F G).toMonoidHom.comp
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
      (CommAlgCat.of F (InfiniteAdeleRing F))).symm.toMonoidHom

omit [CompactSpace (AdeleQuotient F)] in
theorem infiniteInclusion_commute (h : InfiniteAdelicGL F n)
    (k : FiniteAdelicGroupPoints F G) :
    infiniteInclusion F r h * (AdelicGroupPoints.ofFinite F G).toMonoidHom k =
      (AdelicGroupPoints.ofFinite F G).toMonoidHom k * infiniteInclusion F r h :=
  (AdelicGroupPoints.factors_commute F G _ k).eq

omit [CompactSpace (AdeleQuotient F)] in
theorem exists_infiniteInclusion_mul (g : AdelicGroupPoints F G) :
    ∃ (h : InfiniteAdelicGL F n) (k : FiniteAdelicGroupPoints F G),
      g = infiniteInclusion F r h * (AdelicGroupPoints.ofFinite F G).toMonoidHom k := by
  refine ⟨GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
    (CommAlgCat.of F (InfiniteAdeleRing F)) (AdelicGroupPoints.infinite F G g),
    AdelicGroupPoints.finite F G g, ?_⟩
  change g = AdelicGroupPoints.ofInfinite F G ((GroupScheme.GeneralLinear.affinePointsEquiv
      (Fin n) (CommRingCat.of F) (CommAlgCat.of F (InfiniteAdeleRing F))).symm
      (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
        (CommAlgCat.of F (InfiniteAdeleRing F)) (AdelicGroupPoints.infinite F G g))) *
    AdelicGroupPoints.ofFinite F G (AdelicGroupPoints.finite F G g)
  rw [MulEquiv.symm_apply_apply, ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one,
    one_mul, pair_projections]

theorem cuspidalRealizationArchimedeanIsotypic_aux (S : CuspidalOperatorRealization F r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (W₁ W₂ : Submodule ℂ H)
    (hW₁ : W₁ ≤ cuspidalRealizationClosure F r S) (hW₂ : W₂ ≤ cuspidalRealizationClosure F r S)
    (h₁ : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction F r) W₁)
    (h₂ : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalL2InfiniteAction F r) W₂) :
    ∃ u : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : InfiniteAdelicGL F n) (x y : W₁),
      (y : H) = canonicalL2InfiniteAction F r g x →
        (u y : H) = canonicalL2InfiniteAction F r g (u x) :=
  Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute π
    (norm_canonicalL2RightAction hG)
    (isIrreducibleSubrepresentation_cuspidalRealizationClosure F r S hS)
    (infiniteInclusion F r) (AdelicGroupPoints.ofFinite F G).toMonoidHom
    (infiniteInclusion_commute F r) (exists_infiniteInclusion_mul F r) hW₁ hW₂ h₁ h₂

end Langlands.Automorphic.DivisionHeckeClass

namespace Langlands.Automorphic.DivisionHeckeClass

/-- **The closure of a cuspidal representation of `GL_n` is isotypic at the archimedean
place.** -/
theorem cuspidalRealizationArchimedeanIsotypic :
    CuspidalRealizationArchimedeanIsotypicStatement := by
  intro E _ _ _ r S hS W₁ W₂ hW₁ hW₂ h₁ h₂
  exact cuspidalRealizationArchimedeanIsotypic_aux E r S hS W₁ W₂ hW₁ hW₂ h₁ h₂

end Langlands.Automorphic.DivisionHeckeClass
