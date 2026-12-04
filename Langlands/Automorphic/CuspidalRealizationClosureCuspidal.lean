import Langlands.Automorphic.GeneralLinearCuspidalRealizationSummandProof
import Langlands.Automorphic.GeneralLinearCuspidalMultiplicityOneReduction
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Automorphic.RealizationSummandClassMap
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # The closure of a cuspidal realization lies in the cuspidal subspace of `L²([GL_{r+1}])`

Let `F` be a number field with compact adele quotient and `S` a cuspidal operator realization of
`GL_{r+1}` whose forms induce continuous functions on the positive rational quotient of the
canonical split component (positive descent). Then the closure `V_S =
cuspidalRealizationClosure F r S` of the span of the `L²` classes of the forms of `S` lies in the
canonical almost-everywhere cuspidal subspace of `L²([GL_{r+1}])`
(`cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis

local instance cuspidalClosureGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalClosureGeneralLinearSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

/-- The image of a submodule under a linear isometric equivalence commutes with closure. -/
theorem topologicalClosure_map_linearIsometryEquiv {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (M : Submodule ℂ X) :
    (M.map (e.toLinearEquiv : X →ₗ[ℂ] Y)).topologicalClosure =
      M.topologicalClosure.map (e.toLinearEquiv : X →ₗ[ℂ] Y) := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.map_coe,
    Submodule.topologicalClosure_coe]
  exact (e.toHomeomorph.image_closure (M : Set X)).symm

/-- The closure in the ambient space of the image of a submodule of a closed subspace is the
image of its closure in the subspace. -/
theorem topologicalClosure_map_subtype {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (S : Submodule ℂ X) (hS : IsClosed (S : Set X)) (M : Submodule ℂ S) :
    (M.map S.subtype).topologicalClosure = M.topologicalClosure.map S.subtype := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.map_coe,
    Submodule.topologicalClosure_coe]
  simp only [Submodule.coe_subtype]
  exact hS.isClosedEmbedding_subtypeVal.closure_image_eq (M : Set S)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **The closure of a cuspidal realization is cuspidal.** For a cuspidal operator realization
`S` of `GL_{r+1}` with positive descent to the canonical split component, the closure `V_S` of
the span of the `L²` classes of its forms lies in the canonical almost-everywhere cuspidal
subspace of `L²([GL_{r+1}])`. -/
theorem cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule
    (S : CuspidalOperatorRealization F r)
    (hdesc : RealizationSummand.HasPositiveDescent F r
      (canonicalTorus F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))
      (canonicalComponent F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) S) :
    cuspidalRealizationClosure F r S ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))) := by
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
  let hG := isConnectedReductive_generalLinear F (Fin (r + 1))
  have := canonical_finiteIndex F G hG
  have := AdelicGroupPoints.normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have : Fintype I := Fintype.ofFinite I
  have hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  obtain ⟨P, Φ, -, hcls, hclosure⟩ :=
    generalLinearCuspidalRealizationSummand F r parabolicDynamic (canonicalTorus F G)
      (canonicalComponent F G) hi I e hs.1.2 S hdesc
  let Sc := fullAEL2CuspidalSubmodule F G parabolicDynamic hG (canonicalTorus F G)
    (canonicalComponent F G) hi I e hs.1.2
  have hSc : IsClosed (Sc : Set (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G
      (canonicalTorus F G) (canonicalComponent F G)))) := by
    exact (fullAEL2CuspidalClosedSubmodule F G parabolicDynamic hG (canonicalTorus F G)
      (canonicalComponent F G) hi I e hs.1.2).isClosed
  have hset : {φ | ∃ f : S.Space,
      IsCanonicalGeneralLinearFormClass F r φ (S.realization.toContinuous f)} =
      ((((LinearMap.range Φ).map Sc.subtype).map
        ((canonicalL2Equiv F G).toLinearEquiv : _ →ₗ[ℂ] _) : Submodule ℂ (Lp ℂ 2
          (canonicalMeasure F G))) : Set (Lp ℂ 2 (canonicalMeasure F G))) := by
    ext φ
    constructor
    · rintro ⟨f, hf⟩
      have h1 : (canonicalL2Equiv F G).symm φ = (Φ f : Lp ℂ 2 _) :=
        GeneralLinearCuspidalMultiplicityOne.isGeneralLinearFormClass_unique F r _ _ hf (hcls f)
      refine ⟨(Φ f : Lp ℂ 2 _), ⟨Φ f, ⟨f, rfl⟩, rfl⟩, ?_⟩
      rw [← h1]
      exact (canonicalL2Equiv F G).apply_symm_apply φ
    · rintro ⟨ψ, ⟨y, ⟨f, rfl⟩, rfl⟩, rfl⟩
      refine ⟨f, ?_⟩
      have key : IsGeneralLinearFormClass F r (canonicalTorus F G) (canonicalComponent F G)
          ((canonicalL2Equiv F G).symm ((canonicalL2Equiv F G) (Φ f : Lp ℂ 2 _)))
          (S.realization.toContinuous f) := by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact hcls f
      exact key
  have hclos : cuspidalRealizationClosure F r S =
      (P.map Sc.subtype).map ((canonicalL2Equiv F G).toLinearEquiv : _ →ₗ[ℂ] _) := by
    change (Submodule.span ℂ _).topologicalClosure = _
    rw [hset, Submodule.span_eq, topologicalClosure_map_linearIsometryEquiv,
      topologicalClosure_map_subtype Sc hSc, hclosure]
  intro φ hφ
  rw [hclos] at hφ
  obtain ⟨x, ⟨y, -, rfl⟩, rfl⟩ := hφ
  apply (mem_canonicalFullAEL2CuspidalSubmodule_iff F G centralSplitTorusCharacter
    parabolicDynamic hG _).mpr
  change (canonicalL2Equiv F G).symm (canonicalL2Equiv F G y.val) ∈ _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact y.2

end Langlands.Automorphic.DiscreteHeckeIsolation
