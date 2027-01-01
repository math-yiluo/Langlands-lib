import Langlands.Representation.Aubert.Twisted.RankEquivalence
import Langlands.Representation.Aubert.General.RationalAubertExactProof
import Langlands.Representation.Category.ConstituentSerre

/-! # The abelian finite-length Aubert rank categories -/

noncomputable section
open scoped Classical CategoryTheory.MonObj ZeroObject
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.SmoothRep

variable (H : Type u) [Group H] [TopologicalSpace H]

/-- The group-algebra finite-length condition defines a Serre class. -/
instance finiteLengthProperty_isSerreClass : (finiteLengthProperty.{u,v} H).IsSerreClass where
  exists_zero := by
    let Z : SmoothRep.{0,u,v} ℂ H := 0
    have hz : 𝟙 Z = 0 := (isZero_zero _).eq_of_src _ _
    have h : Subsingleton Z := ⟨fun x y => by
      have h0 (z : Z) : z = 0 := congrArg (fun f => hom f z) hz
      exact (h0 x).trans (h0 y).symm⟩
    let : Subsingleton Z.representation.asModule := h
    exact ⟨Z, isZero_zero _, IsFiniteLength.of_subsingleton⟩
  prop_of_mono f _ h := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective f
    ((mono_iff_injective f).mp inferInstance) h
  prop_of_epi f _ h := IsFiniteLength.of_surjective h
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f))
    ((epi_iff_surjective f).mp inferInstance)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have hc := hasFiniteLength_of_iso (actualCokernelIsoOfShortExact hS).symm h₃
    have he := isShortExact_cokernelπ S.f ((mono_iff_injective _).mp hS.mono_f)
    apply Module.length_ne_top_iff.mp
    change repLength S.X₂.representation ≠ ⊤
    rw [repLength_eq_add_of_exact _ _ he.1 he.2.1 he.2.2]
    rw [ne_eq, ENat.add_eq_top, not_or]
    exact ⟨Module.length_ne_top_iff.mpr h₁, Module.length_ne_top_iff.mpr hc⟩

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep Twisted
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology


/-- The rank inclusion retains the finite-length proof. -/
abbrev rationalRankInclusion :
    (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategory ⥤
      (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory :=
  ObjectProperty.ιOfLE (fun _ h => h.1)

instance rationalFiniteRank_isSerreClass :
    (rationalFiniteRank.{u,v} hG i ν hi hν t).IsSerreClass := by
  let R := irreducibleSubquotientsProperty (fun π : aubertReps.{u,v} hG =>
    ∃ I : Finset (SimpleRoot i ν), I.card = t ∧ rationalAubertSeries hG i ν hi hν I π)
  change ((finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)) ⊓ R).IsSerreClass
  let P := finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)
  exact {
    exists_zero := ⟨0, isZero_zero _, P.prop_zero, R.prop_zero⟩
    prop_of_mono := fun f _ h => ⟨P.prop_of_mono f h.1, R.prop_of_mono f h.2⟩
    prop_of_epi := fun f _ h => ⟨P.prop_of_epi f h.1, R.prop_of_epi f h.2⟩
    prop_X₂_of_shortExact := fun h a b =>
      ⟨P.prop_X₂_of_shortExact h a.1 b.1, R.prop_X₂_of_shortExact h a.2 b.2⟩ }

instance rationalFiniteRank_isClosedUnderBinaryProducts :
    (rationalFiniteRank.{u,v} hG i ν hi hν t).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact (rationalFiniteRank.{u,v} hG i ν hi hν t).prop_of_iso
      (IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
      ((rationalFiniteRank.{u,v} hG i ν hi hν t).prop_biprod (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))

instance rationalFiniteRank_isClosedUnderFiniteProducts :
    (rationalFiniteRank.{u,v} hG i ν hi hν t).IsClosedUnderFiniteProducts := .mk'

instance rationalFiniteRank_preservesFiniteLimits :
    PreservesFiniteLimits (rationalFiniteRank.{u,v} hG i ν hi hν t).ι := by
  have := (rationalFiniteRank.{u,v} hG i ν hi hν t).preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance rationalFiniteRank_preservesFiniteColimits :
    PreservesFiniteColimits (rationalFiniteRank.{u,v} hG i ν hi hν t).ι := by
  have := (rationalFiniteRank.{u,v} hG i ν hi hν t).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

namespace Connected

/-- A fixed support size, allowing all association classes of this size. -/
abbrev Rank := (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategory

variable [LinearOrder (SimpleRoot i ν)]

/-- The restriction of the actual connected Aubert functor. -/
abbrev action : Rank.{u,v} hG i ν hi hν t ⥤ Rank.{u,v} hG i ν hi hν t :=
  onProperty (rationalAubertFunctor.{u,v} hG i ν hi hν) (rationalFiniteRank.{u,v} hG i ν hi hν t)
    (rationalAubertFunctor_finiteRank.{u,v} hG i ν hi hν t)

/-- The restricted functor agrees with the finite-length action on the nose. -/
theorem action_inclusion :
    action.{u,v} hG i ν hi hν t ⋙ rationalRankInclusion hG i ν hi hν t =
      rationalRankInclusion hG i ν hi hν t ⋙ rationalAubertAction hG i ν hi hν := rfl

/-- Comparison with the terminal functor on this rank. -/
def actionIso : action.{u,v} hG i ν hi hν t ≅ rationalRankAction.{u,v} hG i ν hi hν t :=
  ((rationalFiniteRank.{u,v} hG i ν hi hν t).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (show (rationalFiniteRank.{u,v} hG i ν hi hν t) ≤
      rationalAubertRank.{u,v} hG i ν hi hν t from fun _ h => h.2))
      (rationalAubertRankIso.{u,v} hG i ν hi hν t))

instance action_isEquivalence : (action.{u,v} hG i ν hi hν t).IsEquivalence := by
  have := rationalRankAction_isEquivalence.{u,v} hG i ν hi hν rationalAubertExact t
  exact Functor.isEquivalence_of_iso (actionIso.{u,v} hG i ν hi hν t).symm

end Connected
end Langlands.Aubert.General.RationalPointFamily
