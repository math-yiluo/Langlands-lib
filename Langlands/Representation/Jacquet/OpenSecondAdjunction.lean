import Langlands.Representation.Jacquet.OpenDynamic
import Langlands.Representation.Aubert.General.SecondAdjointnessCell
import Langlands.Representation.Aubert.General.CompactQuotientNaturalDuality
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.BruhatTits.Unipotent.JacquetCompactContainmentProof
import Langlands.BruhatTits.Unipotent.CompactOpenContainmentProof

/-! # Second adjunction for a full parabolic with an open dynamic chart -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Langlands.AlgebraicGeometry.PointTopology
universe u g v

/-- The restriction of an embedding to the inverse image of a subgroup
contained in its range is a topological group isomorphism. -/
def radicalRestriction {H : Type u} [Group H] [TopologicalSpace H]
    {Γ : Type g} [Group Γ] [TopologicalSpace Γ] (e : H →* Γ) (he : IsEmbedding e)
    (U : Subgroup Γ) (hU : U ≤ e.range) : U.comap e ≃ₜ* U := by
  let f : U.comap e →* U := (e.comp (U.comap e).subtype).codRestrict U (fun x => x.2)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (he.injective (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hU y.property
    exact ⟨⟨x, show e x ∈ U from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  let i := MulEquiv.ofBijective f hf
  refine { toMulEquiv := i
           continuous_toFun := (he.continuous.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := ?_ }
  apply Continuous.subtype_mk
  apply he.continuous_iff.mpr
  change Continuous (fun x : U => (i (i.symm x) : Γ))
  simp only [i.apply_symm_apply]
  exact continuous_subtype_val

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance openSecondTopology : TopologicalSpace (rationalPoints G) := pointTopology

namespace OpenDynamic
variable {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {Γ : Type g} [Group Γ] [TopologicalSpace Γ] {e : rationalPoints G →* Γ}
  {P M U O Q : Subgroup Γ} (B : OpenDynamic χ e U M O)

include B in
omit [T2Space k] in
/-- Every compact set in the full radical lies in a compact subgroup there. -/
theorem compactLimit : Jacquet.Localization.IsLimitOfCompactSubgroups U := by
  let i := radicalRestriction e B.embedding.isEmbedding U B.upper_range
  have h : Jacquet.Localization.IsLimitOfCompactSubgroups (U.comap e) := by
    rw [B.upper]
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    exact BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
      BruhatTits.dynamicUnipotentCompactOpenContainment k G B.reductive χ
  intro S hS
  obtain ⟨K,hK,hSK⟩ := h _ (hS.image i.symm.continuous)
  exact ⟨K.map i.toMonoidHom, hK.image i.continuous,
    fun x hx => ⟨i.symm x, hSK ⟨x,hx,rfl⟩, i.apply_symm_apply x⟩⟩

include B in
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k] in
/-- For a point in the opposite radical the unipotent factor of its parabolic
factorization lifts. The Levi factor then lifts as well. -/
theorem eq_one_of_mem (h : IsSemidirectDecomposition P M U)
    (x : Γ) (hx : x ∈ P) (ho : x ∈ O) : x = 1 := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := B.reductive.isSeparated
  let m := h.projection ⟨x,hx⟩
  have hu : (m : Γ)⁻¹ * x ∈ U := h.projection_inv_mul_mem ⟨x,hx⟩
  obtain ⟨a,ha⟩ := B.lower_range ho
  obtain ⟨b,hb⟩ := B.upper_range hu
  have hA : a ∈ O.comap e := show e a ∈ O by rwa [ha]
  have hB : b ∈ U.comap e := show e b ∈ U by rwa [hb]
  have hC : a * b⁻¹ ∈ M.comap e := by
    change e _ ∈ M
    rw [map_mul, map_inv, ha, hb, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact m.property
  rw [B.lower] at hA
  rw [B.upper] at hB
  rw [B.levi] at hC
  have hz := dynamic_opposite_factorization_unique χ a hA 1 (Subgroup.one_mem _)
    1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _) _ hC _ hB (by simp)
  rw [← ha, hz.1, map_one]

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  [LocallyCompactSpace Γ] [NonarchimedeanGroup Γ] [T2Space Γ]

include B in
/-- Second adjointness for normalized induction on the full group. The
opposite decomposition uses the same Levi. The Haar conditions are imposed
on the actual groups, including their components. -/
theorem secondAdjunction (h : IsSemidirectDecomposition P M U)
    (op : IsSemidirectDecomposition Q M O) (hP : IsClosed (P : Set Γ))
    (hU : IsClosed (U : Set Γ)) (hO : IsClosed (O : Set Γ))
    (hproj : Continuous h.projection) [CompactSpace (Induction.LeftQuotient P)]
    (hmod : ∀ g : Γ, Measure.modularCharacter g = 1)
    (hδ : letI : LocallyCompactSpace P := hP.locallyCompactSpace
          ∀ q : P, Measure.modularCharacter q =
            (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
    (hrec : ∀ x : M, HaarModulus.closedRestrictCharacter O hO M op.levi_le_normalizer x *
      HaarModulus.closedRestrictCharacter U hU M h.levi_le_normalizer x = 1) :
    Nonempty (normalizedInductionFunctor.{g,max g v} h hU ⊣ jacquetFunctor.{g,max g v} op hO) := by
  let : MeasurableSpace Γ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  obtain ⟨a,hB,Ψ,hΨ⟩ := exists_isStableLiftDuality_of_openDynamic.{u,g,max g v}
    _ _ O M U B.opposite hO hU op.levi_le_normalizer h.levi_le_normalizer hrec
  obtain ⟨meas,C,hC⟩ := exists_isNaturalIntegralDuality_of_compactSpace.{g,max g v}
    h hU hP hproj hmod hδ
  exact nonempty_secondAdjunction_of_stableLift.{g,v} (h := h) (hU := hU)
    (isUnimodularModulus_of_isLimitOfCompactSubgroups U hU B.compactLimit)
    hproj (B.eq_one_of_mem h) hO op.levi_le_normalizer
    (fun f g hfg => jacquetFunctor_map_isShortExact op hO B.opposite.compactLimit f g hfg)
    ⊤ meas C hC a hB Ψ hΨ

end OpenDynamic
end Langlands.Aubert.General.RationalPointFamily
