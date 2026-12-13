import Langlands.BaseChange.Unitary.UnramifiedUniformFixedVectorFourierImageReduction
import Langlands.BaseChange.Unitary.UnramifiedFourierArrows
import Langlands.BaseChange.Unitary.UnramifiedFourierDescent
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflectionsProof
import Langlands.BaseChange.Unitary.UnitaryScalarCommutantIrreducibleProof
import Langlands.BaseChange.Unitary.PrincipalSeriesAdmissibility

/-! # The fixed-vector Fourier image from polynomial intertwining and the Weyl groupoid -/
noncomputable section

universe u

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open _root_.AlgebraicGeometry (IsAffineHom IsAffine isAffine_of_isAffineHom Smooth)
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General
open Langlands.Aubert.General.RepresentedParabolic (pointImage)
open Langlands.GroupScheme
open Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable {T : TorusCoordinates B} (R : RootData T) [IsTopologicalGroup G] [LocallyCompactSpace G]

open FourierImage CompactSections

set_option maxHeartbeats 1500000 in
/-- The algebraic fixed-space image criterion for rational Borel models. -/
theorem unramifiedUniformFixedVectorFourierImageReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : UnramifiedUniformFixedVectorFourierImageReduction R M RM := by
  classical
  intro hI hC hP hGroup χ hχ D hD H hH L hL hcomm
  let T := B.borel
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  let : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  let : NonarchimedeanGroup (rationalPoints M.group) := by
    constructor
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.group)).mp (BruhatTits.rationalPoint_isLocallyProfinite k M.group)).2 V hV
    exact ⟨K, hK⟩
  let e : rationalPoints M.group ≃ₜ* G :=
    { toMulEquiv := M.points
      continuous_toFun := M.topology.continuous
      continuous_invFun := (M.points.toEquiv.isHomeomorph_iff.mp M.topology).2 }
  let : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  let : SecondCountableTopology (rationalPoints M.group) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable k M.group M.reductive
  let : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  let : NonarchimedeanGroup G :=
    NonarchimedeanGroup.nonarchimedean_of_emb e.toMonoidHom e.toHomeomorph.isOpenEmbedding
  have hB := M.isBorelPair.1.isParabolicSubgroup
  let : CompactSpace (Induction.LeftQuotient (pointImage M.borelMap)) :=
    RepresentedParabolic.arbitraryParabolicQuotientCompact k M.group M.reductive
      M.borel M.borelMap hB
  let : CompactSpace (Induction.LeftQuotient T.P) :=
    (Homeomorph.Quotient.congr e.toHomeomorph (fun x y => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ pointImage M.borelMap ↔ e y * (e x)⁻¹ ∈ B.borel.P
      rw [← map_inv e, ← map_mul e, ← M.borel_eq]
      exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom)
        M.points.injective).symm)).compactSpace
  have hG : ∀ g : G, Measure.modularCharacter g = 1 := by
    intro g
    simpa only [e.apply_symm_apply] using
      (modularCharacter_continuousMulEquiv e (e.symm g)).trans
        (RationalPointFamily.rationalReductiveUnimodularity k M.group M.reductive
          standardCocharacter (e.symm g))
  have hU (x : rationalPoints M.group) :
      x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ T.U := by
    change x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ B.borel.U
    rw [← M.radical_eq]
    exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom) M.points.injective).symm
  let eU := subgroupEquivOfMem e (pointImage (M.radicalMap ≫ M.borelMap)) T.U hU
  have hUc : Jacquet.Localization.IsLimitOfCompactSubgroups T.U := by
    intro C hC
    obtain ⟨K, hK, hCK⟩ := RepresentedParabolic.isLimitOfCompactSubgroups_pointImage_radical
      M.borelMap M.radicalMap hB.isClosedSubgroup M.isRadical.1 (eU.symm '' C)
      (hC.image eU.symm.continuous)
    refine ⟨K.map eU.toMonoidHom, hK.image eU.continuous, ?_⟩
    intro x hx
    exact ⟨eU.symm x, hCK ⟨x, hx, rfl⟩, eU.apply_symm_apply x⟩
  have hδU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U hUc
  let : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  let : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  borelize (↥T.M)
  have hM (m : T.M) : Measure.modularCharacter m = 1 := by
    rw [modularCharacter_eq_innerConjugation]
    have he : innerConjugation m = ContinuousMulEquiv.refl T.M := by
      apply DFunLike.ext
      intro n
      change m * n * m⁻¹ = n
      have hcomm : m * n = n * m := by
        obtain ⟨x, rfl⟩ := M.torusPoints_surjective m
        obtain ⟨y, rfl⟩ := M.torusPoints_surjective n
        rw [← map_mul, ← map_mul, mul_comm x y]
      rw [hcomm, mul_inv_cancel_right]
    rw [he, mulEquivHaarChar_refl]
  let d := B.decomposition
  have hd : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact KazhdanPatterson.continuous_triple_projection T
  have hδ (p : T.P) : Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P d.le_normalizer p : ℝ≥0) := by
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      d.modularCharacter_eq_restrictCharacter_of_unimodular hd hM
        (by simpa only [IsUnimodularModulus, HaarModulus.closedNormalizerCharacter_eq]
          using hδU) p
  let A := χ.smoothCharacter.toSmoothRep
  have hAu : IsUnitarizable A.representation := by
    let c : InnerProductSpace.Core ℂ ℂ := InnerProductSpace.toCore
    refine ⟨{ toInnerProductCore := c, invariant := ?_ }⟩
    intro m
    change ∀ v w : ℂ,
      inner ℂ ((χ.toMonoidHom m : ℂ) • v) ((χ.toMonoidHom m : ℂ) • w) = inner ℂ v w
    intro v w
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hχ m,
      Complex.ofReal_one, one_pow, one_mul]
  let E := SmoothRep.equivOfIso (B.trivialRadical.normalizedInductionIso d rfl hδU A)
  borelize G
  have hunit : IsUnitarizable (B.principalSeries χ).representation :=
    (isUnitarizable_iff_of_equiv E).mpr
      (normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace d T.closed_U
        T.closed_P hG hδ A hAu)
  have hadm := B.isAdmissible_principalSeries (KazhdanPatterson.continuous_triple_projection T) χ
  have hsem := admissibleUnitarySemisimplicity G (compactOpenCofinal_of_nonarchimedean G)
    (B.principalSeries χ) (B.principalSeries χ).representation hadm hunit
  have : Finite (relativeWeylGroup RM.splitInclusion) :=
    M.reductive.finite_relativeWeylGroup _ RM.isMaximalSplitTorus_splitInclusion
  have : Finite B.W := Finite.of_surjective RM.relativeWeylEquiv RM.relativeWeylEquiv.surjective
  have hR := (unramifiedRelativeWeylReflections R M RM).1
  let χ₀ : B.UnitaryParameters := ⟨χ, hχ⟩
  have : Module.Finite ℂ (Fixed H χ₀) := hadm.2 H
  let := weylAction hC.2.1
  have hact (w : B.W) (ψ : B.UnitaryParameters) :
      (w • ψ).val.toMonoidHom = ψ.val.weylCharacter w := rfl
  have hIw := isIwasawa hI hC
  choose a ha using fun ψ => exists_flat hI hIw (H := H) hH χ₀ ψ
  obtain ⟨C, F, hs, hF, hLaur, h0⟩ := interpolate a ha hI hC hact hP hGroup D hD L hL hcomm
  obtain ⟨c, hc⟩ := descent a ha hI hIw RM hR hUc hact C hs F hF hLaur hsem
  refine ⟨c, fun v hv => ?_⟩
  obtain ⟨f, hf⟩ := (a χ₀).surjective ⟨v, hv⟩
  have heq : sectionMap a χ₀ f = v := congrArg Subtype.val hf
  exact heq ▸ ((hc f).trans (h0 f))

end Langlands.BaseChange.Unitary.PrincipalSeries
