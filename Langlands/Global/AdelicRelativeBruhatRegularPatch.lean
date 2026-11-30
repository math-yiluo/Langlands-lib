import Langlands.Global.AdelicEisensteinRegularityParabolicTransport
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicIntrinsicLeviChamber
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicStandardBruhatParameter
import Langlands.GroupScheme.Rational.StandardLeviTwistedRootSupport

/-! # A common regular region for the source and the relative Bruhat series -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Langlands.Plancherel
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {fam : StandardParabolicFamily F G}
  {I Q : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I Q)

local notation "T" => fam.T
local notation "M" => fam.M Q
local notation "low" => fam.intrinsicStandardFamily Q
local notation "inc" => (fam.l Q ≫ fam.p Q)
local notation "act" => schemeWeylCharacterAction fam.i
private local instance : IsAffineHom (M).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

omit [NumberField F] in
private theorem intrinsicRoot_mem_ambient {β : characterLattice T}
    (hβ : β ∈ relativeRoots (low).i) : β ∈ relativeRoots fam.i := by
  let : Mono (inc).hom.hom.left :=
    ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).mono
  let : Mono (inc).hom.hom := Over.mono_of_mono_left _
  rw [← fam.torus_comp Q]
  exact roots_subset_comp inc (fam.torus Q) hβ

omit [NumberField F] in
set_option maxHeartbeats 2400000 in
/-- The inverse minimal Weyl element sends a positive Levi root outside the target
intersection to a positive ambient root outside the source Levi. -/
theorem inverseWeyl_mem_sourceUnipotentRoots (w : b.Index) {β : characterLattice T}
    (hβ : β ∈ positiveRelativeRoots (low).i (low).ν)
    (hOut : β ∉ AddSubmonoid.closure (b.targetIndex w).val) :
    act w.val⁻¹ β ∈ positiveRelativeRoots fam.i fam.ν ∧
      act w.val⁻¹ β ∉ AddSubmonoid.closure I.val := by
  let P := fam.simpleRootsOfIndex I
  let J := fam.simpleRootsOfIndex Q
  have hp : rootSet fam.i fam.ν P = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hq : rootSet fam.i fam.ν J = Q.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex Q)
  have hβJ : β ∈ AddSubmonoid.closure (rootSet fam.i fam.ν J) := by
    rw [hq, ← (fam.intrinsicStandardRootData Q).2.2.1]
    exact positiveRelativeRoots_subset_closure_simpleRelativeRoots _ _ hβ
  obtain ⟨⟨ζ, hζ⟩, _⟩ := standardCocharacter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic I.val I.property
  have hζ' : IsStandardCocharacter fam.i fam.ν (rootSet fam.i fam.ν P) ζ := hp ▸ hζ
  have hInv : IsMinimal b.system P J w.val⁻¹ := isMinimal_inv b.system w.property
  have hnn := b.realizes.pairing_weyl_nonneg_of_mem_closure hζ' hInv hβJ
  have hnz : latticePairing T (act w.val⁻¹ β) ζ ≠ 0 := fun he =>
    hOut ((b.realizes.mem_closure_intersectionSubset_iff fam.generic hζ' hInv hβJ).mpr he)
  have hpos : 0 < latticePairing T (act w.val⁻¹ β) ζ := lt_of_le_of_ne hnn (Ne.symm hnz)
  have hα := schemeWeylCharacterAction_mem_relativeRoots w.val⁻¹ (intrinsicRoot_mem_ambient hβ.1)
  have hαPos : act w.val⁻¹ β ∈ positiveRelativeRoots fam.i fam.ν := by
    rcases lt_or_gt_of_ne (fam.generic _ hα) with hneg | hpos'
    · have hroot := relativeRootSystem F G fam.connectedReductive T fam.i fam.maximalSplit
      have hNegRoot : -(act w.val⁻¹ β) ∈ positiveRelativeRoots fam.i fam.ν :=
        ⟨hroot.neg_mem_relativeRoots fam.i fam.maximalSplit.isSplitSubtorus.1 hα,
          by simpa only [map_neg, LinearMap.neg_apply] using neg_pos.mpr hneg⟩
      have hz := hζ.pairing_nonneg_of_positive fam.i fam.ν hNegRoot
      simp only [map_neg, LinearMap.neg_apply] at hz
      omega
    · exact ⟨hα, hpos'⟩
  exact ⟨hαPos, (hζ.pairing_pos_iff_not_mem_closure fam.i fam.ν hαPos).mp hpos⟩

local notation "root[" sfam "," J "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (J).val, (sfam).f J⟩, (sfam).isCompatible J⟩ :
    ParabolicRootPresentation ((sfam).p J) ((sfam).l J) ((sfam).a J))

local instance : Mono (low).i.hom.hom.left := (low).maximalSplit.isSplitSubtorus.mono
local instance : Fintype (relativeWeylGroup fam.i) :=
  @Fintype.ofFinite _ (fam.connectedReductive.finite_relativeWeylGroup _ fam.maximalSplit)
local instance : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
local instance : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := (root[fam,I]).mono_groupHom_f
local instance (J : StandardIndex F M (low).i (low).ν) :
    Mono (CommGroupScheme.groupHom ((low).f J)).hom.hom.left := (root[low,J]).mono_groupHom_f

variable (w : b.Index)

local notation "J" => b.targetIndex w
local notation "L" => fam.intrinsicStandardIndex Q J (b.targetIndex_le w)
local notation "rG" => root[fam,I]
local notation "rL" => root[low,L]
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "hAG" => (fam.isCompatible I).splitComponent.1.isSplitSubtorus.1
local notation "hAL" => ((low).isCompatible L).splitComponent.1.isSplitSubtorus.1
local notation "embedG" => fam.chamberEmbedding I
local notation "embedL" => (low).chamberEmbedding L
local notation "XG" => ComplexCharacterParameter F (fam.P I)
local notation "XL" => ComplexCharacterParameter F ((low).P L)

local notation "transParam" => ((fam.intrinsicNestedParameterEquiv (b.targetIndex_le w)).toLinearMap.comp
  (b.transportedParameter w))

omit [NumberField F] in
private theorem chamberEmbedding_intrinsic (mu : ComplexCharacterParameter F (fam.P J)) :
    embedL (parameterRealPart F ((low).P L) (fam.intrinsicNestedParameterEquiv (b.targetIndex_le w) mu)) =
      fam.chamberEmbedding J (parameterRealPart F (fam.P J) mu) := by
  let d := fam.intrinsicNestedParabolicHom (b.targetIndex_le w)
  have ht : ((low).torus L ≫ (low).l L) ≫ d = fam.torus J ≫ fam.l J := by
    let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
    apply cancel_mono_of_left (fam.p J)
    calc
      _ = ((low).torus L ≫ (low).l L ≫ (low).p L) ≫ inc := by
        simp only [Category.assoc, d, fam.intrinsicNestedParabolicHom_comp]
      _ = fam.i := ((congrArg (fun t => t ≫ inc) ((low).torus_comp L)).trans (fam.torus_comp Q))
      _ = _ := by simpa only [Category.assoc] using (fam.torus_comp J).symm
  rw [show fam.intrinsicNestedParameterEquiv (b.targetIndex_le w) mu = parameterRestrict d mu
    from LinearMap.congr_fun (fam.intrinsicNestedParameterEquiv_toLinearMap (b.targetIndex_le w)) mu]
  induction mu using TensorProduct.inductionOn with
  | tmul s ξ =>
    change s.re ⊗ₜ[ℤ] characterRestrict ((low).torus L ≫ (low).l L) (characterRestrict d ξ) =
      s.re ⊗ₜ[ℤ] characterRestrict (fam.torus J ≫ fam.l J) ξ
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, ht]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem transportedChamberEmbedding (lam : XG) :
    embedL (parameterRealPart F ((low).P L) (transParam lam)) =
      relativeWeylRealCharacterAction fam.i w.val (embedG (parameterRealPart F (fam.P I) lam)) := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, b.chamberEmbedding_intrinsic w]
  have h := fam.standardBruhatParameter I (b.sourceIndex w) J (b.piece w).source.inclusion
    (b.lift w) (b.piece w).conjugation (b.targetLeviRetraction w)
    (b.piece w).source.inclusion_comp (b.targetLeviRetraction_comp w) (b.piece w).weylLevi lam
  rw [b.lift_spec w] at h
  exact h

set_option maxHeartbeats 4600000 in
/-- For every intrinsic threshold `R` there is a source threshold `S` such that the restricted
Weyl transform of every `S`-regular source parameter, for the standard presentation of the
source parabolic, is `R`-regular for the intrinsic presentation of the target intersection in
the outer Levi. -/
theorem transferRegularity (R : ℝ) :
    ∃ S : ℝ, ∀ lam : XG, (rG).IsRegularParameter hAG hT S lam →
      (rL).IsRegularParameter hAL hT R (transParam lam) := by
  classical
  let BG := relativeWeylInvariantForm fam.i hT
  let BL := relativeWeylInvariantForm (low).i hT
  have hBG : IsWeylInvariantInnerProduct fam.i BG :=
    ⟨relativeWeylInvariantForm_symm _ _, fun _ => relativeWeylInvariantForm_pos _ _,
      relativeWeylInvariantForm_invariant _ _⟩
  have hBL : IsWeylInvariantInnerProduct (low).i BL :=
    ⟨relativeWeylInvariantForm_symm _ _, fun _ => relativeWeylInvariantForm_pos _ _,
      relativeWeylInvariantForm_invariant _ _⟩
  let Ω := positiveRelativeRoots (low).i (low).ν
  let V (β : characterLattice T) : Vstar T := (1 : ℝ) ⊗ₜ[ℤ] β
  let cost (β : characterLattice T) := max 0 (R * BG (V β) (V β) / BL (V β) (V β))
  let hFinite := (hT).finite_positiveRelativeRoots (low).i (low).ν
  let s := hFinite.toFinset
  let S := ∑ β ∈ s, cost β
  refine ⟨S, fun lam hreg => ?_⟩
  apply ((rL).isRegularParameter_iff_ambientBounds hAL hT
    (low).connectedReductive ((low).torus L) ((low).torus_comp L) R (transParam lam)).mpr
  intro β hβ hOut
  change β ∈ Ω at hβ
  change β ∉ AddSubmonoid.closure (J).val at hOut
  obtain ⟨hpos, hne⟩ := b.inverseWeyl_mem_sourceUnipotentRoots w hβ hOut
  let x := embedG (parameterRealPart F (fam.P I) lam)
  let y := relativeWeylRealCharacterAction fam.i w.val x
  have hw : relativeWeylRealCharacterAction fam.i w.val (V (act w.val⁻¹ β)) = V β := by
    rw [show V (act w.val⁻¹ β) = relativeWeylRealCharacterAction fam.i w.val⁻¹ (V β) from rfl,
      ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hBGy : BG y (V β) = BG x (V (act w.val⁻¹ β)) :=
    hw ▸ (relativeWeylInvariantForm_invariant fam.i hT w.val x (V (act w.val⁻¹ β)))
  have hbound := ((rG).isRegularParameter_iff_ambientBounds hAG hT fam.connectedReductive
    (fam.torus I) (fam.torus_comp I) S lam).mp hreg _ hpos hne
  change S < BG x (V (act w.val⁻¹ β)) at hbound
  have hβmem : β ∈ s := hFinite.mem_toFinset.mpr hβ
  have hs : R * BG (V β) (V β) / BL (V β) (V β) ≤ S :=
    (le_max_right _ _).trans (Finset.single_le_sum (f := cost) (fun _ _ => le_max_left _ _) hβmem)
  let BB : relativeRoots (low).i := ⟨β, hβ.1⟩
  let AA : relativeRoots fam.i := ⟨β, intrinsicRoot_mem_ambient hβ.1⟩
  have hLpos : 0 < BL (V β) (V β) := hBL.2.1 _
    ((low).coroots.one_tmul_ne_zero (low).i BB)
  have hGpos : 0 < BG (V β) (V β) := hBG.2.1 _
    (fam.coroots.one_tmul_ne_zero fam.i AA)
  have hCo := ArthurTruncation.sameTorus_realCoroot_eq (iL := (low).i) fam.connectedReductive
    fam.maximalSplit inc (fam.torus_comp Q) fam.coroots (low).coroots BB AA rfl
  have hg := fam.coroots.coroot_mul_form fam.i BG hBG AA y
  have hl := (low).coroots.coroot_mul_form (low).i BL hBL BB y
  change pair T y (fam.coroots.realCoroot AA) * BG (V β) (V β) = 2 * BG y (V β) at hg
  change pair T y ((low).coroots.realCoroot BB) * BL (V β) (V β) = 2 * BL y (V β) at hl
  rw [hCo] at hl
  have hKey : BL (V β) (V β) * BG y (V β) = BG (V β) (V β) * BL y (V β) := by
    linear_combination (BG (V β) (V β) / 2) * hl - (BL (V β) (V β) / 2) * hg
  have hstrict := (div_lt_iff₀ hLpos).mp (hs.trans_lt (hBGy.symm ▸ hbound))
  change R < BL (embedL (parameterRealPart F ((low).P L) (transParam lam))) (V β)
  rw [b.transportedChamberEmbedding w]
  apply lt_of_mul_lt_mul_right ?_ hGpos.le
  simpa only [mul_comm (BG y (V β)), hKey, mul_comm (BG (V β) (V β))] using hstrict

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hTr : IsSplitTorus r.data.T.toGrp)

/-- In each complex chart there is a nonempty open patch satisfying both the original
source threshold and the intrinsic threshold for the Weyl-transformed parameter. -/
def RelativeBruhatRegularPatchStatement : Prop :=
  ∀ {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] XG) (R₀ Rₗ : ℝ),
    ∃ O : Set (Fin n → ℂ), IsOpen O ∧ O.Nonempty ∧
      ∀ t ∈ O, r.IsRegularParameter hA hTr R₀ (e t) ∧
        (rL).IsRegularParameter hAL hT Rₗ (transParam (e t))

set_option maxHeartbeats 2500000 in
theorem relativeBruhatRegularPatch : b.RelativeBruhatRegularPatchStatement w r hA hTr := by
  intro n e R₀ Rₗ
  obtain ⟨S₀, hS₀⟩ := rootPresentationRegularityComparison F G (fam.P I) (fam.M I) (fam.P I) (fam.M I)
    (fam.A I) (fam.A I) (fam.p I) (fam.l I) (fam.a I) r (fam.p I) (fam.l I) (fam.a I)
    (rG) hA hTr hAG hT fam.connectedReductive (𝟙 (fam.P I)) (Category.id_comp _) rfl rfl R₀
  obtain ⟨Sₗ, hSₗ⟩ := b.transferRegularity w Rₗ
  refine ⟨{t | (rG).IsRegularParameter hAG hT (max S₀ Sₗ) (e t)},
    (rG).isOpen_regularParameter_inCoordinates hAG hT _ e,
    (rG).nonempty_regularParameter_inCoordinates hAG hT _ e, fun t ht => ?_⟩
  refine ⟨hS₀ (e t) ?_, hSₗ (e t) (fun α hα => (le_max_right _ _).trans_lt (ht α hα))⟩
  rw [parameterRestrict_id]
  exact fun α hα => (le_max_left _ _).trans_lt (ht α hα)

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
