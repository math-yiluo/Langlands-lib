import Langlands.Global.AdelicIntrinsicNestedRootFunctional
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.GroupScheme.Rational.StandardLeviTwistedRootSupport
import Langlands.Global.AdelicEisensteinRegularityParabolicTransport

/-! # Regularity after transport to a Bruhat cell's intrinsic parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J) (w : b.Index)

local notation "P" => fam.simpleRootsOfIndex I
local notation "Q" => fam.simpleRootsOfIndex J
local notation "low" => fam.intrinsicStandardFamily J
local notation "B" => b.targetIndex w
local notation "L" => fam.intrinsicStandardIndex J B (b.targetIndex_le w)
local notation "W" => schemeWeylCharacterAction fam.i
local notation "rI" => fam.rootPresentation I
local notation "rB" => fam.rootPresentation B
local notation "rL" => NestedLeviParabolic.intrinsicRootPresentation (fam := fam) (b.targetIndex_le w)

private local instance : IsAffineHom (fam.M J).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)

omit [NumberField F] in
private theorem mem_closure_targetRoots {χ : characterLattice fam.T}
    (hχ : χ ∈ positiveRelativeRoots (fam.torus J) fam.ν) :
    χ ∈ AddSubmonoid.closure (rootSet fam.i fam.ν Q) := by
  rw [show rootSet fam.i fam.ν Q = J.val from
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)]
  rw [← (fam.intrinsicStandardRootData J).2.2.1]
  exact positiveRelativeRoots_subset_closure_simpleRelativeRoots _ _ hχ

omit [NumberField F] in
private theorem inverseWeyl_mem_positiveRoots {χ : characterLattice fam.T}
    (hχ : χ ∈ positiveRelativeRoots (fam.torus J) fam.ν) :
    W w.val⁻¹ χ ∈ positiveRelativeRoots fam.i fam.ν := by
  have hroot : χ ∈ relativeRoots fam.i :=
    relativeRoots_subset_of_factor (fam.isRepresentedBy_standardLevi J)
      (fam.torus J) (fam.torus_comp J) hχ.1
  have hβ := schemeWeylCharacterAction_mem_relativeRoots w.val⁻¹ hroot
  let hm := isMinimal_inv b.system w.property
  have hp : 0 ≤ latticePairing fam.T (W w.val⁻¹ χ) fam.ν := by
    have hc := mem_closure_targetRoots (fam := fam) hχ
    clear hχ hroot hβ
    induction hc using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ((b.realizes.2.2.1 w.val⁻¹ a).mp
        (((minimalityLengthCriterion_proof b.system) P Q w.val⁻¹).mp hm |>.2 a ha)).2.le
    | zero =>
      rw [(W w.val⁻¹).map_zero]
      change 0 ≤ ((latticePairing fam.T).flip fam.ν) 0
      rw [LinearMap.map_zero]
    | add x y _ _ hx hy => simpa only [map_add, LinearMap.add_apply] using add_nonneg hx hy
  exact ⟨hβ, lt_of_le_of_ne hp (fam.generic _ hβ).symm⟩

private theorem inverseWeyl_restrict_ne_zero {χ : characterLattice fam.T}
    (hχ : χ ∈ positiveRelativeRoots (fam.torus J) fam.ν) (hn : (low).f L ≫ χ ≠ 0) :
    fam.f I ≫ W w.val⁻¹ χ ≠ 0 := by
  intro hz
  let ζ := cocharacterMapInt (fam.f I) (rI).splitComponentCocharacter
  have hζ : IsStandardCocharacter fam.i fam.ν (rootSet fam.i fam.ν P) ζ := by
    rw [show rootSet fam.i fam.ν P = I.val from
      congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)]
    exact (rI).isStandard_splitComponentCocharacter
  have hz' : latticePairing fam.T (W w.val⁻¹ χ) ζ = 0 := by
    rw [← RelativeRoot.latticePairing_restrict_cocharacterMapInt, hz]
    simp
  have hmem := (b.realizes.mem_closure_intersectionSubset_iff fam.generic hζ
    (isMinimal_inv b.system w.property) (mem_closure_targetRoots (fam := fam) hχ)).mpr hz'
  apply hn
  apply (rL).restrict_eq_zero_of_mem_closure
  exact hmem

variable [Fintype (relativeWeylGroup fam.i)]

private local instance : ∀ S, Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left :=
  fun S => (fam.rootPresentation S).mono_groupHom_f

private theorem torusForm_transportedParameter (χ : characterLattice fam.T)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    fam.torusForm (fam.torusRestrictReal B (parameterRealPart F (fam.P B) (b.transportedParameter w lam)))
      ((1 : ℝ) ⊗ₜ[ℤ] χ) =
    fam.torusForm (fam.torusRestrictReal I (parameterRealPart F (fam.P I) lam))
      ((1 : ℝ) ⊗ₜ[ℤ] W w.val⁻¹ χ) := by
  let s := (b.piece w).source.inclusion
  have he := fam.rootFunctional_weylParameter (b.lift w).property (b.piece w).weylLevi
    (b.targetLeviRetraction_comp w) χ (parameterRestrict s lam)
  have hWeq (u : relativeWeylGroup fam.i) :
      relativeWeylLatticeAction fam.i u = W u := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective u
    rfl
  rw [b.lift_spec, hWeq] at he
  have hRe := congrArg Complex.re he
  rw [fam.re_rootFunctional, fam.re_rootFunctional,
    parameterRealPart_parameterRestrict,
    fam.realRootFunctional_restrictReal s (b.piece w).source.inclusion_comp,
    fam.realRootFunctional_eq, fam.realRootFunctional_eq] at hRe
  exact hRe

/-- For each Bruhat cell and each intrinsic threshold a sufficiently regular
source parameter restricts, after the actual Weyl transport, to an intrinsic
parameter satisfying that threshold. -/
def BruhatIntrinsicRegularityStatement : Prop :=
  ∀ (R : ℝ), ∃ R' : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
    (rI).IsRegularParameter (fam.isCompatible I).splitComponent.1.1.1
      fam.maximalSplit.isSplitSubtorus.1 R' lam →
    (b.piece w).target.IsIntrinsicRegularParameter (b.targetIndex_le w) R (b.transportedParameter w lam)

set_option maxHeartbeats 2600000 in
theorem bruhatIntrinsicRegularity : b.BruhatIntrinsicRegularityStatement w := by
  classical
  intro R
  let H := positiveRelativeRoots (fam.torus J) fam.ν
  let : Fintype H := ((low).maximalSplit.isSplitSubtorus.1.finite_positiveRelativeRoots
    (fam.torus J) fam.ν).fintype
  have hfactor (χ : H) := NestedLeviParabolic.exists_intrinsic_rootForm_factor (fam := fam) (J := J)
    (⟨χ.val, χ.property.1⟩ : relativeRoots (fam.torus J))
  choose c hc hcform using hfactor
  let R' := ∑ χ : H, max 0 (R / c χ)
  refine ⟨R', fun lam hlam => ?_⟩
  apply ((b.piece w).target.isIntrinsicRegularParameter_iff (b.targetIndex_le w) R
    (b.transportedParameter w lam)).mpr
  intro χ hχ hn
  let χ' : H := ⟨χ, hχ⟩
  have hlt : R / c χ' ≤ R' := (le_max_right _ _).trans
    (Finset.single_le_sum (f := fun χ => max 0 (R / c χ))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ χ'))
  have hβ : fam.f I ≫ W w.val⁻¹ χ ∈ (rI).unipotentRoots :=
    ⟨b.inverseWeyl_restrict_ne_zero w hχ hn, _, b.inverseWeyl_mem_positiveRoots w hχ, rfl⟩
  have hlam' := hlam _ hβ
  change R' < (rI).realRootFunctional (fam.isCompatible I).splitComponent.1.1.1
    fam.maximalSplit.isSplitSubtorus.1 _ (parameterRealPart F (fam.P I) lam) at hlam'
  rw [fam.realRootFunctional_eq] at hlam'
  rw [hcform χ', b.torusForm_transportedParameter w]
  rw [mul_comm]
  exact (div_lt_iff₀ (hc χ')).mp (hlt.trans_lt hlam')

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
