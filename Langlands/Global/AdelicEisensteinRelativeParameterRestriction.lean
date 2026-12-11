import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Global.AdelicEisensteinModulusLine
import Langlands.Global.AdelicEisensteinAmbientShiftProof
import Langlands.Global.AdelicEisensteinRegularParameterProof

/-! # Relative imaginary Eisenstein parameters on the norm-one group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints RestrictionSplitCentre PositiveRealTorus Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)

local notation "R" => RealCharacterParameter F P
local notation "Λ" => ComplexCharacterParameter F P
local notation "H" => AdelicGroupPoints F G
local notation "Z₀" => canonicalTorus F G
local notation "i₀" => canonicalComponent F G
local notation "hi₀" => isSplitComponent_canonicalComponent F G

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsClosedImmersion p.hom.hom.left] in
/-- Remove the ambient coordinate of a parabolic parameter. -/
def eisensteinRelativeParameterProjection (hG : IsConnectedReductive G) : R →ₗ[ℝ] R :=
  LinearMap.id - (realCharacterParameterPullback p).comp (ambientParameterProjection r hG)

local notation "π" => eisensteinRelativeParameterProjection r

omit [LocallyOfFiniteType P.X.hom] in
theorem eisensteinRelativeParameterProjection_mem (hG : IsConnectedReductive G) (x : R) :
    π hG x ∈ relativeParameterSpace (F := F) p := by
  apply (ambientParameterProjection_eq_zero_iff r hG _).mp
  change ambientParameterProjection r hG
    (x - realCharacterParameterPullback p (ambientParameterProjection r hG x)) = 0
  rw [map_sub, ambientParameterProjection_pullback, sub_self]

set_option maxHeartbeats 1300000 in
/-- The parabolic modulus is fixed by removing the ambient coordinate. -/
theorem eisensteinRelativeParameterProjection_modulus (hG : IsConnectedReductive G) :
    π hG (parabolicModulusRealParameter F P) = parabolicModulusRealParameter F P := by
  let k := splitCentreParabolicLift r
  let : IsAffine (canonicalTorus F G).toGrp.X.left := (hi₀).isAffine
  let : Mono p.hom.hom := Over.mono_of_mono_left _
  have hk : IsCentral k := CoverPreimage.isCentral_of_comp_mono
    (hi₀).isCentralSplitTorus.isCentral p k (splitCentreParabolicLift_comp r)
  have hDet := Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral P k hk
  have hZero : realCharacterParameterPullback k (parabolicModulusRealParameter F P) = 0 := by
    rw [parabolicModulusRealParameter, realCharacterParameterPullback_tmul, hDet, TensorProduct.tmul_zero]
  have hPr : ambientParameterProjection r hG (parabolicModulusRealParameter F P) = 0 := by
    apply (ambientParameterProjection_eq_zero_iff r hG _).mpr
    rw [relativeParameterSpace_eq_ker_centralRestriction r, LinearMap.mem_ker]
    exact hZero
  change parabolicModulusRealParameter F P - realCharacterParameterPullback p
    (ambientParameterProjection r hG (parabolicModulusRealParameter F P)) = _
  rw [hPr, map_zero, sub_zero]

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- In a pointwise continuation of the Eisenstein series of a split-component-equivariant
inducing function, evaluation on the norm-one subgroup is unchanged by removing the ambient
coordinate of an imaginary parameter. The resulting Eisenstein value is invariant under the
positive split centre. -/
def EisensteinRelativeParameterRestrictionStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  ∀ hG : IsConnectedReductive G,
    ∀ φ : H → ℂ, IsSplitComponentEquivariant p l φ →
    ∀ (E : Λ → H → ℂ) (D : Set Λ), range (imaginaryParameter F P) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → E lam = hK.eisensteinSeries φ lam) →
    ∀ x : R,
      let f := E (imaginaryParameter F P (π hG x))
      IsLeftInvariantUnder F G (canonicalSubgroup F G) f ∧
        EqOn f (E (imaginaryParameter F P x)) (normOneSubgroup F G : Set H)

set_option maxHeartbeats 2700000 in
theorem eisensteinRelativeParameterRestriction :
    EisensteinRelativeParameterRestrictionStatement r hA hT hK := by
  intro hG φ hφ E D hI hE hReg x f
  let y := π hG x
  let lam := imaginaryParameter F P y
  have hD : lam ∈ D := hI (mem_range_self y)
  refine ⟨?_, ?_⟩
  · intro z hz g
    rw [canonicalSubgroup_eq_imageSubgroup] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hid : IsClosedSubgroup (𝟙 G) := by
      change IsClosedImmersion (𝟙 G.X.left)
      infer_instance
    let j := r.intermediateCentralFactor (𝟙 G) hid (l ≫ p) (Category.comp_id _)
      i₀ (hi₀).isCentralSplitTorus.isCentral
    have hLift : j ≫ l = splitCentreParabolicLift r := rfl
    have hj : j ≫ l ≫ p = i₀ := by
      rw [← Category.assoc, hLift, splitCentreParabolicLift_comp]
    have hRel : y ∈ relativeParameterSpace (F := F) p := eisensteinRelativeParameterProjection_mem r hG x
    have hZero : realCharacterParameterPullback (j ≫ l) y = 0 := by
      rw [hLift]
      rw [relativeParameterSpace_eq_ker_centralRestriction r, LinearMap.mem_ker] at hRel
      exact hRel
    have hPow : parameterRestrict (j ≫ l) lam = 0 := by
      rw [show lam = imaginaryParameter F P y from rfl, ← imaginaryParameter_pullback, hZero, map_zero]
    let u₀ : intrinsicSubgroup F Z₀ := ⟨u, hu⟩
    have h := eisensteinContinuation_splitCentre_mul hK r hA hT hG hφ hE hReg
      (hi₀).isCentralSplitTorus.isSplitSubtorus.1 (hi₀).isCentralSplitTorus.isCentral
      j hj u₀ hD g
    rw [hPow, InducedInnerProductIntegrable.parameterPower_zero, one_mul] at h
    exact h
  · intro g hg
    let ν := imaginaryParameter F G (ambientParameterProjection r hG x)
    have hParam : lam + parameterRestrict p ν = imaginaryParameter F P x := by
      rw [show ν = imaginaryParameter F G (ambientParameterProjection r hG x) from rfl,
        ← imaginaryParameter_pullback, show lam = imaginaryParameter F P y from rfl, ← map_add]
      congr 1
      change x - realCharacterParameterPullback p (ambientParameterProjection r hG x) +
        realCharacterParameterPullback p (ambientParameterProjection r hG x) = x
      exact sub_add_cancel _ _
    have hD' : lam + parameterRestrict p ν ∈ D := hParam ▸ hI (mem_range_self x)
    have hReg' : ∃ R₀ : ℝ, ∀ mu ∈ D, r.IsRegularParameter hA hT R₀ mu →
        E mu g = hK.eisensteinSeries φ mu g := by
      obtain ⟨R₀, hR₀⟩ := hReg
      exact ⟨R₀, fun mu _ hmu => congrFun (hR₀ mu hmu) g⟩
    have h := eisensteinContinuationAmbientShift_of_regularParameter eisensteinRegularParameter
      F G P M A p l a r hA hT hG K hK φ g (fun mu => E mu g) D (hE g) hReg' ν
      (parameterRealPart_imaginaryParameter _) lam hD hD'
    have hOne : parameterPower F G ν g = 1 :=
      InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero ν
        ((characterLog_eq_zero_iff F G g).mpr hg)
    change E (lam + parameterRestrict p ν) g = parameterPower F G ν g * E lam g at h
    rw [hParam, hOne, one_mul] at h
    exact h.symm

end Langlands.Global
