import Langlands.Global.AdelicRelativeWavePacketDescentProof
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicCharacterParameterEquivalences
import Langlands.Global.AdelicTopEisensteinContinuation

/-! # The imaginary modulus line and its ambient unitary character -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]

/-- The real character parameter of the parabolic modulus. -/
def parabolicModulusRealParameter (F : Type) [Field F] (P : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] : RealCharacterParameter F P :=
  (1 : ℝ) ⊗ₜ[ℤ] Lie.adjointDeterminantCharacter P

omit [NumberField F] in
/-- A logarithmic direction that is nonzero on the modulus gives an injective central
scalar on the imaginary affine line in the real modulus direction. -/
theorem injective_monicScalar_modulusLine (base : RealCharacterParameter F P) (C : RealCharacterDual F P)
    (hC : C (Lie.adjointDeterminantCharacter P) ≠ 0) :
    Function.Injective fun t : ℝ => complexParameterPairing F P
      (halfModulusParameter F P + imaginaryParameter F P (base + t • parabolicModulusRealParameter F P)) C := by
  let κ₀ := complexParameterPairing F P (halfModulusParameter F P + imaginaryParameter F P base) C
  let w := Lie.adjointDeterminantCharacter P
  have hAff (t : ℝ) : complexParameterPairing F P
      (halfModulusParameter F P + imaginaryParameter F P (base + t • parabolicModulusRealParameter F P)) C =
      κ₀ + (t : ℂ) * (Complex.I * (C w : ℂ)) := by
    rw [show imaginaryParameter F P (base + t • parabolicModulusRealParameter F P) =
      imaginaryParameter F P base + imaginaryParameter F P (t • parabolicModulusRealParameter F P) from map_add _ _ _,
      ← add_assoc, map_add, LinearMap.add_apply, ConstantTermDecay.complexParameterPairing_imaginaryParameter]
    simp only [parabolicModulusRealParameter, map_smul, LinearMap.smul_apply, smul_eq_mul,
      realParameterPairing_tmul, one_mul, Complex.ofReal_mul]
    rw [mul_left_comm Complex.I]
  intro s t h
  simp only [hAff] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hC))
    (add_left_cancel h))

section Matching

variable {M : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Z₀" => RestrictionSplitCentre.canonicalSubgroup F G

/-- Along the imaginary line in the parabolic modulus direction, the Eisenstein family's
unitary ambient split-centre character is fixed and extends to an ambient imaginary parameter. -/
def EisensteinModulusLineCovarianceStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  IsConnectedReductive G →
  ∀ φ : H → ℂ, IsSplitComponentEquivariant p l φ →
  ∀ (E : Λ → H → ℂ) (D : Set Λ), range (imaginaryParameter F P) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
    ∀ base : RealCharacterParameter F P, ∃ w : RealCharacterParameter F G,
      ∀ (t : ℝ) (z : Z₀) (x : H),
        let lam := imaginaryParameter F P (base + t • parabolicModulusRealParameter F P)
        E lam (z.val * x) = parameterPower F G (imaginaryParameter F G w) z.val * E lam x

omit [NumberField F] in
private theorem imaginaryParameter_pullback {S Q : GroupScheme (Spec (CommRingCat.of F))}
    (j : S ⟶ Q) (w : RealCharacterParameter F Q) :
    parameterRestrict j (imaginaryParameter F Q w) =
      imaginaryParameter F S (realCharacterParameterPullback j w) := by
  induction w using TensorProduct.inductionOn with
  | tmul t χ => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

set_option maxHeartbeats 2300000 in
theorem eisensteinModulusLineCovariance : EisensteinModulusLineCovarianceStatement r hA hT hK := by
  intro hG φ hφ E D hAxis hE hReg base
  let S := RestrictionSplitCentre.canonicalTorus F G
  let i := RestrictionSplitCentre.canonicalComponent F G
  let h := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  let hS := h.isCentralSplitTorus.isSplitSubtorus.1
  let : IsAffine S.toGrp.X.left := h.isAffine
  have hId : IsClosedSubgroup (𝟙 G) := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  obtain ⟨b, hb⟩ := r.exists_intermediateSplitComponentFactor (𝟙 G) hId (l ≫ p)
    (Category.comp_id _) i h.isCentralSplitTorus.isCentral hS
  let j := b ≫ a
  let k := j ≫ l
  have hj : j ≫ l ≫ p = i := by simpa only [j, Category.assoc] using hb
  have hk : k ≫ p = i := by rw [← Category.assoc] at hj; exact hj
  let := r.isCompatible.parabolic.isClosedSubgroup.mono
  let : Mono p.hom.hom := Over.mono_of_mono_left _
  have hCentral : IsCentral k :=
    CoverPreimage.isCentral_of_comp_mono h.isCentralSplitTorus.isCentral p k hk
  have hDet : characterRestrict k (Lie.adjointDeterminantCharacter P) = 0 :=
    Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral P k hCentral
  have hZero : realCharacterParameterPullback k (parabolicModulusRealParameter F P) = 0 := by
    rw [parabolicModulusRealParameter, realCharacterParameterPullback_tmul, hDet, TensorProduct.tmul_zero]
  let e := realCharacterParameterPullbackEquiv (F := F) i
    (RestrictionSplitCentre.canonical_characterRestrict_injective F G centralSplitTorusCharacter hG)
    (RestrictionSplitCentre.canonical_finiteIndex F G hG)
  let w := e.symm (realCharacterParameterPullback k base)
  have hw : realCharacterParameterPullback i w = realCharacterParameterPullback k base := by
    rw [← realCharacterParameterPullbackEquiv_apply i _ _]
    exact e.apply_symm_apply _
  refine ⟨w, ?_⟩
  intro t z x lam
  have hRestrict : parameterRestrict (j ≫ l) lam = parameterRestrict i (imaginaryParameter F G w) := by
    change parameterRestrict k (imaginaryParameter F P (base + t • parabolicModulusRealParameter F P)) = _
    rw [imaginaryParameter_pullback, imaginaryParameter_pullback, hw, map_add, map_smul, hZero, smul_zero, add_zero]
  have hZ : z.val ∈ PositiveRealTorus.imageSubgroup F S G i := by
    rw [← RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup]
    exact z.property
  obtain ⟨s, hs, hsz⟩ := hZ
  let s₀ : intrinsicSubgroup F S := ⟨s, hs⟩
  have hs₀ : positivePointMap F G S i s₀ = z.val := hsz
  have hL : lam ∈ D := hAxis (mem_range_self (base + t • parabolicModulusRealParameter F P))
  have hCov := eisensteinContinuation_splitCentre_mul hK r hA hT hG hφ hE hReg
    hS h.isCentralSplitTorus.isCentral j hj s₀ hL x
  rw [hRestrict, parameterPower_parameterRestrict, ← show positivePointMap F G S i s₀ = map F S.toGrp G i s₀.val from rfl,
    hs₀] at hCov
  exact hCov

end Matching

section Twist

variable [LocallyOfFiniteType G.X.hom] {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "form" => IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
  (K.comap (ofInfinite F G).toMonoidHom) rho

omit [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] in
/-- Multiplying an automorphic test by an ambient imaginary parameter character preserves
its automorphy. This is the full-group height twist for the identity parabolic. -/
theorem ambientImaginaryTwistAutomorphic (hK : IsMaximalCompactSubgroup F G K) (hρ : IsClosedSubgroup rho)
    (w : RealCharacterParameter F G) {ψ : A → ℂ} (hψ : form ψ) :
    form (fun x => ψ x * parameterPower F G (imaginaryParameter F G w) x) := by
  let : IsClosedImmersion (((𝟙 G) : G ⟶ G).hom.hom.left) := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  have hId : IsIwasawaCompact (𝟙 G) K := by
    refine ⟨hK.1, eq_univ_of_forall fun x => ?_⟩
    have hMap : map F G G (𝟙 G) x = x := by
      change x ≫ 𝟙 G.X = x
      exact Category.comp_id _
    exact ⟨x, ⟨x, hMap⟩, 1, K.one_mem, mul_one x⟩
  have h := hId.isAutomorphicFunctionOn_parameterTwist_of_isIso hsmooth hcalc hK rho hρ hψ
    (imaginaryParameter F G w)
  have heq : hId.parameterTwist ψ (imaginaryParameter F G w) =
      fun x => ψ x * parameterPower F G (imaginaryParameter F G w) x := by
    funext x
    rw [IsIwasawaCompact.parameterTwist, hId.heightPower_eq_parameterPower_of_isIso]
    have hinv : inv (𝟙 G) = 𝟙 G := by simp
    rw [hinv, complexCharacterParameterPullback_id, LinearMap.id_apply]
  rwa [heq] at h

end Twist

end Langlands.Global
