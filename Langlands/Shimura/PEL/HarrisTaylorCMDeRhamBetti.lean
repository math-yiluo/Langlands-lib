import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamCover
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSheafSections
import Langlands.Sheaf.Equivariant.LocallyConstantScalarDecomposition
import Langlands.Cohomology.CompactScalarExtensionMap

/-! # Complexified Betti cohomology of the Harris CM double quotient by equivariant smooth forms

The coefficients `ℂ ⊗[K] W` are realized as `ι → ℂ` through the chosen basis of `W`
(`coefficientInclusion`, `coefficientCoordinates`), with `G(ℚ)` acting by the matrices of the
representation (`cmHarrisComplexCoefficientAction`). The ball model of the Betti sheaf is
identified with `cmHarrisLocalSystem` (`cmHarrisBallLocalSystemIso`), and the scalar
decomposition of `LocallyConstantScalarDecomposition` feeds
`CompactScalarExtensionMap.baseChangeEquiv`. The result `cmHarrisComplexBettiDeRhamEquiv`
computes `ℂ ⊗[K] Hⁿ(Sh_U(ℂ), 𝒲)` by global equivariant smooth forms on the ball cover.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct

set_option autoImplicit false

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section Coefficients

variable (K : Type) [Field K] (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- The index set of the chosen basis of `W`. -/
abbrev CoefficientIndex : Type := Module.Free.ChooseBasisIndex K W

/-- The chosen basis of `W` over `K`. -/
abbrev coefficientBasis : Module.Basis (CoefficientIndex K W) K W := Module.Free.chooseBasis K W

variable {K W} [Algebra K ℂ]

/-- The matrix of a `K`-linear endomorphism of `W` in the chosen basis, mapped to `ℂ`, as a
continuous endomorphism of `ι → ℂ`. -/
def coefficientMatrixHom :
    (W →ₗ[K] W) →* ((CoefficientIndex K W → ℂ) →L[ℂ] (CoefficientIndex K W → ℂ)) where
  toFun f := LinearMap.toContinuousLinearMap (Matrix.toLin' ((algebraMap K ℂ).mapMatrix
    (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) f)))
  map_one' := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toLin' ((algebraMap K ℂ).mapMatrix
      (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) 1)) = LinearMap.id
    rw [map_one, map_one, Matrix.toLin'_one]
  map_mul' f g := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toLin' ((algebraMap K ℂ).mapMatrix
      (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) (f * g))) =
      Matrix.toLin' ((algebraMap K ℂ).mapMatrix
        (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) f)) ∘ₗ
      Matrix.toLin' ((algebraMap K ℂ).mapMatrix
        (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) g))
    rw [map_mul, map_mul, Matrix.toLin'_mul]

/-- The `K`-linear inclusion `W → ι → ℂ` given by the coordinates in the chosen basis. -/
def coefficientInclusion : W →ₗ[K] (CoefficientIndex K W → ℂ) :=
  (LinearMap.funLeft K ℂ id ∘ₗ
    (LinearMap.pi fun t => (Algebra.linearMap K ℂ) ∘ₗ Finsupp.lapply t)) ∘ₗ
    (coefficientBasis K W).repr.toLinearMap

theorem coefficientInclusion_apply (w : W) (t : CoefficientIndex K W) :
    coefficientInclusion w t = algebraMap K ℂ ((coefficientBasis K W).repr w t) :=
  rfl

theorem coefficientMatrixHom_inclusion (f : W →ₗ[K] W) (w : W) :
    coefficientMatrixHom f (coefficientInclusion w) = coefficientInclusion (f w) := by
  funext t
  change Matrix.mulVec ((algebraMap K ℂ).mapMatrix
    (LinearMap.toMatrixAlgEquiv (coefficientBasis K W) f)) (coefficientInclusion w) t = _
  rw [coefficientInclusion_apply, ← LinearMap.toMatrix_mulVec_repr (coefficientBasis K W)
    (coefficientBasis K W) f w, RingHom.map_mulVec]
  rfl

variable (K) in
/-- The index set of the chosen basis of `ℂ` over `K`. -/
abbrev ScalarIndex : Type := Module.Free.ChooseBasisIndex K ℂ

variable (K) in
/-- The chosen basis of `ℂ` over `K`. -/
abbrev scalarBasis : Module.Basis (ScalarIndex K) K ℂ := Module.Free.chooseBasis K ℂ

variable (K W) in
/-- Coordinates of `ι → ℂ` over `K`: the basis `b_i • e_t` is sent to `single i (w_t)`. -/
def coefficientCoordinates : (CoefficientIndex K W → ℂ) ≃ₗ[K] (ScalarIndex K →₀ W) :=
  ((scalarBasis K).smulTower (Pi.basisFun ℂ (CoefficientIndex K W))).equiv
    (Finsupp.basis fun _ : ScalarIndex K => coefficientBasis K W) (Equiv.sigmaEquivProd _ _).symm

theorem coefficientCoordinates_symm_single (i : ScalarIndex K) (w : W) :
    (coefficientCoordinates K W).symm (Finsupp.single i w) =
      scalarBasis K i • coefficientInclusion w := by
  classical
  have key : (coefficientCoordinates K W).symm.toLinearMap ∘ₗ Finsupp.lsingle i =
      (LinearMap.lsmul ℂ (CoefficientIndex K W → ℂ) (scalarBasis K i)).restrictScalars K ∘ₗ
        coefficientInclusion := by
    refine (coefficientBasis K W).ext fun t => ?_
    have h₁ : Finsupp.single i (coefficientBasis K W t) =
        (Finsupp.basis fun _ : ScalarIndex K => coefficientBasis K W) ⟨i, t⟩ := by
      rw [Finsupp.coe_basis]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    rw [h₁, coefficientCoordinates, Module.Basis.equiv_symm, Module.Basis.equiv_apply,
      Equiv.symm_symm, Equiv.sigmaEquivProd_apply, Module.Basis.smulTower_apply, Pi.basisFun_apply]
    congr 1
    funext t'
    rw [coefficientInclusion_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases h : t' = t
    · subst h
      simp
    · simp [h, Ne.symm h]
  exact LinearMap.congr_fun key w

end Coefficients

section Harris

open NumberField _root_.Algebra Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormExactness
  LocallyConstantScalarDecomposition
open scoped Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
    0 < (AlgebraInvolution.multiplier
      (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "φ" => harrisBallDomainMap (r := r) (E →+* ℝ) C.distinguished
local notation "Ball" => harrisNegativeBallSet r

/-- The descended sheaf of `K`-vector spaces on `Sh_U(ℂ)` of equivariant locally constant
`W`-valued functions on the ball cover. -/
abbrev cmHarrisBallLocalSystem : TopCat.Sheaf (ModuleCat.{0} K) (cmHarrisComplexPoints D C U) :=
  sheafK (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
    (cmHarrisBallProjection_rel D C U hpos)
    (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] in
theorem harrisBallDomainHomeomorph_apply_symm_domain (x : C.Domain) :
    harrisBallDomainHomeomorph hpos ((harrisBallDomainHomeomorph hpos).symm x) = x :=
  (harrisBallDomainHomeomorph hpos).apply_symm_apply x

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisBallProjection_ballPoint (q : C.Domain × Gf) :
    cmHarrisBallProjection D C U
        (((harrisBallDomainHomeomorph hpos).symm q.1, q.2) : Space Ball Gf) =
      cmHarrisComplexProjection D C U q := by
  rw [cmHarrisBallProjection_apply]
  change cmHarrisComplexProjection D C U
    (harrisBallDomainHomeomorph hpos ((harrisBallDomainHomeomorph hpos).symm q.1), q.2) = _
  rw [harrisBallDomainHomeomorph_apply_symm_domain]

/-- The point of the ball cover over a point of `π⁻¹ V ⊆ X × G(𝔸_f)`. -/
def cmHarrisBallPoint (V : Opens (cmHarrisComplexPoints D C U))
    (q : cmHarrisComplexProjection D C U ⁻¹' (V : Set (cmHarrisComplexPoints D C U))) :
    (Opens.map (cmHarrisBallProjection D C U)).obj V :=
  ⟨(((harrisBallDomainHomeomorph hpos).symm q.1.1, q.1.2) : Space Ball Gf), by
    change cmHarrisBallProjection D C U _ ∈ V
    rw [cmHarrisBallProjection_ballPoint]
    exact q.2⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_cmHarrisBallPoint (V : Opens (cmHarrisComplexPoints D C U)) :
    Continuous (cmHarrisBallPoint D C U hpos V) := by
  apply Continuous.subtype_mk
  exact ((harrisBallDomainHomeomorph hpos).symm.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- Sections of the ball model give sections of the Library's Betti presheaf, by precomposition
with the inverse of the ball identification. -/
def cmHarrisBallToLocalSections (V : Opens (cmHarrisComplexPoints D C U)) :
    SecK (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
        (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap) V →ₗ[K]
      cmHarrisLocalSections D C ρ U (V : Set (cmHarrisComplexPoints D C U)) where
  toFun f := ⟨fun q => f.1 (cmHarrisBallPoint D C U hpos V q),
    f.2.1.comp_continuous (continuous_cmHarrisBallPoint D C U hpos V), fun q₁ q₂ γ k hk h₁ h₂ => by
      refine f.2.2 (γ, ⟨k, hk⟩⁻¹) _ _ ((cmHarrisCover_actRel_iff D C U hpos _ _ _).mpr ⟨?_, ?_⟩)
      · apply harrisBallDomainMap_injective (I := E →+* ℝ) (d := C.distinguished)
        rw [harrisBallDomainMap_smul hpos]
        change harrisBallDomainHomeomorph hpos ((harrisBallDomainHomeomorph hpos).symm q₂.1.1) =
          C.rationalMap γ •
            harrisBallDomainHomeomorph hpos ((harrisBallDomainHomeomorph hpos).symm q₁.1.1)
        rw [harrisBallDomainHomeomorph_apply_symm_domain,
          harrisBallDomainHomeomorph_apply_symm_domain]
        exact h₁
      · change q₂.1.2 = ιf γ * q₁.1.2 * ((⟨k, hk⟩⁻¹ : Kf) : Gf)⁻¹
        rw [InvMemClass.coe_inv, inv_inv]
        exact h₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The point of `π⁻¹ V ⊆ X × G(𝔸_f)` under a point of the ball cover. -/
def cmHarrisDomainPoint (V : Opens (cmHarrisComplexPoints D C U))
    (x : (Opens.map (cmHarrisBallProjection D C U)).obj V) :
    cmHarrisComplexProjection D C U ⁻¹' (V : Set (cmHarrisComplexPoints D C U)) :=
  ⟨(show C.Domain from φ x.1.1, x.1.2), x.2⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_cmHarrisDomainPoint (V : Opens (cmHarrisComplexPoints D C U)) :
    Continuous (cmHarrisDomainPoint D C U V) := by
  apply Continuous.subtype_mk
  exact (continuous_harrisBallDomainMap.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- Sections of the Library's Betti presheaf give sections of the ball model, by precomposition
with the ball identification. -/
def cmHarrisLocalSectionsToBall (V : Opens (cmHarrisComplexPoints D C U)) :
    cmHarrisLocalSections D C ρ U (V : Set (cmHarrisComplexPoints D C U)) →ₗ[K]
      SecK (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
        (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap) V where
  toFun g := ⟨fun x => g.1 (cmHarrisDomainPoint D C U V x),
    g.2.1.comp_continuous (continuous_cmHarrisDomainPoint D C U V), fun x a b hab => by
      obtain ⟨h₁, h₂⟩ := (cmHarrisCover_actRel_iff D C U hpos x a.1 b.1).mp hab
      refine g.2.2 _ _ x.1 ((x.2 : Gf)⁻¹) ((Kf).inv_mem x.2.2) ?_ h₂
      change φ b.1.1 = C.rationalMap x.1 • φ a.1.1
      rw [h₁, harrisBallDomainMap_smul hpos]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sections of the ball model over `V` are the sections of the Library's Betti presheaf. -/
def cmHarrisBallLocalSectionsEquiv (V : Opens (cmHarrisComplexPoints D C U)) :
    SecK (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
        (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap) V ≃ₗ[K]
      cmHarrisLocalSections D C ρ U (V : Set (cmHarrisComplexPoints D C U)) :=
  { cmHarrisBallToLocalSections D C U ρ hpos V with
    invFun := cmHarrisLocalSectionsToBall D C U ρ hpos V
    left_inv := fun f => Subtype.ext (funext fun x => congrArg f.1 (Subtype.ext (Prod.ext
      ((harrisBallDomainHomeomorph hpos).symm_apply_apply x.1.1) rfl)))
    right_inv := fun g => Subtype.ext (funext fun q => congrArg g.1 (Subtype.ext (Prod.ext
      (harrisBallDomainHomeomorph_apply_symm_domain D C hpos q.1.1) rfl))) }

/-- The ball model of the Betti sheaf is the Library's Betti sheaf `cmHarrisLocalSystem`. -/
def cmHarrisBallLocalSystemIso :
    cmHarrisBallLocalSystem D C U ρ hpos ≅ cmHarrisLocalSystem D C ρ U :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (G := cmHarrisLocalSystemPresheaf D C ρ U)
    (fun V => (cmHarrisBallLocalSectionsEquiv D C U ρ hpos V.unop).toModuleIso)
    (fun _ => rfl) ≪≫ (cmHarrisLocalSystemPresheafIso D C ρ U).symm)

section Complex

variable [Algebra K ℂ]

/-- The action of `G(ℚ)` on `ι → ℂ`: the matrices of `cmHarrisRationalAction` in the chosen basis
of `W`, mapped to `ℂ`. -/
def cmHarrisComplexCoefficientAction : D.rationalInvolution.similitudes →*
    ((CoefficientIndex K W → ℂ) →L[ℂ] (CoefficientIndex K W → ℂ)) :=
  coefficientMatrixHom.comp
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (cmHarrisRationalAction D ρ))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
theorem cmHarrisComplexCoefficientAction_inclusion (γ : D.rationalInvolution.similitudes) (w : W) :
    cmHarrisComplexCoefficientAction D ρ γ (coefficientInclusion w) =
      coefficientInclusion (cmHarrisRationalAction D ρ γ w) :=
  coefficientMatrixHom_inclusion _ w

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem sheafΛ_eq_cmHarrisLocallyConstantSheaf :
    sheafΛ (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
        (cmHarrisBallProjection_rel D C U hpos)
        (fun x _ _ => (actCoeff (cmHarrisCoverCoefficient D U
          (cmHarrisComplexCoefficientAction D ρ)) x).toLinearMap) =
      cmHarrisLocallyConstantSheaf D C U hpos (cmHarrisComplexCoefficientAction D ρ) :=
  rfl

local notation "ρF" => cmHarrisComplexCoefficientAction D ρ

open Langlands.Cohomology.CompactScalarExtension Langlands.Cohomology.CompactDirectSum
  Langlands.Sheaf

/-- The transformations of the ball model of the Betti sheaf. -/
abbrev cmHarrisBallAK :
    CMHarrisCoverGroup D U → Space Ball Gf → Space Ball Gf → W →ₗ[K] W :=
  fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap

/-- The transformations of the sheaf of equivariant locally constant `ι → ℂ`-valued functions. -/
abbrev cmHarrisBallAΛ : CMHarrisCoverGroup D U → Space Ball Gf → Space Ball Gf →
    (CoefficientIndex K W → ℂ) →ₗ[ℂ] (CoefficientIndex K W → ℂ) :=
  fun x _ _ => (actCoeff (cmHarrisCoverCoefficient D U ρF) x).toLinearMap

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisBall_ha (x : CMHarrisCoverGroup D U) (a b : Space Ball Gf) (w : W) :
    cmHarrisBallAΛ D U ρ x a b (coefficientInclusion w) =
      coefficientInclusion (cmHarrisBallAK D U ρ x a b w) :=
  cmHarrisComplexCoefficientAction_inclusion D ρ x.1 w

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisBall_hcoord (x : CMHarrisCoverGroup D U) (a b : Space Ball Gf)
    (m : CoefficientIndex K W → ℂ) :
    coefficientCoordinates K W (cmHarrisBallAΛ D U ρ x a b m) =
      Finsupp.mapRange.linearMap (cmHarrisBallAK D U ρ x a b) (coefficientCoordinates K W m) :=
  hcoord_of (X := Space Ball Gf) (cmHarrisBallAK D U ρ) (cmHarrisBallAΛ D U ρ)
    (coefficientCoordinates K W) coefficientInclusion (cmHarrisBall_ha D U ρ) (scalarBasis K)
    coefficientCoordinates_symm_single x a b m

/-- The map from the ball model of the Betti sheaf to the restriction of scalars of the sheaf of
equivariant locally constant `ι → ℂ`-valued functions, induced by `coefficientInclusion`. -/
def cmHarrisBallInclusion : cmHarrisBallLocalSystem D C U ρ hpos ⟶
    (res (cmHarrisComplexPoints D C U) K ℂ).obj (cmHarrisLocallyConstantSheaf D C U hpos ρF) :=
  toSheafΛ (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
    (cmHarrisBallProjection_rel D C U hpos) (cmHarrisBallAK D U ρ) (cmHarrisBallAΛ D U ρ)
    coefficientInclusion (cmHarrisBall_ha D U ρ)

/-- The restriction of scalars of the sheaf of equivariant locally constant `ι → ℂ`-valued
functions is the sheaf of locally finite families, indexed by a basis of `ℂ` over `K`, of
sections of the ball model of the Betti sheaf. -/
def cmHarrisBallDecomposition :
    LocallyFiniteSum.sheaf (ScalarIndex K) (cmHarrisBallLocalSystem D C U ρ hpos) ≅
      (res (cmHarrisComplexPoints D C U) K ℂ).obj (cmHarrisLocallyConstantSheaf D C U hpos ρF) :=
  decomposition (cmHarrisBallProjection D C U) (actRel (cmHarrisCoverAction D C U hpos))
    (cmHarrisBallProjection_rel D C U hpos) (cmHarrisBallAK D U ρ) (cmHarrisBallAΛ D U ρ)
    (coefficientCoordinates K W) (cmHarrisBall_hcoord D U ρ)
    (isOpenMap_cmHarrisBallProjection D C U) (cmHarrisBallProjection_surjective D C U hpos)
    (cmHarrisBallProjection_orbit D C U hpos)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem singleNat_comp_cmHarrisBallDecomposition (i : ScalarIndex K) :
    (singleNat i).app (cmHarrisBallLocalSystem D C U ρ hpos) ≫
        (cmHarrisBallDecomposition D C U ρ hpos).hom =
      cmHarrisBallInclusion D C U ρ hpos ≫
        (res (cmHarrisComplexPoints D C U) K ℂ).map
          (smulEnd (cmHarrisLocallyConstantSheaf D C U hpos ρF) (scalarBasis K i)) :=
  singleNat_comp_decomposition (cmHarrisBallProjection D C U)
    (actRel (cmHarrisCoverAction D C U hpos)) (cmHarrisBallProjection_rel D C U hpos)
    (cmHarrisBallAK D U ρ) (cmHarrisBallAΛ D U ρ) (coefficientCoordinates K W)
    (cmHarrisBall_hcoord D U ρ) (isOpenMap_cmHarrisBallProjection D C U)
    (cmHarrisBallProjection_surjective D C U hpos) (cmHarrisBallProjection_orbit D C U hpos)
    coefficientInclusion (cmHarrisBall_ha D U ρ) (scalarBasis K)
    coefficientCoordinates_symm_single i

/-- **Complexified Betti cohomology by equivariant smooth forms.** For a division algebra and a
real Harris group with positive multipliers, `ℂ ⊗[K] Hⁿ(Sh_U(ℂ), 𝒲)` is the degree-`n`
cohomology of the complex of global equivariant `ι → ℂ`-valued smooth forms on the ball cover,
where `ι → ℂ` carries the matrices of the representation in the chosen basis of `W`. -/
def cmHarrisComplexBettiDeRhamEquiv (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (n : ℕ) :
    ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U n ≃ₗ[ℂ]
      (Langlands.Cohomology.CompactScalarExtensionMap.sectionsComplex
        (cmHarrisFormComplex D C U hpos ρF)).homology n :=
  haveI := compactSpace_cmHarrisComplexPoints D C U hdiv
  haveI := t2Space_cmHarrisComplexPoints D C U
    (Classical.choice (cmHarrisCompactComponents D C U hdiv))
  haveI := quasiIso_cmHarrisFormResolution D C U hpos ρF hdiv
  LinearEquiv.baseChange K ℂ _ _
      (((Γ (cmHarrisComplexPoints D C U) K).rightDerived n).mapIso
        (cmHarrisBallLocalSystemIso D C U ρ hpos).symm).toLinearEquiv ≪≫ₗ
    Langlands.Cohomology.CompactScalarExtensionMap.baseChangeEquiv
      (cmHarrisFormResolution D C U hpos ρF)
      (fun i k => isZero_ordinaryCohomology_cmHarrisFormSheaf D C U hpos ρF hdiv i k)
      (cmHarrisBallInclusion D C U ρ hpos) n (scalarBasis K)
      (cmHarrisBallDecomposition D C U ρ hpos)
      (singleNat_comp_cmHarrisBallDecomposition D C U ρ hpos)

end Complex

end Harris

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
