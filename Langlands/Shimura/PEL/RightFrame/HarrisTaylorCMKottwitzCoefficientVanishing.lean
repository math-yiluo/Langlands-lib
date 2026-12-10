import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientPurity
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientFlat

/-! # Vanishing of the Harris coefficients at the residue prime -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NumberField
open Langlands.Cohomology Langlands.Geometry
open EtaleDerivedSections EtaleInverseImage EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Shimura.PEL.HarrisKottwitz
open scoped TensorProduct ZeroObject

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

/-- A locally constant coefficient stage killed generically by a power of the
residue prime is zero if it has an annihilator invertible on the trait. -/
theorem CMHarrisCoefficientModel.isZero_obj_of_residuePrime {F : Type} [Field F] [NumberField F]
    {v : Global.FinitePlace F} {Y : Over (Spec (.of F))} {R : Type} [CommRing R]
    {D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R} (M : CMHarrisCoefficientModel v Y D)
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal) (r : ℕᵒᵖ)
    (hD : (p ^ r.unop) • 𝟙 (D.obj r) = 0) : IsZero (M.coefficients.obj r) := by
  let I := inverseImage M.genericInclusion R
  let e : I.obj (M.coefficients.obj r) ≅ D.obj r := M.genericComparison.app r
  have hg : (p ^ r.unop) • 𝟙 (I.obj (M.coefficients.obj r)) = 0 := by
    apply (cancel_mono e.hom).1
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ← Category.comp_id e.hom,
      ← Preadditive.comp_nsmul, hD, comp_zero]
  have : Smooth M.model.hom := M.smooth
  have hM : (p ^ r.unop) • 𝟙 (M.coefficients.obj r) = 0 := by
    apply (inverseImage_map_bijective_of_smoothTrait Y.hom M.model.hom M.genericInclusion
      M.genericPullback (M.finiteLocallyConstant r)).injective
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact hg
  have hcop : Nat.Coprime p (M.annihilator r) := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨k, hk⟩
    apply M.annihilator_notMem r
    rw [hk, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ hv
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hcop.pow_left r.unop)
  apply (IsZero.iff_id_eq_zero _).2
  calc
    𝟙 _ = (a * ((p ^ r.unop : ℕ) : ℤ) + b * (M.annihilator r : ℤ)) • 𝟙 _ := by
      rw [hab, one_zsmul]
    _ = 0 := by
      simp only [add_smul, mul_smul, natCast_zsmul, hM, M.annihilated, smul_zero, add_zero]

/-- The model coefficient diagram is canonically isomorphic to zero when its
generic stages are killed by powers of the residue prime. -/
def CMHarrisCoefficientModel.residuePrimeCoefficientsIsoZero {F : Type} [Field F] [NumberField F]
    {v : Global.FinitePlace F} {Y : Over (Spec (.of F))} {R : Type} [CommRing R]
    {D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R} (M : CMHarrisCoefficientModel v Y D)
    {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal)
    (hD : ∀ r : ℕᵒᵖ, (p ^ r.unop) • 𝟙 (D.obj r) = 0) : M.coefficients ≅ 0 :=
  (Functor.isZero _ fun r => M.isZero_obj_of_residuePrime hp hv r (hD r)).isoZero

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

namespace Langlands.Geometry.EtaleSmoothProperPurity

universe u

/-- A system whose stages are zero is pointwise pure of every weight. -/
theorem isPointwisePure_of_isZero {k : Type u} [Field k] [Finite k] {Ω : Type u}
    [Field Ω] {X₀ X : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀)
    (s : X ⟶ Spec (.of Ω)) {R : Type u} [CommRing R] (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R)
    (K : Type u) [Field K] [Algebra R K] (w : ℤ) (hL : ∀ r, IsZero (L.obj r)) :
    IsPointwisePure f₀ pr s L K w := by
  intro j hj Fj hFj hFs S φ y ι
  let _ : Algebra K ℂ := ι.toAlgebra
  intro z hz
  let T := ((S ⋙ inverseImage (𝟙 X) R) ⋙ inverseImage y.1 R) ⋙ sections (Spec (.of Ω)) R
  have hT (r : ℕᵒᵖ) : IsZero (T.obj r) :=
    (sections (Spec (.of Ω)) R).map_isZero
      ((inverseImage y.1 R).map_isZero
        ((inverseImage (𝟙 X) R).map_isZero ((inverseImage pr R).map_isZero (hL r))))
  have hlim : IsZero (limit T) := (IsZero.iff_id_eq_zero _).2 (by
    apply limit.hom_ext
    intro r
    exact (hT r).eq_of_tgt _ _)
  have : Subsingleton ↑(limit T) := ModuleCat.isZero_iff_subsingleton.mp hlim
  have hzero (x : ℂ ⊗[K] (K ⊗[R] ↑(limit T))) : x = 0 := Subsingleton.elim x 0
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  exact (hx.2 (hzero x)).elim

end Langlands.Geometry.EtaleSmoothProperPurity

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Global AdelicFunctoriality Langlands.Shimura.CompactOpenLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (U : SmallCMLevel D)
  (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor U.obj)
  (ℓ : Global.FinitePlace ℚ)

set_option hygiene false in
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
  (chosenCMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)).obj U

set_option hygiene false in
local notation "coefficientSystem" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
  (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry hRigid

/-- The power of the coefficient prime that kills the lattice quotient also
kills the associated coefficient sheaf. -/
theorem cmHarrisCoefficientSystem_nsmul_id_eq_zero (r : ℕᵒᵖ) :
    (harrisCoefficientPrime ℓ ^ r.unop) • 𝟙 ((coefficientSystem).obj r) = 0 := by
  rw [cmHarrisCoefficientSystem_obj]
  apply etaleAssociated_nsmul_id_eq_zero
  have ha := cmHarrisCoefficientDiagram_powSMul_eq_zero D U ρ ℓ
    (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop
  simpa only [powSMul, Action.nsmul_hom, Action.id_hom, Action.zero_hom]
    using congrArg (fun f => f.hom) ha

/-- At a place above the coefficient prime, the closed Harris system of any
smooth proper coefficient model is pointwise pure of every weight. -/
theorem cmHarrisCoefficientPointwisePure_of_residuePrime {v : Global.FinitePlace F}
    (hv : (harrisCoefficientPrime ℓ : 𝓞 F) ∈ v.asIdeal)
    (M : CMHarrisCoefficientModel v levelOver coefficientSystem)
    (lam : FinitePlacesAbove K ℓ) (w : ℤ) :
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    IsPointwisePure (placeClosedFibreStructure v M.model.hom)
      (placeGeometricSpecialToClosedFibre v M.model.hom)
      (placeGeometricSpecialToResidueClosure v M.model.hom)
      (M.coefficients ⋙ inverseImage (pullback.fst M.model.hom (cmIntegralTraitClosedMap v))
        (HarrisCoefficientIntegers K ℓ))
      (FiniteCompletion K lam.1) w := by
  let _ := harrisCoefficientComponentAlgebra K ℓ lam
  refine isPointwisePure_of_isZero _ _ _ _ _ _ ?_
  intro r
  exact (inverseImage (pullback.fst M.model.hom (cmIntegralTraitClosedMap v))
    (HarrisCoefficientIntegers K ℓ)).map_isZero
      (M.isZero_obj_of_residuePrime (harrisCoefficientPrime_prime ℓ) hv r
        (cmHarrisCoefficientSystem_nsmul_id_eq_zero D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ρ existence geometry U hRigid ℓ r))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
