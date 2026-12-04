import Langlands.Global.AdelicRelativeEisensteinCompactChange
import Langlands.Global.AdelicIntrinsicRelativeEisenstein
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicEisensteinImaginaryContinuation

/-! # Meromorphic relative Eisenstein series under a change of compact -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)
  {K L : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p I) K) (hL : IsIwasawaCompact (fam.p I) L)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "low" => fam.intrinsicStandardFamily J
local notation "I₀" => fam.intrinsicStandardIndex J I h

omit [NumberField F] in
/-- In the actual parameter coordinates of the intrinsic parabolic, the parameter
restriction is the Library's linear equivalence for a nested pair. -/
theorem parameterRestrict_intrinsicPresentation (lam : Param) :
    parameterRestrict (F := F) (t.intrinsicPresentation h).ambientParabolicHom lam =
      fam.intrinsicNestedParameterEquiv h lam := by
  have he : (t.intrinsicPresentation h).ambientParabolicHom = fam.intrinsicNestedParabolicHom h := by
    apply cancel_mono_of_left (fam.p I)
    rw [fam.intrinsicNestedParabolicHom_comp h, ← t.inclusion_comp]
    exact (t.intrinsicPresentation h).ambientParabolicHom_comp =≫ fam.p J
  rw [he, ← fam.intrinsicNestedParameterEquiv_toLinearMap h]
  rfl

/-- The finite change of compact for relative Eisenstein sums extends to the intersection
of the supplied pointwise holomorphy domains. -/
def RelativeEisensteinCompactContinuationStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : A → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p I) (fam.iU I) (fam.l I) φ →
    ∃ (b : InfiniteAdelicGroupPoints F G) (n : ℕ) (v : Fin n → A → ℂ)
      (ell : Fin n → Param →ₗ[ℂ] ℂ),
      (∀ j, IsSquareIntegrableInducedForm L hL.isCompact rho hsmooth hcalc
        (fam.p I) (fam.iU I) (fam.l I) (v j)) ∧
      ∀ (E : Param → A → ℂ) (D : Set Param)
        (E' : Fin n → Param → A → ℂ) (D' : Fin n → Set Param),
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
        (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E' j lam g) (D' j)) →
        (∃ R : ℝ, ∀ lam, t.IsIntrinsicRegularParameter h R lam →
          E lam = t.relativeEisensteinSeries (hK.parameterTwist φ lam)) →
        (∃ R : ℝ, ∀ lam, t.IsIntrinsicRegularParameter h R lam → ∀ j,
          E' j lam = t.relativeEisensteinSeries (hL.parameterTwist (v j) lam) ∧
            t.HasSummableRelativeSeries (hL.parameterTwist (v j) lam)) →
        ∀ lam ∈ D ∩ ⋂ j, D' j, ∀ g : A,
          E lam (g * ofInfinite F G b) = ∑ j, Complex.exp (ell j lam) * E' j lam g

set_option maxHeartbeats 2600000 in
theorem relativeEisensteinCompactContinuation : t.RelativeEisensteinCompactContinuationStatement h hK hL := by
  classical
  intro hKmax hLmax N d rho hsmooth hcalc φ hφ
  obtain ⟨b, n, v, ell, hv, hTwist⟩ :=
    t.relativeEisensteinCompactChange hK hL hKmax hLmax rho hsmooth hcalc φ hφ
  refine ⟨b, n, v, ell, hv, ?_⟩
  rintro E D E' D' hE hE' ⟨R, hR⟩ ⟨R', hR'⟩ lam hlam g
  let R₀ := max R R'
  let s := ofInfinite F G b
  let r := intrinsicRootPresentation (fam := fam) h
  let : Mono r.data.i.hom.hom.left := (low).mono_i
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := r.mono_groupHom_f
  let hA := ((low).isCompatible I₀).splitComponent.1.1.1
  let hT := (low).maximalSplit.isSplitSubtorus.1
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv (low).connectedReductive ((low).isCompatible I₀).parabolic
  let eG : (Fin m → ℂ) ≃ₗ[ℂ] Param := e.trans (fam.intrinsicNestedParameterEquiv h).symm
  let W := {z | r.IsRegularParameter hA hT R₀ (e z)}
  let H : Param → ℂ := fun u => ∑ j, Complex.exp (ell j u) * E' j u g
  let V := ⋂ j, D' j
  have hV : IsOpenDenseInCoordinates V :=
    isOpenDenseInCoordinates_iInter (fun j => (hE' j g).isOpenDenseInCoordinates)
  let : FiniteDimensional ℂ Param := (hE (g * s)).1
  have hH : IsMeromorphicInCoordinatesOn H V := by
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hV
    intro j _
    have he (m' : ℕ) (e' : (Fin m' → ℂ) ≃ₗ[ℂ] Param) :
        Differentiable ℂ (fun u => Complex.exp (ell j (e' u))) :=
      Complex.differentiable_exp.comp ((ell j).comp e'.toLinearMap).toContinuousLinearMap.differentiable
    exact UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire he
      ((hE' j g).congr_mono hV (iInter_subset _ j) (fun _ _ => rfl))
  have hmono (a : ℝ) (ha : a ≤ R₀) (z : Fin m → ℂ) (hz : z ∈ W) :
      t.IsIntrinsicRegularParameter h a (eG z) := by
    change r.IsRegularParameter hA hT a (parameterRestrict (t.intrinsicPresentation h).ambientParabolicHom (eG z))
    rw [t.parameterRestrict_intrinsicPresentation h, show
      fam.intrinsicNestedParameterEquiv h (eG z) = e z from
      (fam.intrinsicNestedParameterEquiv h).apply_symm_apply _]
    exact isRegularParameter_mono r hA hT ha hz
  refine (hE (g * s)).eqOn_of_eqOn_open hH eG
    (r.isOpen_regularParameter_inCoordinates hA hT R₀ e)
    (r.nonempty_regularParameter_inCoordinates hA hT R₀ e) (fun z hz => ?_) hlam
  have h₀ := hR _ (hmono R (le_max_left _ _) z hz.1)
  have h₁ := hR' _ (hmono R' (le_max_right _ _) z hz.1)
  change E (eG z) (g * s) = H (eG z)
  rw [h₀, (hTwist (eG z) (fun j => (h₁ j).2)).2 g]
  exact Finset.sum_congr rfl fun j _ => congrArg (Complex.exp (ell j (eG z)) * ·)
    (congrFun (h₁ j).1 g).symm

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
