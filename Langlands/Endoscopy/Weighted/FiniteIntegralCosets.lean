import Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF

/-! # Integral cosets over a finite unramified extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.FiniteIntegralCosets
open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel 𝒪[F] F G)

section Valued
variable {K : Type u} [Field K] [Algebra F K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [ValuativeExtension F K]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F K]
  [Algebra.IsSeparable F K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem valuationExtension :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation K) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation K (algebraMap F K x) ≤ ValuativeRel.valuation K (algebraMap F K y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

theorem integral_iff (p : G.affinePoints (CommAlgCat.of F K)) :
    (baseChangeCoeffEquiv F K G).symm p ∈ (M.baseChangeValued K).integralPoints ↔
      M.HasIntegralCoordinates K p := by
  let := valuationExtension (F := F) (K := K)
  let : IsIntegralClosure 𝒪[K] 𝒪[F] K :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure F K
  rw [← IntegralModel.mem_coefficientIntegralPoints_iff]
  change p ∈ (M.baseChange 𝒪[K] K).coefficientIntegralPoints F K ↔ _
  rw [M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates]
  exact forall_congr' fun _ => (IsIntegralClosure.isIntegral_iff (A := 𝒪[K])).symm

theorem conjugate_mem [IsAffine G.X.left] (σ : K ≃ₐ[F] K)
    {g : rationalPoints (baseChanged F K G)}
    (hg : g ∈ (M.baseChangeValued K).integralPoints) :
    rationalConjugate F K G σ g ∈ (M.baseChangeValued K).integralPoints := by
  have hi (y : rationalPoints (baseChanged F K G)) :
      y ∈ (M.baseChangeValued K).integralPoints ↔
        M.HasIntegralCoordinates K (baseChangeCoeffEquiv F K G y) := by
    rw [← integral_iff, MulEquiv.symm_apply_apply]
  rw [hi, baseChangeCoeffEquiv_rationalConjugate]
  intro a
  have h := (hi g).mp hg a
  rw [← GaloisPoint.coordinates_apply] at h ⊢
  rw [GaloisPoint.coordinates_conjugate]
  exact h.map (σ.toAlgHom.restrictScalars 𝒪[F])

variable [IsAffine G.X.left] (K)

/-- Extension of the right cosets of the original integral model. -/
def extend : rationalPoints G ⧸ M.integralPoints →
    rationalPoints (baseChanged F K G) ⧸ (M.baseChangeValued K).integralPoints :=
  Quotient.lift (fun g => ↑(rationalExtend F K G g)) (by
    intro g h he
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul, M.mem_integralPoints_rationalExtend_iff_valued K]
    exact QuotientGroup.leftRel_apply.mp he)

omit [IsAffine G.X.left] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K] in
theorem extend_injective : Function.Injective (extend M K) := by
  intro x y
  induction x using QuotientGroup.induction_on with | _ g =>
  induction y using QuotientGroup.induction_on with | _ h =>
  intro e
  have he : (rationalExtend F K G g)⁻¹ * rationalExtend F K G h ∈
      (M.baseChangeValued K).integralPoints := QuotientGroup.eq.mp e
  rw [← map_inv, ← map_mul, M.mem_integralPoints_rationalExtend_iff_valued K] at he
  exact QuotientGroup.eq.mpr he

/-- The Galois action on the right cosets of the extended model. -/
def action : (K ≃ₐ[F] K) →* Function.End
    (rationalPoints (baseChanged F K G) ⧸ (M.baseChangeValued K).integralPoints) where
  toFun σ := Quotient.lift (fun g => ↑(rationalConjugate F K G σ g)) (by
    intro g h he
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact conjugate_mem M σ (QuotientGroup.leftRel_apply.mp he))
  map_one' := by
    funext x
    induction x using QuotientGroup.induction_on with | _ g =>
    exact congrArg (QuotientGroup.mk (s := (M.baseChangeValued K).integralPoints))
      (rationalConjugate_one F K G g)
  map_mul' σ τ := by
    funext x
    induction x using QuotientGroup.induction_on with | _ g =>
    exact congrArg (QuotientGroup.mk (s := (M.baseChangeValued K).integralPoints))
      (rationalConjugate_mul F K G σ τ g)

theorem action_extend (σ : K ≃ₐ[F] K) (x : rationalPoints G ⧸ M.integralPoints) :
    action M K σ (extend M K x) = extend M K x := by
  induction x using QuotientGroup.induction_on with | _ g =>
  have h : rationalConjugate F K G σ (rationalExtend F K G g) = rationalExtend F K G g := by
    apply (baseChangeCoeffEquiv F K G).injective
    rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
      GaloisPoint.conjugate_extend]
  exact congrArg (QuotientGroup.mk (s := (M.baseChangeValued K).integralPoints)) h

end Valued

variable [IsAffine G.X.left]
  {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E] [IsGalois F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

/-- Every Galois-stable right coset of the extended model contains a base point. -/
theorem representatives (hM : M.IsSmooth)
    (hc : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj M.group).X.left)
    (hE : E ≤ inertiaFixedField F) :
    HasRationalCosetRepresentatives F E G (M.baseChangeValued E).integralPoints := by
  intro g hg
  let x := baseChangeCoeffEquiv F E G g
  let c (σ : E ≃ₐ[F] E) := x⁻¹ * GaloisPoint.conjugate F E G σ x
  have hmul : ∀ σ τ, c (σ * τ) = c σ * GaloisPoint.conjugate F E G σ (c τ) := by
    intro σ τ
    simp only [c, GaloisPoint.conjugate_mul, map_mul, map_inv]
    group
  have hint : ∀ σ, M.HasIntegralCoordinates E (c σ) := by
    intro σ
    dsimp only [c, x]
    rw [← integral_iff, ← baseChangeCoeffEquiv_rationalConjugate, ← map_inv, ← map_mul,
      MulEquiv.symm_apply_apply]
    exact hg σ
  obtain ⟨f, hf, hcf⟩ :=
    localUnramifiedIntegralCocycleVanishing F G M hM hc E hE c hmul hint
  have hfixed : x * f ∈ GaloisPoint.fixedSubgroup F E G := by
    intro σ
    rw [map_mul]
    have h := hcf σ
    dsimp only [c] at h
    calc
      _ = x * ((x⁻¹ * GaloisPoint.conjugate F E G σ x) *
          GaloisPoint.conjugate F E G σ f) := by group
      _ = x * f := by rw [h]; group
  let y := GaloisPoint.descend F E G ⟨x * f, hfixed⟩
  refine ⟨(baseChangeCoeffEquiv F E G).symm f, (integral_iff M f).mpr hf,
    (rationalCoeffEquiv F G).symm y, ?_⟩
  apply (baseChangeCoeffEquiv F E G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, map_mul,
    MulEquiv.apply_symm_apply]
  exact GaloisPoint.extend_descend F E G _

theorem onto (hM : M.IsSmooth)
    (hc : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj M.group).X.left)
    (hE : E ≤ inertiaFixedField F) (σ : E ≃ₐ[F] E)
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (x : rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints)
    (hx : action M E σ x = x) : ∃ y, extend M E y = x := by
  have hall (τ : E ≃ₐ[F] E) : action M E τ x = x := by
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
    induction i with
    | zero => rw [pow_zero, map_one]; rfl
    | succ i ih =>
      rw [pow_succ', map_mul]
      exact (congrArg (action M E σ) ih).trans hx
  clear hx
  induction x using QuotientGroup.induction_on with | _ g =>
  obtain ⟨f, hf, y, hy⟩ := representatives M hM hc hE g
    (fun τ => QuotientGroup.eq.mp (hall τ).symm)
  refine ⟨↑y, ?_⟩
  change (↑(rationalExtend F E G y) :
    rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints) = ↑g
  rw [hy]
  exact QuotientGroup.mk_mul_of_mem _ hf

end Langlands.Endoscopy.Weighted.FiniteIntegralCosets
