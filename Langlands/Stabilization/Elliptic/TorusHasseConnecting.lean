import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGalois
import Langlands.Stabilization.Elliptic.AdelicTorusLocalizationProof
import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # The connecting map from Galois-fixed adelic classes to the localization kernel of a torus -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusHasseConnecting

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open GroupScheme.NumberFieldHasseKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Galois conjugation on points over the geometric adeles. -/
abbrev conj (σ : Gal(AlgebraicClosure F/F)) : OverAdeles F T.toGrp →* OverAdeles F T.toGrp :=
  TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ

theorem smul_mk (σ : Gal(AlgebraicClosure F/F)) (t : OverAdeles F T.toGrp) :
    σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk (conj T σ t) :=
  rfl

theorem diag_smul (σ : Gal(AlgebraicClosure F/F)) (x : GeometricPoints T.toGrp) :
    geometricDiagonal F T.toGrp (σ • x) = conj T σ (geometricDiagonal F T.toGrp x) := by
  show Lie.affineMap T.toGrp Algebra.TensorProduct.includeLeft
      (Lie.affineMap T.toGrp σ.toAlgHom x) =
    Lie.affineMap T.toGrp (TensorGaloisPoint.coefficientConjugate F (AlgebraicClosure F) (Adeles F) σ)
      (Lie.affineMap T.toGrp Algebra.TensorProduct.includeLeft x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

variable [IsAffine T.toGrp.X.left]

theorem diag_injective : Function.Injective (geometricDiagonal F T.toGrp) :=
  CocharacterDatum.affineMap_injective _
    (Algebra.TensorProduct.includeLeft_injective
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))

/-- Galois-fixed classes of `T(Ā)/T(F̄)`. -/
abbrev FixedClasses := TwistedConjugacy.fixedGroup Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T)

omit [IsAffine T.toGrp.X.left] in
theorem exists_value (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (σ : Gal(AlgebraicClosure F/F)) :
    ∃ z : GeometricPoints T.toGrp, geometricDiagonal F T.toGrp z = t * (conj T σ t)⁻¹ := by
  have h : (QuotientGroup.mk (t * (conj T σ t)⁻¹) : TorusAdeleQuotient F T) = 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← smul_mk, ht σ, mul_inv_cancel]
  rw [QuotientGroup.eq_one_iff] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz⟩

/-- The value at `σ` of the connecting cocycle of a lift `t`: the point of `T(F̄)` whose
diagonal image is `t σ(t)⁻¹`. -/
def value (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (σ : Gal(AlgebraicClosure F/F)) : GeometricPoints T.toGrp :=
  (exists_value T t ht σ).choose

omit [IsAffine T.toGrp.X.left] in
theorem diag_value (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (σ : Gal(AlgebraicClosure F/F)) :
    geometricDiagonal F T.toGrp (value T t ht σ) = t * (conj T σ t)⁻¹ :=
  (exists_value T t ht σ).choose_spec

/-- The connecting cocycle of a lift of a fixed class. -/
def cocycle (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t) :
    TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp) :=
  ⟨value T t ht, fun σ τ => by
    apply diag_injective T
    rw [map_mul, diag_smul, diag_value, diag_value, diag_value, map_mul, map_inv,
      TensorGaloisPoint.conjugate_mul]
    group⟩

omit [IsAffine T.toGrp.X.left] in
theorem fixed_mk (b : FixedClasses T) (t : OverAdeles F T.toGrp)
    (h : (QuotientGroup.mk t : TorusAdeleQuotient F T) = b.1) :
    ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t := by
  intro σ
  rw [h]
  exact b.2 σ

theorem cocycle_mul (t t' : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (ht' : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t' : TorusAdeleQuotient F T) = QuotientGroup.mk t')
    (htt' : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk (t * t') : TorusAdeleQuotient F T) = QuotientGroup.mk (t * t')) :
    cocycle T (t * t') htt' = mulCocycle (cocycle T t ht) (cocycle T t' ht') := by
  apply Subtype.ext
  funext σ
  apply diag_injective T
  change geometricDiagonal F T.toGrp (value T _ htt' σ) =
    geometricDiagonal F T.toGrp (value T t ht σ * value T t' ht' σ)
  rw [map_mul, diag_value, diag_value, diag_value, map_mul, mul_inv, mul_mul_mul_comm]

/-- Changing the lift by a diagonal point changes the connecting cocycle by a coboundary. -/
theorem cocycle_mul_diag (t : OverAdeles F T.toGrp) (y : GeometricPoints T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (hty : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk (t * geometricDiagonal F T.toGrp y) : TorusAdeleQuotient F T) =
        QuotientGroup.mk (t * geometricDiagonal F T.toGrp y)) :
    (Quotient.mk _ (cocycle T (t * geometricDiagonal F T.toGrp y) hty) :
        TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp)) =
      Quotient.mk _ (cocycle T t ht) := by
  apply Quotient.sound
  refine ⟨y, fun σ => ?_⟩
  apply diag_injective T
  change geometricDiagonal F T.toGrp (value T t ht σ) =
    geometricDiagonal F T.toGrp (y⁻¹ * value T _ hty σ * σ • y)
  rw [map_mul, map_mul, map_inv, diag_smul, diag_value, diag_value, map_mul, mul_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The connecting cocycle of a Galois-fixed point is trivial. -/
theorem cocycle_of_fixed (t : OverAdeles F T.toGrp) (hfix : ∀ σ, conj T σ t = t)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t) :
    (cocycle T t ht).val = fun _ => 1 := by
  funext σ
  apply diag_injective T
  change geometricDiagonal F T.toGrp (value T t ht σ) = geometricDiagonal F T.toGrp 1
  rw [diag_value, hfix, mul_inv_cancel, map_one]

/-- A lift of a fixed class. -/
def lift (b : FixedClasses T) : OverAdeles F T.toGrp :=
  (QuotientGroup.mk_surjective b.1).choose

omit [IsAffine T.toGrp.X.left] in
theorem mk_lift (b : FixedClasses T) :
    (QuotientGroup.mk (lift T b) : TorusAdeleQuotient F T) = b.1 :=
  (QuotientGroup.mk_surjective b.1).choose_spec

/-- The connecting map on Galois-fixed classes. -/
def connectingFun (b : FixedClasses T) :
    TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp) :=
  Quotient.mk _ (cocycle T (lift T b) (fixed_mk T b _ (mk_lift T b)))

theorem connectingFun_eq (b : FixedClasses T) (t : OverAdeles F T.toGrp)
    (h : (QuotientGroup.mk t : TorusAdeleQuotient F T) = b.1) :
    connectingFun T b = Quotient.mk _ (cocycle T t (fixed_mk T b t h)) := by
  have he : (QuotientGroup.mk (lift T b) : TorusAdeleQuotient F T) = QuotientGroup.mk t := by
    rw [mk_lift, h]
  obtain ⟨y, hy⟩ : ∃ y, geometricDiagonal F T.toGrp y = (lift T b)⁻¹ * t := by
    rw [QuotientGroup.eq] at he
    exact he
  have ht : t = lift T b * geometricDiagonal F T.toGrp y := by rw [hy, mul_inv_cancel_left]
  subst ht
  exact (cocycle_mul_diag T (lift T b) y _ _).symm

/-- **The connecting homomorphism** `(T(Ā)/T(F̄))^Γ → H¹(F, T)`. -/
def connecting : FixedClasses T →*
    TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp) where
  toFun := connectingFun T
  map_one' := by
    rw [connectingFun_eq T 1 1 (by rfl)]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact cocycle_of_fixed T 1 (fun σ => map_one _) _
  map_mul' b b' := by
    rw [connectingFun_eq T (b * b') (lift T b * lift T b')
      (by rw [QuotientGroup.mk_mul, mk_lift, mk_lift]; rfl),
      connectingFun_eq T b (lift T b) (mk_lift T b),
      connectingFun_eq T b' (lift T b') (mk_lift T b'),
      cocycle_mul T _ _ (fixed_mk T b _ (mk_lift T b)) (fixed_mk T b' _ (mk_lift T b'))]
    rfl

/-- **Exactness at the fixed classes**: the kernel of the connecting map consists of the classes
of Galois-fixed adelic points. -/
theorem connecting_eq_one_iff (b : FixedClasses T) :
    connecting T b = 1 ↔ ∃ s : OverAdeles F T.toGrp, (∀ σ, conj T σ s = s) ∧
      (QuotientGroup.mk s : TorusAdeleQuotient F T) = b.1 := by
  constructor
  · intro h
    change connectingFun T b = TwistedConjugacy.neutral _ _ at h
    rw [connectingFun_eq T b (lift T b) (mk_lift T b)] at h
    obtain ⟨a, ha⟩ := Quotient.exact h
    refine ⟨lift T b * (geometricDiagonal F T.toGrp a)⁻¹, fun σ => ?_, ?_⟩
    · have hv : value T (lift T b) (fixed_mk T b _ (mk_lift T b)) σ = a * (σ • a)⁻¹ := by
        have h1 : (1 : GeometricPoints T.toGrp) =
            a⁻¹ * value T (lift T b) (fixed_mk T b _ (mk_lift T b)) σ * σ • a := ha σ
        calc value T (lift T b) (fixed_mk T b _ (mk_lift T b)) σ =
            a * (a⁻¹ * value T (lift T b) (fixed_mk T b _ (mk_lift T b)) σ * σ • a) *
              (σ • a)⁻¹ := by group
          _ = a * (σ • a)⁻¹ := by rw [← h1, mul_one]
      have hd := congrArg (geometricDiagonal F T.toGrp) hv
      rw [diag_value, map_mul, map_inv, diag_smul, ← div_eq_mul_inv, ← div_eq_mul_inv] at hd
      rw [map_mul, map_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact (div_eq_div_iff_div_eq_div.mp hd).symm
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_lift]
      have : (QuotientGroup.mk (geometricDiagonal F T.toGrp a) : TorusAdeleQuotient F T) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
      rw [this, inv_one, mul_one]
  · rintro ⟨s, hs, hsb⟩
    change connectingFun T b = TwistedConjugacy.neutral _ _
    rw [connectingFun_eq T b s hsb]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact cocycle_of_fixed T s hs _

variable [LocallyOfFiniteType T.toGrp.X.hom]

theorem cocycle_isLocallyConstant (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t) :
    IsLocallyConstant (cocycle T t ht).val := by
  apply IsLocallyConstant.desc _ (geometricDiagonal F T.toGrp) _ (diag_injective T)
  have h : (geometricDiagonal F T.toGrp ∘ (cocycle T t ht).val) =
      fun σ => t * (conj T σ t)⁻¹ := funext fun σ => diag_value T t ht σ
  rw [h]
  exact IsLocallyConstant.mul (IsLocallyConstant.const t)
    (TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) (Adeles F)
      T.toGrp t).inv

section Local

variable (L : Type) [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

omit [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] in
theorem localProjection_comp_conjugate (σ : Gal(AlgebraicClosure L/L)) :
    (localProjection F L p j).comp (TensorGaloisPoint.coefficientConjugate F (AlgebraicClosure F)
        (Adeles F) (decompositionMonoidHom L j σ)) =
      ((σ.restrictScalars F).toAlgHom).comp (localProjection F L p j) := by
  apply Algebra.TensorProduct.ext
  · ext c
    change localProjection F L p j (TensorProduct.tmul F (decompositionMonoidHom L j σ c) 1) =
      σ (localProjection F L p j (TensorProduct.tmul F c 1))
    simp only [localProjection, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact decompositionMonoidHom_apply j σ c
  · ext a
    change localProjection F L p j (TensorGaloisPoint.coefficientConjugate F
        (AlgebraicClosure F) (Adeles F) (decompositionMonoidHom L j σ)
          (TensorProduct.tmul F 1 a)) =
      σ (localProjection F L p j (TensorProduct.tmul F 1 a))
    rw [TensorGaloisPoint.coefficientConjugate_tmul, map_one]
    simp only [localProjection, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom']
    exact (σ.commutes (p a)).symm

omit [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] in
theorem localPoint_conj (σ : Gal(AlgebraicClosure L/L)) (t : OverAdeles F T.toGrp) :
    localPoint F L T p j (conj T (decompositionMonoidHom L j σ) t) =
      σ • localPoint F L T p j t := by
  change Lie.affineMap T.toGrp (localProjection F L p j)
      (Lie.affineMap T.toGrp (TensorGaloisPoint.coefficientConjugate F (AlgebraicClosure F)
        (Adeles F) (decompositionMonoidHom L j σ)) t) =
    Lie.affineMap T.toGrp ((σ.restrictScalars F).toAlgHom)
      (Lie.affineMap T.toGrp (localProjection F L p j) t)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, localProjection_comp_conjugate]

omit [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] in
theorem localPoint_diag (x : GeometricPoints T.toGrp) :
    localPoint F L T p j (geometricDiagonal F T.toGrp x) = Lie.affineMap T.toGrp j x := by
  change Lie.affineMap T.toGrp (localProjection F L p j)
      (Lie.affineMap T.toGrp Algebra.TensorProduct.includeLeft x) = _
  rw [← Lie.affineMap_comp]
  congr 1
  ext c
  simp [localProjection]

omit [LocallyOfFiniteType T.toGrp.X.hom] in
include p in
/-- The connecting cocycle is locally trivial at every place. -/
theorem isLocallyTrivialAt_cocycle (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t) :
    IsLocallyTrivialAt T.toGrp L j (cocycle T t ht) := by
  refine ⟨localPoint F L T p j t, fun σ => ?_⟩
  rw [← localPoint_diag T L p j]
  change localPoint F L T p j (geometricDiagonal F T.toGrp (value T t ht _)) = _
  rw [diag_value, map_mul, map_inv, localPoint_conj]

end Local

/-- The connecting map lands in the Galois localization kernel. -/
theorem connecting_mem_galoisKernel (b : FixedClasses T) :
    connecting T b ∈ GaloisKernel T.toGrp := by
  refine ⟨cocycle T (lift T b) (fixed_mk T b _ (mk_lift T b)),
    cocycle_isLocallyConstant T _ _, rfl, fun v => ?_, fun w _ => ?_⟩
  · exact isLocallyTrivialAt_cocycle T _ (adeleFiniteEvaluation F v) _ _ _
  · exact isLocallyTrivialAt_cocycle T _ (adeleInfiniteEvaluation F w) _ _ _

omit [NumberField F] [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] in
/-- A locally constant cocycle whose values are coboundaries `x σ(x)⁻¹` has trivial class. -/
theorem lcClass_eq_one {L : Type} [Field L] [Algebra F L]
    (w : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
    (hw : IsLocallyConstant w.val) (x : LocalPoints F L T) (hx : ∀ σ, w.val σ = x * (σ • x)⁻¹) :
    lcClass w hw = 1 := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨x, fun σ => ?_⟩
  change (1 : LocalPoints F L T) = x⁻¹ * w.val σ * σ • x
  rw [hx]
  group

omit [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] in
theorem localComponent_eq_one {L : Type} [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp))
    (hz : IsLocallyTrivialAt T.toGrp L j z) (c : LocalTorusH1 F L T)
    (hc : IsLocalComponent F L T p j (fun σ => geometricDiagonal F T.toGrp (z.val σ)) c) :
    c = 1 := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨w, hw, rfl, hwv⟩ := hc
  refine lcClass_eq_one T w hw x fun σ => ?_
  rw [hwv, localPoint_diag]
  exact hx σ

omit [LocallyOfFiniteType T.toGrp.X.hom] in
/-- **Surjectivity onto the Galois localization kernel**, from the localization theorem for
adelic torus cohomology. -/
theorem exists_connecting_eq (hT : IsTorus T.toGrp)
    (c : TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp))
    (hc : c ∈ GaloisKernel T.toGrp) : ∃ b, connecting T b = c := by
  obtain ⟨z, hz, rfl, hfin, hreal⟩ := hc
  let b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp :=
    fun σ => geometricDiagonal F T.toGrp (z.val σ)
  have hb : IsAdelicCocycle F T b := by
    refine ⟨hz.comp _, fun σ τ => ?_⟩
    change geometricDiagonal F T.toGrp (z.val (σ * τ)) =
      geometricDiagonal F T.toGrp (z.val σ) * conj T σ (geometricDiagonal F T.toGrp (z.val τ))
    rw [z.property, map_mul, diag_smul]
  obtain ⟨t, ht⟩ := (adelicTorusLocalization F T hT).2.1 b hb
    (fun v c hc => localComponent_eq_one T _ _ z (hfin v) c hc)
    (fun w c hc => localComponent_eq_one T _ _ z (hreal w.1 w.2) c hc)
  have hfixed : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t := by
    intro σ
    rw [smul_mk]
    apply QuotientGroup.eq.mpr
    refine ⟨(z.val σ), ?_⟩
    change b σ = (conj T σ t)⁻¹ * t
    rw [ht σ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  refine ⟨⟨QuotientGroup.mk t, hfixed⟩, ?_⟩
  rw [show connecting T ⟨QuotientGroup.mk t, hfixed⟩ = connectingFun T ⟨QuotientGroup.mk t, hfixed⟩
    from rfl, connectingFun_eq T _ t rfl]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  apply diag_injective T
  change geometricDiagonal F T.toGrp (value T t (fixed_mk T ⟨QuotientGroup.mk t, hfixed⟩ t rfl) σ) =
    b σ
  rw [diag_value, ht σ]

end Langlands.Stabilization.Elliptic.TorusHasseConnecting
