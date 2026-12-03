import Langlands.Correspondence.Laumon.PolynomialZeroFamily
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

section Root

variable {R S : Type u} [CommRing R] [CommRing S]

private def rootEvaluation (F : R[X]) (a : R) (h : F.eval a = 0) : AdjoinRoot F →+* R :=
  AdjoinRoot.lift (RingHom.id _) a (by simpa only [Polynomial.eval₂_id] using h)

/-- The section of the polynomial zero scheme given by a chosen root in the base ring. -/
def polynomialRootComponent (F : R[X]) (a : R) (h : F.eval a = 0) :
    Spec (.of R) ⟶ polynomialZeroScheme F :=
  Spec.map (CommRingCat.ofHom (rootEvaluation F a h))

theorem polynomialRootComponent_comp_inclusion (F : R[X]) (a : R) (h : F.eval a = 0) :
    polynomialRootComponent F a h ≫ polynomialZeroInclusion F =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) := by
  rw [polynomialRootComponent, polynomialZeroInclusion, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 1

theorem polynomialRootComponent_comp_projection (F : R[X]) (a : R) (h : F.eval a = 0) :
    polynomialRootComponent F a h ≫ polynomialZeroProjection F = 𝟙 _ := by
  rw [polynomialRootComponent, polynomialZeroProjection, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hEval : (rootEvaluation F a h).comp (AdjoinRoot.of F) = RingHom.id R :=
    AdjoinRoot.lift_comp_of _
  rw [hEval, CommRingCat.ofHom_id, Spec.map_id]

instance (F : R[X]) (a : R) (h : F.eval a = 0) :
    IsClosedImmersion (polynomialRootComponent F a h) := by
  unfold polynomialRootComponent
  exact IsClosedImmersion.spec_of_surjective _ fun r ↦
    ⟨AdjoinRoot.of F r, by simp [rootEvaluation]⟩

/-- The component of a monic linear polynomial is its entire zero scheme. -/
theorem isIso_polynomialRootComponent_linear (a : R) :
    IsIso (polynomialRootComponent (X - C a) a (by simp)) := by
  let e := (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv
  have he : rootEvaluation (X - C a) a (by simp) = e.toRingHom := by
    apply RingHom.ext
    intro r
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    change rootEvaluation (X - C a) a (by simp) (AdjoinRoot.mk _ f) =
      Polynomial.quotientSpanXSubCAlgEquiv a (Ideal.Quotient.mk _ f)
    rw [rootEvaluation, AdjoinRoot.lift_mk, Polynomial.eval₂_id,
      Polynomial.quotientSpanXSubCAlgEquiv_mk]
  unfold polynomialRootComponent
  rw [he]
  exact inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))

private theorem isCoprime_X_sub_C_of_isUnit_eval (G : R[X]) (a : R)
    (h : IsUnit (G.eval a)) : IsCoprime (X - C a) G := by
  have hd : X - C a ∣ G - C (G.eval a) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simp
  obtain ⟨V, hV⟩ := hd
  obtain ⟨u, hu⟩ := h
  refine ⟨-C (↑u⁻¹ : R) * V, C (↑u⁻¹ : R), ?_⟩
  calc
    (-C (↑u⁻¹ : R) * V) * (X - C a) + C (↑u⁻¹ : R) * G =
        C (↑u⁻¹ : R) * (G - (X - C a) * V) := by ring
    _ = C (↑u⁻¹ : R) * C (G.eval a) := by rw [← hV]; ring
    _ = 1 := by rw [← hu, ← Polynomial.C_mul]; simp

/-- A linear factor gives an open and closed component if all the other factors are
invertible at its root. -/
theorem isOpenImmersion_polynomialRootComponent_mul (a : R) (G : R[X])
    (h : IsUnit (G.eval a)) :
    IsOpenImmersion (polynomialRootComponent ((X - C a) * G) a (by simp)) := by
  let F : R[X] := (X - C a) * G
  let I : Ideal R[X] := Ideal.span {X - C a}
  let J : Ideal R[X] := Ideal.span {G}
  have hIJ : IsCoprime I J := Ideal.isCoprime_iff_sup_eq.mpr
    ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr (isCoprime_X_sub_C_of_isUnit_eval G a h))
  have hSpan : (Ideal.span {F} : Ideal R[X]) = I ⊓ J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hIJ]
    dsimp only [I, J, F]
    rw [Ideal.span_singleton_mul_span_singleton]
  let e : AdjoinRoot F ≃+* (R × (R[X] ⧸ J)) :=
    (Ideal.quotientEquivAlgOfEq R hSpan).toRingEquiv.trans
      ((Ideal.quotientInfEquivQuotientProd I J hIJ).trans
        (RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv
          (RingEquiv.refl _)))
  have he : rootEvaluation F a (by simp [F]) =
      (RingHom.fst R (R[X] ⧸ J)).comp e.toRingHom := by
    apply RingHom.ext
    intro r
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    change rootEvaluation F a (by simp [F]) (AdjoinRoot.mk F f) =
      Polynomial.quotientSpanXSubCAlgEquiv a
        (Ideal.quotientInfEquivQuotientProd I J hIJ
          (Ideal.quotientEquivAlgOfEq R hSpan (Ideal.Quotient.mk _ f))).fst
    rw [rootEvaluation, AdjoinRoot.lift_mk, Polynomial.eval₂_id, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientInfEquivQuotientProd_fst, Ideal.Quotient.factor_mk,
      Polynomial.quotientSpanXSubCAlgEquiv_mk]
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (rootEvaluation F a (by simp [F]))))
  rw [he, CommRingCat.ofHom_comp, Spec.map_comp]
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (RingHom.fst R (R[X] ⧸ J)))) := by
    let := (RingHom.fst R (R[X] ⧸ J)).toAlgebra
    exact IsOpenImmersion.of_isLocalization (1, 0)
  have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  infer_instance

/-- The section given by a root is preserved by change of coefficients. -/
theorem isPullback_polynomialRootComponent (α : R →+* S) (F : R[X]) (a : R)
    (h : F.eval a = 0) :
    IsPullback (Spec.map (CommRingCat.ofHom α))
      (polynomialRootComponent (F.map α) (α a) (by simp [h]))
      (polynomialRootComponent F a h) (polynomialZeroMap α F) := by
  apply IsPullback.of_bot (t := isPullback_polynomialZeroMap α F)
  · rw [polynomialRootComponent_comp_projection, polynomialRootComponent_comp_projection]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  · rw [← cancel_mono (polynomialZeroInclusion F), Category.assoc,
      polynomialRootComponent_comp_inclusion, Category.assoc,
      (isPullback_polynomialZeroInclusion α F).w, ← Category.assoc,
      polynomialRootComponent_comp_inclusion, polynomialLineMap,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp

end Root

section Deformation

variable {k : Type u} [Field k]

/-- The value at the chosen root of the factor that varies with the parameter. -/
def rootDeformationDenominator (a : k) (G : k[X]) : k[X] :=
  1 - X + X * C (G.eval a)

/-- The affine parameter ring on which the varying factor is invertible at the root. -/
abbrev rootDeformationRing (a : k) (G : k[X]) :=
  Localization.Away (rootDeformationDenominator a G)

theorem rootDeformationRing_isDomain (a : k) (G : k[X]) : IsDomain (rootDeformationRing a G) := by
  apply Localization.Away.isDomain
  intro h
  have h₀ := congrArg (Polynomial.eval (0 : k)) h
  simp [rootDeformationDenominator] at h₀

/-- A parameter value at which the varying factor is invertible at the root. -/
def rootDeformationEvaluation (a : k) (G : k[X]) (b : k)
    (hb : (rootDeformationDenominator a G).eval b ≠ 0) : rootDeformationRing a G →ₐ[k] k :=
  let d := rootDeformationDenominator a G
  have hd : IsUnit (Polynomial.evalRingHom b d) := isUnit_iff_ne_zero.mpr hb
  { toRingHom := IsLocalization.Away.lift (S := rootDeformationRing a G) d hd
    commutes' c := by
      change IsLocalization.Away.lift d hd (algebraMap k (rootDeformationRing a G) c) = c
      rw [IsScalarTower.algebraMap_apply k k[X] (rootDeformationRing a G)]
      simpa only [Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom, Polynomial.eval_C] using
        (IsLocalization.Away.lift_eq (S := rootDeformationRing a G) d hd (algebraMap k k[X] c)) }

@[simp]
theorem rootDeformationEvaluation_apply (a : k) (G : k[X]) (b : k)
    (hb : (rootDeformationDenominator a G).eval b ≠ 0) (p : k[X]) :
    rootDeformationEvaluation a G b hb (algebraMap k[X] (rootDeformationRing a G) p) = p.eval b :=
  IsLocalization.Away.lift_eq (rootDeformationDenominator a G)
    (isUnit_iff_ne_zero.mpr hb : IsUnit (Polynomial.evalRingHom b (rootDeformationDenominator a G))) p

private def rootDeformationOtherFactor (a : k) (G : k[X]) : (rootDeformationRing a G)[X] :=
  let R := rootDeformationRing a G
  let s := algebraMap k[X] R X
  1 - C s + C s * G.map (algebraMap k R)

/-- The family from the monic linear factor to its product with `G`. -/
def rootDeformationPolynomial (a : k) (G : k[X]) : (rootDeformationRing a G)[X] :=
  (X - C (algebraMap k (rootDeformationRing a G) a)) * rootDeformationOtherFactor a G

theorem rootDeformationPolynomial_eval (a : k) (G : k[X]) :
    (rootDeformationPolynomial a G).eval (algebraMap k (rootDeformationRing a G) a) = 0 := by
  simp [rootDeformationPolynomial]

theorem isOpenImmersion_rootDeformationComponent (a : k) (G : k[X]) :
    IsOpenImmersion (polynomialRootComponent (rootDeformationPolynomial a G)
      (algebraMap k (rootDeformationRing a G) a) (rootDeformationPolynomial_eval a G)) := by
  apply isOpenImmersion_polynomialRootComponent_mul
  have hEval :
      (rootDeformationOtherFactor a G).eval (algebraMap k (rootDeformationRing a G) a) =
        algebraMap k[X] (rootDeformationRing a G) (rootDeformationDenominator a G) := by
    simp only [rootDeformationOtherFactor, rootDeformationDenominator, eval_add, eval_sub, eval_one,
      eval_C, eval_mul, eval_map_apply, map_add, map_sub, map_one, map_mul]
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [hEval]
  exact IsLocalization.Away.algebraMap_isUnit (rootDeformationDenominator a G)

theorem rootDeformationPolynomial_atZero (a : k) (G : k[X])
    (h₀ : (rootDeformationDenominator a G).eval 0 ≠ 0) :
    (rootDeformationPolynomial a G).map (rootDeformationEvaluation a G 0 h₀).toRingHom = X - C a := by
  simp [rootDeformationPolynomial, rootDeformationOtherFactor, Polynomial.map_map]

theorem rootDeformationPolynomial_atOne (a : k) (G : k[X])
    (h₁ : (rootDeformationDenominator a G).eval 1 ≠ 0) :
    (rootDeformationPolynomial a G).map (rootDeformationEvaluation a G 1 h₁).toRingHom =
      (X - C a) * G := by
  simp [rootDeformationPolynomial, rootDeformationOtherFactor, Polynomial.map_map]

end Deformation

end Langlands.Henniart.Laumon
