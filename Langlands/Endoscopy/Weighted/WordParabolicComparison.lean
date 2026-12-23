import Langlands.Endoscopy.Weighted.AssociatedExponential
import Langlands.GroupScheme.AffineGmAttractingScheme
import Langlands.GroupScheme.MultiplicativeGeometry
import Langlands.GroupScheme.Lie.AffineCoordinates

/-! # Parabolic conjugacy from a common upper additive curve -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent
namespace WordComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  {f g g' : K → Lie.AffinePoints H K}
  {φ ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H}

private theorem value_mul (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) (s t : Kˣ) :
    cocharacterValue φ (s * t) = cocharacterValue φ s * cocharacterValue φ t := by
  unfold cocharacterValue
  rw [map_mul, MonObj.mul_comp]

private theorem at_zero (hf : IsAdditiveCurve f) : f 0 = 1 := by
  have h := hf.2 0 0
  rw [zero_add] at h
  exact mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [← h, mul_one])

private theorem word_shift (h : IsWeylWordCocharacter f g φ) (b t : Kˣ) :
    weylWord f g (b * t) * cocharacterValue φ t = weylWord f g b := by
  have hw (x : Kˣ) : weylWord f g x = cocharacterValue φ x * weylWord f g 1 := by
    rw [(h.2.2 x).1, inv_mul_cancel_right]
  have hi := mul_inv_eq_iff_eq_mul.mp (h.2.2 t).2.2
  rw [hw (b * t), hw b, value_mul, mul_assoc, mul_assoc, hi]
  group

/-- With `s = -1/b` the final factor on the left only involves the upper curve. -/
private theorem word_identity (h : IsWeylWordCocharacter f g φ) (s b t : Kˣ)
    (hs : (s : K) = -(b : K)⁻¹) :
    g (s / (t : K)) * cocharacterValue φ t * f (b / (t : K)) =
      f (-(b : K) * t) * weylWord f g b := by
  have hf := mul_inv_eq_iff_eq_mul.mp ((h.2.2 t).2.1 ((b : K) / t))
  rw [show (t : K) ^ 2 * (b / (t : K)) = b * (t : K) by field_simp] at hf
  have he : (s : K) / t = -((b : K) * t)⁻¹ := by
    rw [hs, div_eq_mul_inv, mul_inv, neg_mul]
  rw [mul_assoc, hf, ← word_shift h b t, weylWord, Units.val_mul, he, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← h.1.2, neg_mul, neg_add_cancel, at_zero h.1,
    one_mul]

private theorem quotient_identity (h : IsWeylWordCocharacter f g φ)
    (h' : IsWeylWordCocharacter f g' ψ) (s b t : Kˣ) (hs : (s : K) = -(b : K)⁻¹) :
    g (s / (t : K)) * cocharacterValue φ t * (cocharacterValue ψ t)⁻¹ *
      (g' (s / (t : K)))⁻¹ =
      f (-(b : K) * t) * weylWord f g b * (f (-(b : K) * t) * weylWord f g' b)⁻¹ := by
  rw [← word_identity h s b t hs, ← word_identity h' s b t hs]
  group

open GmCoordinateAction
open Langlands.CommutativeAlgebra.GradedFormallySmooth

private abbrev base (K : Type u) [Field K] := CommAlgCat.of (CommRingCat.of K) K

private def ev (t : Kˣ) : LaurentPolynomial K →ₐ[K] K :=
  (evaluate (𝟙 (base K)) t).hom

private def evalCoeff (s : K) : polynomialAlgebra (base K) ⟶ base K :=
  CommAlgCat.ofHom (Polynomial.aeval s : Polynomial K →ₐ[K] K)

private def sp (s : K) : LaurentPolynomial (Polynomial K) →ₐ[K] LaurentPolynomial K :=
  (coefficientMap (evalCoeff s)).hom

private theorem ev_incl (t : Kˣ) :
    (ev t).comp Polynomial.toLaurentAlg = Polynomial.aeval (t : K) := by
  ext
  change LaurentPolynomial.eval₂ (RingHom.id K) t (Polynomial.toLaurent Polynomial.X) = _
  rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_X, Polynomial.aeval_X]

private theorem poly_ext [Infinite K] {p q : Polynomial K}
    (h : ∀ t : Kˣ, Polynomial.aeval (t : K) p = Polynomial.aeval (t : K) q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono ?_
  intro t ht
  have ht' : t ≠ 0 := ht.2
  exact h (Units.mk0 t ht')

private theorem laurent_ext [Infinite K] {p q : LaurentPolynomial K}
    (h : ∀ t : Kˣ, ev t p = ev t q) : p = q := by
  obtain ⟨n, a, ha⟩ := LaurentPolynomial.exists_T_pow (p - q)
  have hz : a = 0 := by
    apply poly_ext
    intro t
    rw [← ev_incl t, AlgHom.comp_apply, map_zero]
    change ev t (Polynomial.toLaurent a) = 0
    rw [ha, map_mul, map_sub, h t, sub_self, zero_mul]
  rw [hz, map_zero] at ha
  have hu : IsUnit (LaurentPolynomial.T (R := K) n) := LaurentPolynomial.isUnit_T _
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp ha.symm)

private theorem sp_coeff (s : K) (p : LaurentPolynomial (Polynomial K)) (n : ℤ) :
    (sp s p).coeff n = Polynomial.aeval s (p.coeff n) :=
  coefficientMap_coeff (evalCoeff s) p n

private theorem eval_constant {A : Type u} [CommRing A] [Algebra K A]
    (e : A →ₐ[K] K) (x : Lie.AffinePoints H K) :
    Lie.affineMap H e (Lie.affineMap H (Algebra.ofId K A) x) = x := by
  rw [← Lie.affineMap_comp, show e.comp (Algebra.ofId K A) = AlgHom.id K K from
    Subsingleton.elim _ _, Lie.affineMap_id]

private theorem eval_curve {A : Type u} [CommRing A] [Algebra K A]
    (e : A →ₐ[K] K) (x : A) (q : Lie.AffinePoints H (Polynomial K)) :
    Lie.affineMap H e (Lie.affineMap H (Polynomial.aeval x) q) =
      Lie.affineMap H (Polynomial.aeval (e x)) q := by
  rw [← Lie.affineMap_comp, ← Polynomial.aeval_algHom]

private def genericValue (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H)
    (A : CommAlgCat (CommRingCat.of K)) : Lie.AffinePoints H (LaurentPolynomial A) :=
  unitPoint (universal A) ≫ φ.hom.hom

private theorem genericValue_sp (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) (s : K) :
    Lie.affineMap H (sp s) (genericValue φ (polynomialAlgebra (base K))) =
      genericValue φ (base K) := by
  change (algSpec _).map (coefficientMap (evalCoeff s)).op ≫
    unitPoint (universal (polynomialAlgebra (base K))) ≫ φ.hom.hom = _
  rw [← Category.assoc, ← unitPoint_map, map_coefficientMap_universal]
  rfl

private theorem genericValue_ev (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) (t : Kˣ) :
    Lie.affineMap H (ev t) (genericValue φ (base K)) = cocharacterValue φ t := by
  change (algSpec _).map (evaluate (𝟙 (base K)) t).op ≫
    unitPoint (universal (base K)) ≫ φ.hom.hom = _
  rw [← Category.assoc, ← unitPoint_map, map_evaluate_universal]
  rfl

private def parameter (K : Type u) [Field K] : LaurentPolynomial (Polynomial K) :=
  AddMonoidAlgebra.single (-1) Polynomial.X

private theorem eval_parameter (s : K) (t : Kˣ) : (ev t) (sp s (parameter K)) = s / (t : K) := by
  change (evaluate (𝟙 (base K)) t).hom ((coefficientMap (evalCoeff s)).hom
    (AddMonoidAlgebra.single (-1) (Polynomial.X : Polynomial K))) = _
  rw [coefficientMap_single, evaluate_single]
  change Polynomial.aeval s (Polynomial.X : Polynomial K) * ((t ^ (-1 : ℤ) : Kˣ) : K) = _
  rw [Polynomial.aeval_X, zpow_neg_one, Units.val_inv_eq_inv_val, div_eq_mul_inv]

private theorem eval_scaled (a t : K) (q : Lie.AffinePoints H (Polynomial K)) :
    Lie.affineMap H (Polynomial.aeval t)
      (Lie.affineMap H (Polynomial.aeval (Polynomial.C a * Polynomial.X)) q) =
        Lie.affineMap H (Polynomial.aeval (a * t)) q := by
  rw [eval_curve, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self_apply]

variable [Infinite K] [IsAffineHom H.X.hom]

private theorem laurentPoint_ext {x y : Lie.AffinePoints H (LaurentPolynomial K)}
    (h : ∀ t : Kˣ, Lie.affineMap H (ev t) x = Lie.affineMap H (ev t) y) : x = y := by
  apply (Lie.pointCoordinates H).injective
  apply AlgHom.ext
  intro c
  apply laurent_ext
  intro t
  have ht := congrArg (Lie.pointCoordinates H) (h t)
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at ht
  exact DFunLike.congr_fun ht c

private theorem polynomialPoint_ext {x y : Lie.AffinePoints H (Polynomial K)}
    (h : ∀ t : Kˣ, Lie.affineMap H (Polynomial.aeval (t : K)) x =
      Lie.affineMap H (Polynomial.aeval (t : K)) y) : x = y := by
  apply (Lie.pointCoordinates H).injective
  apply AlgHom.ext
  intro c
  apply poly_ext
  intro t
  have ht := congrArg (Lie.pointCoordinates H) (h t)
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at ht
  exact DFunLike.congr_fun ht c

/-- If every nonzero specialization of the coefficient parameter has a polynomial
extension, the specialization at zero has one as well. -/
private theorem polynomial_specialization
    (z : Lie.AffinePoints H (LaurentPolynomial (Polynomial K)))
    (hz : ∀ s : Kˣ, ∃ q : Lie.AffinePoints H (Polynomial K), ∀ t : Kˣ,
      Lie.affineMap H (ev t) (Lie.affineMap H (sp (s : K)) z) =
      Lie.affineMap H (Polynomial.aeval (t : K)) q) :
    ∃ q : Lie.AffinePoints H (Polynomial K), ∀ t : Kˣ,
      Lie.affineMap H (ev t) (Lie.affineMap H (sp (0 : K)) z) =
      Lie.affineMap H (Polynomial.aeval (t : K)) q := by
  let x := Lie.pointCoordinates H (Lie.affineMap H (sp (0 : K)) z)
  have hx : ∀ c, ∀ n < 0, (x c).coeff n = 0 := by
    intro c n hn
    have hp : ((Lie.pointCoordinates H z) c).coeff n = 0 := by
      apply poly_ext
      intro s
      obtain ⟨q, hq⟩ := hz s
      have he : Lie.affineMap H (sp (s : K)) z = Lie.affineMap H Polynomial.toLaurentAlg q := by
        apply laurentPoint_ext
        intro t
        rw [hq, ← Lie.affineMap_comp, ev_incl]
      have he' := congrArg (Lie.pointCoordinates H) he
      rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at he'
      rw [map_zero, ← sp_coeff, ← AlgHom.comp_apply, he', AlgHom.comp_apply]
      exact AffineLine.coeff_toLaurent_of_neg _ hn
    dsimp only [x]
    rw [Lie.pointCoordinates_naturality, AlgHom.comp_apply, sp_coeff, hp, map_zero]
  let y : Lie.coordinateAlgebra H →ₐ[K] Polynomial K :=
    { polynomialLift x.toRingHom hx with
      commutes' := fun r => Polynomial.toLaurent_injective (by
        change Polynomial.toLaurent (polynomialLift x.toRingHom hx (algebraMap K _ r)) =
          Polynomial.toLaurent (Polynomial.C r)
        rw [toLaurent_polynomialLift, Polynomial.toLaurent_C]
        exact x.commutes r) }
  let q := (Lie.pointCoordinates H).symm y
  have he : Lie.affineMap H (sp (0 : K)) z = Lie.affineMap H Polynomial.toLaurentAlg q := by
    apply (Lie.pointCoordinates H).injective
    change x = Lie.pointCoordinates H (Lie.affineMap H Polynomial.toLaurentAlg
      ((Lie.pointCoordinates H).symm y))
    rw [Lie.pointCoordinates_naturality, Equiv.apply_symm_apply]
    exact (AlgHom.ext (toLaurent_polynomialLift x.toRingHom hx)).symm
  refine ⟨q, fun t => ?_⟩
  rw [he, ← Lie.affineMap_comp, ev_incl]

private theorem quotient_extension (h : IsWeylWordCocharacter f g φ)
    (h' : IsWeylWordCocharacter f g' ψ) :
    ∃ q : Lie.AffinePoints H (Polynomial K), ∀ t : Kˣ,
      Lie.affineMap H (Polynomial.aeval (t : K)) q =
      cocharacterValue φ t * (cocharacterValue ψ t)⁻¹ := by
  obtain ⟨F, hF⟩ := h.1.1
  obtain ⟨G, hG⟩ := h.2.1.1
  obtain ⟨G', hG'⟩ := h'.2.1.1
  let A := polynomialAlgebra (base K)
  let z := Lie.affineMap H (Polynomial.aeval (parameter K)) G * genericValue φ A *
    (genericValue ψ A)⁻¹ * (Lie.affineMap H (Polynomial.aeval (parameter K)) G')⁻¹
  have hz (s : K) (t : Kˣ) : Lie.affineMap H (ev t) (Lie.affineMap H (sp s) z) =
      g (s / (t : K)) * cocharacterValue φ t * (cocharacterValue ψ t)⁻¹ *
      (g' (s / (t : K)))⁻¹ := by
    have he (Q : Lie.AffinePoints H (Polynomial K)) :
        Lie.affineMap H (ev t) (Lie.affineMap H (sp s)
          (Lie.affineMap H (Polynomial.aeval (parameter K)) Q)) =
        Lie.affineMap H (Polynomial.aeval (s / (t : K))) Q := by
      rw [← Lie.affineMap_comp, eval_curve, AlgHom.comp_apply, eval_parameter]
    simp only [z, A, map_mul, map_inv, he, hG, hG']
    rw [genericValue_sp, genericValue_sp, genericValue_ev, genericValue_ev]
  have hp (s : Kˣ) : ∃ q : Lie.AffinePoints H (Polynomial K), ∀ t : Kˣ,
      Lie.affineMap H (ev t) (Lie.affineMap H (sp (s : K)) z) =
      Lie.affineMap H (Polynomial.aeval (t : K)) q := by
    let b : Kˣ := -s⁻¹
    have hs : (s : K) = -(b : K)⁻¹ := by simp [b]
    let F' := Lie.affineMap H (Polynomial.aeval (Polynomial.C (-(b : K)) * Polynomial.X)) F
    let w (r : K → Lie.AffinePoints H K) :=
      Lie.affineMap H (Algebra.ofId K (Polynomial K)) (weylWord f r b)
    refine ⟨F' * w g * (F' * w g')⁻¹, fun t => ?_⟩
    rw [hz, quotient_identity h h' s b t hs]
    simp only [F', w, map_mul, map_inv, eval_constant]
    rw [eval_scaled, hF]
  obtain ⟨q, hq⟩ := polynomial_specialization z hp
  refine ⟨q, fun t => ?_⟩
  rw [← hq, hz, zero_div, at_zero h.2.1, at_zero h'.2.1, one_mul, inv_one, mul_one]

private theorem limit_conjugates (q : Lie.AffinePoints H (Polynomial K))
    (hq : ∀ t : Kˣ, Lie.affineMap H (Polynomial.aeval (t : K)) q =
      cocharacterValue φ t * (cocharacterValue ψ t)⁻¹) (a : Kˣ) :
    let d := Lie.affineMap H (Polynomial.aeval (0 : K)) q
    cocharacterValue ψ a = d⁻¹ * cocharacterValue φ a * d := by
  let c := Lie.affineMap H (Algebra.ofId K (Polynomial K))
  have he : Lie.affineMap H (Polynomial.aeval (Polynomial.C (a : K) * Polynomial.X)) q =
      c (cocharacterValue φ a) * q * (c (cocharacterValue ψ a))⁻¹ := by
    apply polynomialPoint_ext
    intro t
    rw [eval_scaled, ← Units.val_mul, hq, value_mul, value_mul]
    simp only [c, map_mul, map_inv, eval_constant, hq]
    group
  have he0 := congrArg (Lie.affineMap H (Polynomial.aeval (0 : K))) he
  rw [eval_scaled, mul_zero] at he0
  simp only [map_mul, c, map_inv, eval_constant] at he0
  dsimp only
  exact (eq_inv_mul_iff_mul_eq.mpr (eq_mul_inv_iff_mul_eq.mp he0)).trans (mul_assoc _ _ _).symm

set_option maxHeartbeats 100000 in
private theorem orbit_extension {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    (χ : (Gm (Spec R)).toGrp ⟶ G) (B : CommAlgCat.{u} R)
    (x : (algSpec R).obj (op B) ⟶ G.X)
    (q : (algSpec R).obj (op (polynomialAlgebra B)) ⟶ G.X)
    (ho : (algSpec R).map (polynomialInclusion B).op ≫ q =
      (unitPoint (universal B) ≫ χ.hom.hom) * ((algSpec R).map (constant B).op ≫ x) *
      (unitPoint (universal B) ≫ χ.hom.hom)⁻¹) :
    x ∈ (Dynamic.parabolic χ).carrier ((algSpec R).obj (op B)) := by
  let e := (polynomialSchemeIso B).inv ≫ q
  refine ⟨AffineLine.polynomialPointInv (affineTestMap B) ≫ e,
    AffineLine.whiskerLeft_comp_of_laurentInclusion (affineTestMap B)
      (o := Dynamic.orbit χ x) (e := e) ?_⟩
  apply (cancel_epi (laurentSchemeIso B).hom).mp
  dsimp only [e]
  rw [← Category.assoc, laurentSchemeIso_comp_inclusion, Category.assoc, Iso.hom_inv_id_assoc]
  have h₁ := laurentSchemeIso_comp_fst B
  have h₂ := laurentSchemeIso_comp_snd B
  rw [← Category.assoc] at h₁ h₂
  rw [← Category.assoc (laurentSchemeIso B).hom, Dynamic.orbit]
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc _ _ χ.hom.hom,
    ← Category.assoc _ _ x, h₁, h₂]
  exact ho

set_option maxHeartbeats 100000 in
/-- A polynomial formula on field units gives an extension of the actual orbit map. -/
private theorem mem_parabolic_of_polynomial (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H)
    (x : Lie.AffinePoints H K) (q : Lie.AffinePoints H (Polynomial K))
    (hq : ∀ t : Kˣ, Lie.affineMap H (Polynomial.aeval (t : K)) q =
      cocharacterValue φ t * x * (cocharacterValue φ t)⁻¹) :
    x ∈ (Dynamic.parabolic φ).carrier ((algSpec _).obj (op (base K))) := by
  have ho : Lie.affineMap H Polynomial.toLaurentAlg q =
      genericValue φ (base K) * Lie.affineMap H (Algebra.ofId K (LaurentPolynomial K)) x *
      (genericValue φ (base K))⁻¹ := by
    apply laurentPoint_ext
    intro t
    rw [← Lie.affineMap_comp, ev_incl, hq, map_mul, map_mul, map_inv, genericValue_ev,
      eval_constant]
  exact orbit_extension φ (base K) x q ho

private theorem conjugation_orbit {M : Type*} [Group M] (d a : M) :
    a * (d⁻¹ * a * d)⁻¹ * d⁻¹ = a * d⁻¹ * a⁻¹ := by group

set_option maxHeartbeats 100000 in
private theorem limit_mem_parabolic (q : Lie.AffinePoints H (Polynomial K))
    (hq : ∀ t : Kˣ, Lie.affineMap H (Polynomial.aeval (t : K)) q =
      cocharacterValue φ t * (cocharacterValue ψ t)⁻¹) :
    (Lie.affineMap H (Polynomial.aeval (0 : K)) q)⁻¹ ∈
      (Dynamic.parabolic φ).carrier ((algSpec _).obj (op (base K))) := by
  let d := Lie.affineMap H (Polynomial.aeval (0 : K)) q
  apply mem_parabolic_of_polynomial φ d⁻¹
    (q * Lie.affineMap H (Algebra.ofId K (Polynomial K)) d⁻¹)
  intro t
  rw [map_mul, hq, eval_constant, limit_conjugates q hq t]
  exact conjugation_orbit d _

end WordComparison

open WordComparison

set_option backward.isDefEq.respectTransparency false in
/-- Two diagonal words with a common upper curve are conjugate by an element of
  the dynamic parabolic of the first cocharacter. -/
theorem wordParabolicComparison : WordParabolicComparisonStatement.{u} := by
  intro K _ _ H _ _ f g g' φ ψ h h'
  obtain ⟨q, hq⟩ := quotient_extension h h'
  let d := Lie.affineMap H (Polynomial.aeval (0 : K)) q
  let i : (algSpec (CommRingCat.of K)).obj (op (base K)) ≅
      Over.mk (𝟙 (Spec (CommRingCat.of K))) := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of K))
    simp)
  refine ⟨i.inv ≫ d⁻¹, (Dynamic.parabolic φ).comp_mem i.inv (limit_mem_parabolic q hq), ?_⟩
  apply Grp.hom_ext
  apply Gm.hom_ext_kpoints
  intro x
  apply (cancel_epi i.hom).mp
  rw [Grp.comp_hom_hom, ← Category.assoc i.hom, ← Category.assoc i.hom,
    ← Category.assoc (i.hom ≫ x), comp_innerIso_hom]
  have hc : H.constantPoint (i.inv ≫ d⁻¹) ((algSpec _).obj (op (base K))) = d⁻¹ := by
    unfold constantPoint
    have hi : (Over.homMk ((algSpec (CommRingCat.of K)).obj (op (base K))).hom (by simp) :
        (algSpec (CommRingCat.of K)).obj (op (base K)) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) =
        i.hom := by
      apply Over.OverMorphism.ext
      exact (Over.w i.hom).symm.trans (Category.comp_id _)
    rw [hi, Iso.hom_inv_id_assoc]
  rw [hc, inv_inv]
  let t := Gm.affinePointsEquiv (Spec.algebraMap K K) (i.hom ≫ x)
  have ht := limit_conjugates q hq t
  simpa only [cocharacterValue, t, MulEquiv.symm_apply_apply] using ht

end Langlands.Endoscopy.Weighted.GradedNilpotent
