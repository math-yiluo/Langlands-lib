import Langlands.GroupScheme.Dynamic.IntegralLimitStatement
import Langlands.GroupScheme.Dynamic.AffineExtension
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Dynamic.LimitMap

/-! # Integral points of a dynamic parabolic have integral limits -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace AffineLine

section LaurentRange

variable {A : Type u} [CommRing A]

/-- The coefficients of `toLaurent (trunc p)` are those of `p` in nonnegative degrees. -/
theorem coeff_toLaurent_trunc (p : LaurentPolynomial A) (n : ℤ) :
    (Polynomial.toLaurent (LaurentPolynomial.trunc p)).coeff n =
      if 0 ≤ n then p.coeff n else 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | C_mul_T m r =>
    rw [LaurentPolynomial.trunc_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    split_ifs with hm hn hn
    · lift m to ℕ using hm
      rw [Int.toNat_natCast, Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    · lift m to ℕ using hm
      rw [Int.toNat_natCast, Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
    · rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
    · rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- A Laurent polynomial lies in the image of `A[X]` once its coefficients of negative degree
vanish. -/
theorem toLaurent_trunc_eq_of_coeff {p : LaurentPolynomial A}
    (hp : ∀ n : ℤ, n < 0 → p.coeff n = 0) :
    Polynomial.toLaurent (LaurentPolynomial.trunc p) = p := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext n
  rw [coeff_toLaurent_trunc]
  split_ifs with hn
  · rfl
  · exact (hp n (by omega)).symm

/-- Let `ψ : A' ⟶ A` be injective. A Laurent polynomial over `A'` whose image over `A` is a
polynomial is a polynomial. -/
theorem toLaurent_trunc_eq_of_map {A A' : Type u} [CommRing A] [CommRing A'] (ψ : A' →+* A)
    (hψ : Function.Injective ψ) {p : LaurentPolynomial A'} {q : Polynomial A}
    (hpq : AddMonoidAlgebra.mapRingHom ℤ ψ p = Polynomial.toLaurent q) :
    Polynomial.toLaurent (LaurentPolynomial.trunc p) = p := by
  apply toLaurent_trunc_eq_of_coeff
  intro n hn
  have h := congrArg (fun r : LaurentPolynomial A => r.coeff n) hpq
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at h
  rw [← Polynomial.trunc_toLaurent q, coeff_toLaurent_trunc, ite_eq_right (by omega)] at h
  exact hψ (h.trans (map_zero ψ).symm)

end LaurentRange

section Extension

/-- Let `ψ : A' ⟶ A` be an injective ring homomorphism and let `Q` be affine over `Spec A'`.
If an orbit-type morphism `o : Spec A' ×_{A'} 𝔾_{m,A'} ⟶ Q` extends over `𝔸¹` after restriction
to `Spec A`, then it extends over `𝔸¹_{A'}`: an `A'`-Laurent polynomial that is an `A`-polynomial
is an `A'`-polynomial. -/
theorem exists_extension_of_injective {A A' : CommRingCat.{u}} (ψ : A' ⟶ A)
    (hψ : Function.Injective ψ) (Q : Over (Spec A')) [IsAffineHom Q.hom]
    (o : Over.mk (𝟙 (Spec A')) ⊗ (Gm (Spec A')).X ⟶ Q)
    (e' : Over.mk (Spec.map ψ) ⊗ scheme (Spec A') ⟶ Q)
    (he' : Over.mk (Spec.map ψ) ◁ unitInclusion (Spec A') ≫ e' =
      (Over.homMk (Spec.map ψ) (by simp) :
        Over.mk (Spec.map ψ) ⟶ Over.mk (𝟙 (Spec A'))) ▷ (Gm (Spec A')).X ≫ o) :
    ∃ e : Over.mk (𝟙 (Spec A')) ⊗ scheme (Spec A') ⟶ Q,
      Over.mk (𝟙 (Spec A')) ◁ unitInclusion (Spec A') ≫ e = o := by
  let g := 𝟙 (Spec A')
  let f := Spec.map ψ
  let a : Over.mk f ⟶ Over.mk g := Over.homMk f (by simp [g])
  have hcompat : laurentInclusion f ≫ polynomialPoint f ≫ e' =
      laurentMap a ≫ laurentPoint g ≫ o := by
    rw [laurentInclusion_comp_of_whiskerLeft f he', ← Category.assoc,
      laurentPoint_comp_whiskerRight, Category.assoc]
  have : IsAffine Q.left := isAffine_of_isAffineHom Q.hom
  let iso := Q.left.isoSpec
  let φr : Γ(Q.left, ⊤) ⟶ CommRingCat.of (LaurentPolynomial A') :=
    Spec.preimage ((laurentPoint g ≫ o).left ≫ iso.hom)
  let φK : Γ(Q.left, ⊤) ⟶ CommRingCat.of (Polynomial A) :=
    Spec.preimage ((polynomialPoint f ≫ e').left ≫ iso.hom)
  have hφr : Spec.map φr = (laurentPoint g ≫ o).left ≫ iso.hom := Spec.map_preimage _
  have hφK : Spec.map φK = (polynomialPoint f ≫ e').left ≫ iso.hom := Spec.map_preimage _
  have hring : φr ≫ laurentCoeffMap ψ = φK ≫ polynomialToLaurent A := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφr, hφK]
    have h := congrArg (fun k => k.left ≫ iso.hom) hcompat
    simp only [Over.comp_left, Category.assoc] at h
    have h1 : (laurentInclusion f).left = Spec.map (polynomialToLaurent A) := rfl
    have h2 : (laurentMap a).left = Spec.map (laurentCoeffMap ψ) := by
      change Spec.map (laurentCoeffMap (Spec.preimage (Spec.map ψ))) = _
      rw [Spec.preimage_map]
    rw [h1, h2] at h
    simp only [Over.comp_left, Category.assoc]
    exact h.symm
  have hmem : ∀ s, φr s ∈ (Polynomial.toLaurent : Polynomial A' →+* _).range := fun s =>
    ⟨_, toLaurent_trunc_eq_of_map ψ.hom hψ
      (congrArg (fun k => k s) (congrArg CommRingCat.Hom.hom hring))⟩
  let φ' : Γ(Q.left, ⊤) ⟶ CommRingCat.of (Polynomial A') :=
    CommRingCat.ofHom
      ((RingEquiv.ofLeftInverse (f := (Polynomial.toLaurent : Polynomial A' →+* _))
        LaurentPolynomial.leftInverse_trunc_toLaurent).symm.toRingHom.comp
        (φr.hom.codRestrict _ hmem))
  have hφ' : φ' ≫ polynomialToLaurent A' = φr := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change Polynomial.toLaurent (LaurentPolynomial.trunc (φr s)) = φr s
    obtain ⟨q, hq⟩ := hmem s
    rw [← hq, Polynomial.trunc_toLaurent]
  -- the structure map of `Q`, on rings
  let qr : A' ⟶ Γ(Q.left, ⊤) := Spec.preimage (iso.inv ≫ Q.hom)
  have hqr : Spec.map qr = iso.inv ≫ Q.hom := Spec.map_preimage _
  have hqφ : qr ≫ φ' = polynomialC A' := by
    have hl : qr ≫ φr = polynomialC A' ≫ polynomialToLaurent A' := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hφr, hqr, Category.assoc, Iso.hom_inv_id_assoc,
        Over.w (laurentPoint g ≫ o)]
      simp [g]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Polynomial.toLaurent_injective
    have := congrArg (fun k => k x) (congrArg CommRingCat.Hom.hom hl)
    rw [← hφ'] at this
    exact this
  let E : polynomialScheme g ⟶ Q := Over.homMk (Spec.map φ' ≫ iso.inv) (by
    change (Spec.map φ' ≫ iso.inv) ≫ Q.hom = Spec.map (polynomialC A') ≫ g
    rw [Category.assoc, ← hqr, ← Spec.map_comp, hqφ]
    simp [g])
  have hE : laurentInclusion g ≫ E = laurentPoint g ≫ o := by
    apply Over.OverMorphism.ext
    change Spec.map (polynomialToLaurent A') ≫ Spec.map φ' ≫ iso.inv = (laurentPoint g ≫ o).left
    rw [← Category.assoc, ← Spec.map_comp, hφ', hφr, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact ⟨polynomialPointInv g ≫ E, whiskerLeft_comp_of_laurentInclusion g hE⟩

end Extension

end AffineLine

namespace Dynamic

/-- Integral points of `P_G(λ)` have integral limits: for an integral model `M` over a domain
`R` with fraction field `K` and a cocharacter `χ` of `M` with generic fibre `λ`, the limit of an
integral point is integral. -/
theorem integralLimit : IntegralLimitStatement.{u} := by
  intro R K _ _ _ _ _ G M χ lam hlam g l hg hl
  obtain ⟨x, rfl⟩ := hg
  subst hlam
  let b := Spec.algebraMap R K
  let a : Over.mk b ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R))) := Over.homMk b (by simp)
  let xK := baseChangeSectionHom b M.group x
  let lK : rationalPoints M.genericFibre := l ≫ M.genericIso.inv.hom.hom
  -- the limit over `K`, on the actual generic fibre
  have h1 : HasLimit (baseChangeCocharacter b χ) xK lK := by
    have h := hl.comp_hom _ M.genericIso.inv
    have hχ : (baseChangeCocharacter b χ ≫ M.genericIso.hom) ≫ M.genericIso.inv =
        baseChangeCocharacter b χ := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hx : M.integralPointMap x ≫ M.genericIso.inv.hom.hom = xK := by
      change (xK ≫ M.genericIso.hom.hom.hom) ≫ M.genericIso.inv.hom.hom = xK
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
        Category.comp_id]
    rw [hχ, hx] at h
    exact h
  -- the limit over `K`, as a point of `M` over `Spec K ⟶ Spec R`
  let i : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
    (Over.isoMk (Iso.refl _) (by simp) :
      Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K))))).hom
  have h3 : HasLimit χ (baseChangeBasePointsEquiv b M.group xK)
      (baseChangeBasePointsEquiv b M.group lK) :=
    ((hasLimit_baseChange_iff b χ xK lK).mp h1).comp χ i
  have hxK : baseChangeBasePointsEquiv b M.group xK = a ≫ x :=
    MulEquiv.apply_symm_apply _ _
  rw [hxK] at h3
  obtain ⟨eK, heK, hlK⟩ := h3
  -- extend the orbit of `x` over `𝔸¹_R`
  obtain ⟨e, he⟩ := AffineLine.exists_extension_of_injective
    (CommRingCat.ofHom (algebraMap R K)) (IsFractionRing.injective R K) M.group.X
    (orbit χ x) eK (heK.trans (whiskerRight_orbit χ a x).symm)
  have hR : HasLimit χ x (evalZero e) := ⟨e, he, rfl⟩
  refine ⟨evalZero e, ?_⟩
  have hsec : baseChangeSectionHom b M.group (evalZero e) = lK := by
    apply (baseChangeBasePointsEquiv b M.group).injective
    have hb : baseChangeBasePointsEquiv b M.group (baseChangeSectionHom b M.group (evalZero e)) =
        a ≫ evalZero e :=
      MulEquiv.apply_symm_apply _ _
    rw [hb]
    exact (hR.comp χ a).unique χ ⟨eK, heK, hlK⟩
  change baseChangeSectionHom b M.group (evalZero e) ≫ M.genericIso.hom.hom.hom = l
  rw [hsec]
  change (l ≫ M.genericIso.inv.hom.hom) ≫ M.genericIso.hom.hom.hom = l
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

end Dynamic

end Langlands.GroupScheme
