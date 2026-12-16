import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessStatement
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.LocalField.FiniteExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Local finiteness of first Galois cohomology for arbitrary tori -/

noncomputable section

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisPointComparison

namespace TorusH1

section FiniteGroup

variable {Γ : Type u} [Group Γ] {A : Type v} [Group A]

/-- Change of trivialization preserves the crossed homomorphism identity. -/
theorem changePoint (ρ : Γ → MulAut A)
    (hmul : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x)) (c : Γ → A)
    (hc : ∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)) (a : A) (σ τ : Γ) :
    a⁻¹ * c (σ * τ) * ρ (σ * τ) a =
      (a⁻¹ * c σ * ρ σ a) * ρ σ (a⁻¹ * c τ * ρ τ a) := by
  rw [hc, hmul, map_mul, map_mul, map_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

end FiniteGroup

section Powers

variable {Γ : Type u} [Group Γ] [Fintype Γ] {A : Type v} [CommGroup A]

/-- The product of the values trivializes the group-order power of a cocycle. -/
theorem prod_cocycle (ρ : Γ → MulAut A) (c : Γ → A)
    (hc : ∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)) (σ : Γ) :
    c σ ^ Fintype.card Γ * ρ σ (∏ τ, c τ) = ∏ τ, c τ := by
  have h := Fintype.prod_equiv (Equiv.mulLeft σ) (fun τ => c σ * ρ σ (c τ)) c
    (fun τ => (hc σ τ).symm)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod] at h
  exact h

/-- Normalizing the product modulo powers leaves only finitely many
possibilities for every value of the changed cocycle. -/
theorem finite_representatives (ρ : Γ → MulAut A)
    (hmul : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x))
    (hpowers : ∃ S : Set A, S.Finite ∧ ∀ x, ∃ p ∈ S, ∃ a : A, x = a ^ Fintype.card Γ * p)
    (hroots : ∀ y : A, {x : A | x ^ Fintype.card Γ = y}.Finite) :
    ∃ (n : ℕ) (r : Fin n → Γ → A),
      (∀ i σ τ, r i (σ * τ) = r i σ * ρ σ (r i τ)) ∧
      ∀ c : Γ → A, (∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)) →
        ∃ i a, ∀ σ, c σ = a⁻¹ * r i σ * ρ σ a := by
  classical
  obtain ⟨S, hS, hcover⟩ := hpowers
  let R : Set (Γ → A) := {r | (∀ σ τ, r (σ * τ) = r σ * ρ σ (r τ)) ∧
    ∃ p ∈ S, ∀ σ, r σ ^ Fintype.card Γ = p / ρ σ p}
  have hR : R.Finite := by
    let := hS.fintype
    have h := Set.finite_iUnion (fun p : S => Set.Finite.pi'
      (t := fun σ : Γ => {x : A | x ^ Fintype.card Γ = p.val / ρ σ p.val})
      (fun _ => hroots _))
    apply h.subset
    rintro r ⟨_, p, hp, hr⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hr⟩
  let := hR.fintype
  let e := (Fintype.equivFin R).symm
  refine ⟨_, fun i => (e i).val, fun i => (e i).property.1, fun c hc => ?_⟩
  obtain ⟨p, hp, a, ha⟩ := hcover (∏ σ, c σ)
  let r (σ : Γ) := a⁻¹ * c σ * ρ σ a
  have hr : r ∈ R := by
    refine ⟨changePoint ρ hmul c hc a, p, hp, fun σ => ?_⟩
    have h := prod_cocycle ρ c hc σ
    rw [ha, map_mul] at h
    symm
    apply div_eq_iff_eq_mul.mpr
    symm
    apply mul_left_cancel (a := a ^ Fintype.card Γ)
    unfold r
    rw [mul_pow, mul_pow, inv_pow, ← map_pow]
    simpa only [mul_assoc, mul_inv_cancel_left] using h
  obtain ⟨i, hi⟩ := e.surjective ⟨r, hr⟩
  refine ⟨i, a⁻¹, fun σ => ?_⟩
  simp only [hi, inv_inv, map_inv]
  change c σ = a * (a⁻¹ * c σ * ρ σ a) * (ρ σ a)⁻¹
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

end Powers

section Coordinates

variable {A : Type v} [Group A] {E I : Type u} [Field E] [Finite I]

/-- The fibres of a positive power are finite in a finite product of field units. -/
theorem finite_roots (e : A ≃* (I → Eˣ)) {d : ℕ} (hd : 0 < d) (y : A) :
    {x : A | x ^ d = y}.Finite := by
  let f (x : A) (i : I) : E := e x i
  have hf : Function.Injective f := fun x y h => e.injective (funext fun i =>
    Units.ext (congrFun h i))
  apply Set.Finite.of_injOn (f := f) _ hf.injOn (Set.Finite.pi'
    (t := fun i : I => {z | (Polynomial.X ^ d - Polynomial.C (f y i)).IsRoot z})
    (fun i => Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hd _)))
  rintro x hx i
  change x ^ d = y at hx
  subst y
  simp [Polynomial.IsRoot, f]

/-- The valuation and unit power quotient in each coordinate supplies finitely
many simultaneous representatives for a split point group. -/
theorem finite_power_cover [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E]
    (e : A ≃* (I → Eˣ)) {d : ℕ} (hd : 0 < d) :
    ∃ S : Set A, S.Finite ∧ ∀ x, ∃ p ∈ S, ∃ a : A, x = a ^ d * p := by
  classical
  let H := (powMonoidHom d : Eˣ →* Eˣ).range
  have : Finite (Eˣ ⧸ H) := Langlands.GaloisCohomology.Local.finite_quotient_range_powMonoidHom
    (Nat.cast_ne_zero.mpr hd.ne')
  let r (q : I → Eˣ ⧸ H) := e.symm (fun i => (q i).out)
  refine ⟨Set.range r, Set.finite_range r, fun x => ?_⟩
  let q (i : I) : Eˣ ⧸ H := e x i
  have h (i : I) : ∃ a : Eˣ, a ^ d = e x i / (q i).out :=
    QuotientGroup.eq_iff_div_mem.mp (show (e x i : Eˣ ⧸ H) = ↑(q i).out from
      (Quotient.out_eq (q i)).symm)
  choose a ha using h
  refine ⟨r q, ⟨q, rfl⟩, e.symm a, e.injective ?_⟩
  unfold r
  rw [map_mul, map_pow, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  funext i
  exact div_eq_iff_eq_mul.mp (ha i).symm

end Coordinates

section Split

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    (T : GroupScheme (Spec (CommRingCat.of F)))

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates from a splitting over the base intertwine the action with
ordinary coefficient automorphisms on every unit. -/
theorem split_coordinates (hT : IsSplitTorus T) (K : Type u) [Field K] [Algebra F K] :
    ∃ (I : Type u) (_ : Finite I)
      (e : T.affinePoints (CommAlgCat.of F K) ≃* (I → Kˣ)),
      ∀ (σ : K ≃ₐ[F] K) x i, e (GaloisPoint.conjugate F K T σ x) i = σ • e x i := by
  obtain ⟨I, hI, ⟨i⟩⟩ := hT
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))
  let e : T.affinePoints (CommAlgCat.of F K) ≃* (I → Kˣ) :=
    (isoPointsEquiv i X).trans (splitTorus.affinePointsEquiv I X.hom)
  refine ⟨I, hI, e, fun σ x j => ?_⟩
  let f := i.hom ≫ Limits.Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of F))).toGrp) j
  let y := x ≫ f.hom.hom
  change Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K)
    ((GaloisPoint.conjugate F K T σ x ≫ i.hom.hom.hom) ≫
      (Limits.Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of F))).toGrp) j).hom.hom) = _
  simp only [Category.assoc]
  change Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K)
    (((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ x) ≫
      (i.hom.hom.hom ≫ (Limits.Pi.π (fun _ : I =>
        (Gm (Spec (CommRingCat.of F))).toGrp) j).hom.hom)) = _
  rw [Category.assoc]
  have h := GaloisPoint.gm_units_conjugate F K σ y
  simp only [y, f, Grp.comp_hom_hom] at h
  exact h

/-- Hilbert 90 coordinate by coordinate on a split torus. -/
theorem split_coboundary [FiniteDimensional F K] (hT : IsSplitTorus T)
    (c : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K))
    (hc : ∀ σ τ, c (σ * τ) = c σ * GaloisPoint.conjugate F K T σ (c τ)) :
    ∃ a, ∀ σ, c σ = a⁻¹ * GaloisPoint.conjugate F K T σ a := by
  obtain ⟨I, _, e, he⟩ := split_coordinates T hT K
  have h (i : I) : ∃ a : Kˣ, ∀ σ : K ≃ₐ[F] K, σ • a / a = e (c σ) i := by
    apply groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (fun σ => e (c σ) i)
    intro σ τ
    change e (c (σ * τ)) i = _
    rw [hc, map_mul, Pi.mul_apply, he, mul_comm]
  choose a ha using h
  refine ⟨e.symm a, fun σ => e.injective ?_⟩
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
  funext i
  rw [Pi.mul_apply, Pi.inv_apply, he, MulEquiv.apply_symm_apply, ← ha, div_eq_mul_inv,
    mul_comm]

open GaloisCocycleFiniteRecovery GaloisPoint

/-- Over a possibly infinite Galois extension, recover at a finite Galois
level before applying the split case. -/
theorem split_coboundary_of_finite [IsGalois F K] [IsAffine T.X.left] (hT : IsSplitTorus T)
    (c : (K ≃ₐ[F] K) → T.affinePoints (CommAlgCat.of F K))
    (hc : ∀ σ τ, c (σ * τ) = c σ * conjugate F K T σ (c τ))
    (h : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, c σ = 1) :
    ∃ a, ∀ σ, c σ = a⁻¹ * conjugate F K T σ a := by
  obtain ⟨E, hfin, hgal, hE⟩ := exists_finite_galois_trivial c h
  obtain ⟨a, ha⟩ := split_coboundary T hT (value T c hc E hE) (value_mul T c hc E hE)
  refine ⟨relativeExtend F E K T a, fun σ => ?_⟩
  rw [← extend_value T c hc E hE σ, ha, map_mul, map_inv, relativeExtend_conjugate]

/-- The fixing condition on a finite intermediate field survives restriction
of the Galois group to the splitting field. -/
theorem restrict_finite (E L : IntermediateField F K)
    [FiniteDimensional F E] [FiniteDimensional F L] :
    ∃ M : IntermediateField E K, FiniteDimensional E M ∧
      ∀ σ ∈ M.fixingSubgroup, σ.restrictScalars F ∈ L.fixingSubgroup := by
  let M := IntermediateField.extendScalars (show E ≤ E ⊔ L from le_sup_left)
  have : FiniteDimensional F M := inferInstanceAs (FiniteDimensional F ↥(E ⊔ L))
  refine ⟨M, FiniteDimensional.right F E M, fun σ hσ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  exact fun x hx => hσ x (show x ∈ E ⊔ L from (show L ≤ E ⊔ L from le_sup_right) hx)

/-- After a single change of point, a continuous cocycle is trivial on the
whole fixing subgroup of the chosen splitting field. -/
theorem trivial_on_splitting_field [IsGalois F K] [IsAffine T.X.left]
    (E : IntermediateField F K) [FiniteDimensional F E]
    (hT : IsSplitTorus (baseChanged F E T))
    (c : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K T))
    (hc : IsFiniteGaloisCocycle F K T c) :
    ∃ a : rationalPoints (baseChanged F K T),
      ∀ σ ∈ E.fixingSubgroup, a⁻¹ * c σ * rationalConjugate F K T σ a = 1 := by
  let S := baseChanged F E T
  let e := (coefficientBaseChangeEquiv F E K T).trans (baseChangeCoeffEquiv F K T).symm
  have he (σ : K ≃ₐ[E] K) (x : S.affinePoints (CommAlgCat.of E K)) :
      e (conjugate E K S σ x) = rationalConjugate F K T (σ.restrictScalars F) (e x) := by
    apply (baseChangeCoeffEquiv F K T).injective
    simp only [e, S, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      coefficientBaseChangeEquiv_conjugate, baseChangeCoeffEquiv_rationalConjugate,
      relativeConjugate]
  let d (σ : K ≃ₐ[E] K) := e.symm (c (σ.restrictScalars F))
  have hd (σ τ : K ≃ₐ[E] K) : d (σ * τ) = d σ * conjugate E K S σ (d τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [d, MulEquiv.apply_symm_apply]
    exact hc.1 (σ.restrictScalars F) (τ.restrictScalars F)
  obtain ⟨L, hL, hl⟩ := hc.2
  obtain ⟨M, hM, hm⟩ := restrict_finite E L
  have htriv (σ) (hσ : σ ∈ M.fixingSubgroup) : d σ = 1 := by
    unfold d
    rw [hl _ (hm σ hσ), map_one]
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback T.X.hom (baseMap F E))
    infer_instance
  obtain ⟨b, hb⟩ := split_coboundary_of_finite S hT d hd ⟨M, hM, htriv⟩
  refine ⟨(e b)⁻¹, fun σ hσ => ?_⟩
  let τ := E.fixingSubgroupEquiv ⟨σ, hσ⟩
  have h : c σ = (e b)⁻¹ * rationalConjugate F K T σ (e b) := by
    have eq := congrArg e (hb τ)
    unfold d at eq
    rw [map_mul, map_inv, he, MulEquiv.apply_symm_apply] at eq
    exact eq
  rw [h, map_inv, inv_inv, mul_inv_cancel_left, mul_inv_cancel]

end Split

section Descent

open GaloisCocycleFiniteRecovery

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  (T : GroupScheme (Spec (CommRingCat.of F)))

/-- Finite-level representatives for the actual, possibly twisted, action on
points over a local splitting field. -/
theorem finite_level [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
    (hT : IsSplitTorus (baseChanged F E T)) :
    ∃ (n : ℕ) (r : Fin n → (E ≃ₐ[F] E) → rationalPoints (baseChanged F E T)),
      (∀ i σ τ, r i (σ * τ) = r i σ * rationalConjugate F E T σ (r i τ)) ∧
      ∀ c : (E ≃ₐ[F] E) → rationalPoints (baseChanged F E T),
        (∀ σ τ, c (σ * τ) = c σ * rationalConjugate F E T σ (c τ)) →
        ∃ i a, ∀ σ, c σ = a⁻¹ * r i σ * rationalConjugate F E T σ a := by
  classical
  obtain ⟨I, hI, e, _⟩ := split_coordinates _ hT E
  let b := (rationalCoeffEquiv E (baseChanged F E T)).trans e
  let : CommGroup (rationalPoints (baseChanged F E T)) :=
    { (inferInstance : Group (rationalPoints (baseChanged F E T))) with
      mul_comm := fun x y => b.injective (by rw [map_mul, map_mul, mul_comm]) }
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let := Fintype.ofFinite (E ≃ₐ[F] E)
  exact finite_representatives (rationalConjugate F E T) (rationalConjugate_mul F E T)
    (finite_power_cover b Fintype.card_pos) (finite_roots b Fintype.card_pos)

variable [IsAffine T.X.left]

/-- Inflation of a finite-level cocycle, using extension of points on actual
base changes, is a cocycle trivial on the fixing subgroup. -/
theorem inflate (E : IntermediateField F K) [FiniteDimensional F E] [Normal F E]
    (c : (E ≃ₐ[F] E) → rationalPoints (baseChanged F E T))
    (hc : ∀ σ τ, c (σ * τ) = c σ * rationalConjugate F E T σ (c τ)) :
    IsFiniteGaloisCocycle F K T
      (fun σ => relativeRationalExtend F E K T (c (σ.restrictNormal E))) := by
  constructor
  · intro σ τ
    have h : (σ * τ).restrictNormal E = σ.restrictNormal E * τ.restrictNormal E :=
      map_mul (AlgEquiv.restrictNormalHom E) σ τ
    dsimp only
    rw [h, hc, map_mul, relativeRationalExtend_rationalConjugate]
  · refine ⟨E, inferInstance, fun σ hσ => ?_⟩
    have h : σ.restrictNormal E = 1 := by
      change σ ∈ (AlgEquiv.restrictNormalHom E).ker
      rwa [E.restrictNormalHom_ker]
    have hc1 := hc 1 1
    rw [one_mul, rationalConjugate_one] at hc1
    have hc' : c 1 = 1 := mul_left_cancel (hc1.symm.trans (mul_one _).symm)
    dsimp only
    rw [h, hc', map_one]

variable [IsGalois F K]

/-- Every class has a representative inflated from the same splitting field. -/
theorem descent (E : IntermediateField F K) [FiniteDimensional F E] [Normal F E]
    (hT : IsSplitTorus (baseChanged F E T))
    (c : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K T))
    (hc : IsFiniteGaloisCocycle F K T c) :
    ∃ d : (E ≃ₐ[F] E) → rationalPoints (baseChanged F E T),
      (∀ σ τ, d (σ * τ) = d σ * rationalConjugate F E T σ (d τ)) ∧
      ∃ a, ∀ σ, c σ = a⁻¹ * relativeRationalExtend F E K T (d (σ.restrictNormal E)) *
        rationalConjugate F K T σ a := by
  obtain ⟨a, ha⟩ := trivial_on_splitting_field T E hT c hc
  let b (σ : K ≃ₐ[F] K) := a⁻¹ * c σ * rationalConjugate F K T σ a
  have hb := changePoint (rationalConjugate F K T) (rationalConjugate_mul F K T) c hc.1 a
  refine ⟨rationalValue T b hb E ha, rationalValue_mul T b hb E ha, a⁻¹, fun σ => ?_⟩
  rw [relativeRationalExtend_rationalValue, inv_inv, map_inv]
  simp only [b, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

/-- Finiteness over an arbitrary Galois extension containing a finite Galois
splitting field of the torus. -/
theorem of_splitting_field [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : IntermediateField F K) [FiniteDimensional F E] [Normal F E]
    (hT : IsSplitTorus (baseChanged F E T)) : HasFiniteGaloisH1 F K T := by
  obtain ⟨n, r, hr, hcover⟩ := finite_level T E hT
  refine ⟨n, fun i σ => relativeRationalExtend F E K T (r i (σ.restrictNormal E)),
    fun i => inflate T E (r i) (hr i), fun c hc => ?_⟩
  obtain ⟨d, hd, a, ha⟩ := descent T E hT c hc
  obtain ⟨i, t, ht⟩ := hcover d hd
  refine ⟨i, relativeRationalExtend F E K T t * a, fun σ => ?_⟩
  rw [ha, ht, map_mul, map_mul, map_inv, relativeRationalExtend_rationalConjugate,
    mul_inv_rev, map_mul]
  simp only [mul_assoc]

end Descent
end TorusH1

/-- Finiteness of local Galois cohomology in degree one for every torus. -/
theorem localTorusH1Finiteness : LocalTorusH1FinitenessStatement.{u} := by
  intro F _ _ _ _ _ K _ _ _ T hT
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T hT
  obtain ⟨L, hL, hA, hfin, hgal, hs⟩ := torusFiniteGaloisSplitting F T hT
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let : IsGalois F K := IsAlgClosure.isGalois F K
  let f : L →ₐ[F] K := IsAlgClosed.lift
  let : Algebra L K := f.toRingHom.toAlgebra
  let : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let E := IntermediateField.normalClosure F L K
  exact TorusH1.of_splitting_field T E (hs.baseChange_fieldTower F L E T)

/-- Apply local finiteness to the given domain of any maximal torus embedding. -/
theorem IsMaximalTorus.hasFiniteGaloisH1 {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosure F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalTorus i) : HasFiniteGaloisH1 F K S.toGrp :=
  localTorusH1Finiteness F K S.toGrp hi.1

end Langlands.GroupScheme
