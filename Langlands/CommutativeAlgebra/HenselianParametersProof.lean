import Langlands.CommutativeAlgebra.HenselianParameters
import Langlands.AlgebraicGeometry.SmoothAlgebraDifferentialSliceProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Coordinates on a smooth Henselian residue fibre -/

noncomputable section

namespace Langlands.CommutativeAlgebra

universe u

open IsLocalRing KaehlerDifferential TensorProduct

namespace HenselianParameters

/-- For a finite projective module over a local ring, generation can be tested
on linear forms with values in the ring itself. -/
private theorem span_of_detect {T M : Type u} [CommRing T] [IsLocalRing T]
    [AddCommGroup M] [Module T M] [Module.Finite T M] [Module.Projective T M]
    {ι : Type u} (v : ι → M)
    (h : ∀ l : M →ₗ[T] T, (∀ i, l (v i) ∈ maximalIdeal T) → ∀ m, l m ∈ maximalIdeal T) :
    Submodule.span T (Set.range v) = ⊤ := by
  let k := ResidueField T
  let j := TensorProduct.mk T k M 1
  let N := Submodule.span k (Set.range (j ∘ v))
  apply IsLocalRing.map_tensorProduct_mk_eq_top.mp
  rw [Submodule.map_span, ← Submodule.restrictScalars_span T (ResidueField T)
    residue_surjective, Submodule.restrictScalars_eq_top_iff, ← Set.range_comp]
  refine eq_top_iff.mpr fun w _ ↦ ?_
  by_contra hw
  obtain ⟨φ, hφ, hN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := N) (x := w) hw inferInstance
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Algebra.linearMap T k)
    ((φ.restrictScalars T).comp j) residue_surjective
  have hl' (a : M) : residue T (l a) = φ (j a) := DFunLike.congr_fun hl a
  have hm : ∀ a, l a ∈ maximalIdeal T := h l fun i ↦ by
    rw [← residue_eq_zero_iff, hl']
    have hmem : φ (j (v i)) ∈ N.map φ := Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [hN, Submodule.mem_bot] at hmem
  obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective T M k residue_surjective w
  exact hφ ((hl' a).symm.trans ((residue_eq_zero_iff _).mpr (hm a)))

section

variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]

omit [IsLocalRing R] in
private theorem section_surjective (x : A →ₐ[R] R) : Function.Surjective x :=
  fun r ↦ ⟨algebraMap R A r, x.commutes r⟩

/-- Apply integral tangent detection to linear forms on the differentials of
the localization, evaluated along the extended section. -/
private theorem span_local {T : Type u} [CommRing T] [IsLocalRing T]
    [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    [Module.Finite T Ω[T⁄R]] [Module.Projective T Ω[T⁄R]]
    (U : Submonoid A) [IsLocalization U T]
    (x : A →ₐ[R] R) (y : T →ₐ[R] R) (hy : ∀ a, y (algebraMap A T a) = x a)
    (S : Set A) (hS : ∀ t : A →ₐ[R] DualNumber R, (∀ a, (t a).fst = x a) →
      (∀ a ∈ S, (t a).snd ∈ maximalIdeal R) → ∀ a, (t a).snd ∈ maximalIdeal R) :
    Submodule.span T (Set.range fun a : S ↦ D R T (algebraMap A T a.val)) = ⊤ := by
  apply span_of_detect
  intro l hl
  let d (a : A) := y (l (D R T (algebraMap A T a)))
  have hd : ∀ a b : A, d (a * b) = x a * d b + d a * x b := by
    intro a b
    simp only [d, map_mul, Derivation.leibniz, map_add, map_smul, smul_eq_mul, hy]
    rw [mul_comm (x b)]
  let t : A →ₐ[R] DualNumber R :=
    { toFun := fun a ↦ ⟨x a, d a⟩
      map_zero' := TrivSqZeroExt.ext (map_zero x) (show d 0 = 0 by simp [d])
      map_one' := TrivSqZeroExt.ext (map_one x) (show d 1 = 0 by simp [d])
      map_add' := fun a b ↦ TrivSqZeroExt.ext (map_add x a b)
        (show d (a + b) = d a + d b by simp [d])
      map_mul' := fun a b ↦ TrivSqZeroExt.ext (map_mul x a b) (hd a b)
      commutes' := fun r ↦ TrivSqZeroExt.ext (x.commutes r)
        (show d (algebraMap R A r) = 0 by simp [d, ← IsScalarTower.algebraMap_apply]) }
  have : IsLocalHom y.toRingHom := IsLocalHom.of_surjective _ (section_surjective y)
  have h : ∀ a, d a ∈ maximalIdeal R := hS t (fun _ ↦ rfl) fun a ha ↦
    fun hu ↦ hl ⟨a, ha⟩ (isUnit_of_map_unit y.toRingHom _ hu)
  suffices (⊤ : Submodule T Ω[T⁄R]) ≤ Submodule.comap l (maximalIdeal T) from
    fun m ↦ this (Submodule.mem_top (x := m))
  rw [← span_range_map_derivation_of_isLocalization R A T U]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  rw [Function.comp_apply, map_D]
  change l (D R T (algebraMap A T a)) ∈ maximalIdeal T
  exact fun hu ↦ h a (IsUnit.map y hu)

/-- Choose functions in the prescribed set whose differentials are a basis
on a principal open containing the closed point of the section. -/
private theorem choose_basis [Algebra.Smooth R A] (x : A →ₐ[R] R) (S : Set A)
    (hS : ∀ t : A →ₐ[R] DualNumber R, (∀ a, (t a).fst = x a) →
      (∀ a ∈ S, (t a).snd ∈ maximalIdeal R) → ∀ a, (t a).snd ∈ maximalIdeal R) :
    ∃ (n : ℕ) (f : Fin n → A), (∀ i, f i ∈ S) ∧ ∃ g : A, IsUnit (x g) ∧
      ∃ b : Module.Basis (Fin n) (Localization.Away g) Ω[Localization.Away g⁄R],
        ∀ i, b i = D R (Localization.Away g) (algebraMap A (Localization.Away g) (f i)) := by
  let q := (maximalIdeal R).comap x.toRingHom
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let T := Localization.AtPrime q
  have hu : ∀ a : q.primeCompl, IsUnit (x a) := fun a ↦ notMem_maximalIdeal.mp a.2
  let y : T →ₐ[R] R := IsLocalization.liftAlgHom hu
  have hy (a : A) : y (algebraMap A T a) = x a := IsLocalization.lift_eq hu a
  obtain ⟨ι, j, b, hb⟩ := Module.exists_basis_of_span_of_flat _
    (span_local q.primeCompl x y hy S hS)
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let f := fun i ↦ (j (e.symm i)).val
  obtain ⟨g, hg, b', hb'⟩ := AlgebraicGeometry.exists_notMem_basis_kaehlerDifferential
    q f (b.reindex e) (fun i ↦ (Module.Basis.reindex_apply b e i).trans (hb _))
  exact ⟨_, f, fun i ↦ (j (e.symm i)).property, g, notMem_maximalIdeal.mp hg, b', hb'⟩

section FirstOrder

variable {n : ℕ}

omit [IsLocalRing R] in
/-- In a square-zero thickening of the base, subtracting the scalar part is
a derivation. Evaluate it on the differential basis. -/
private theorem expansion {T B : Type u} [CommRing T] [Algebra R T] [CommRing B] [Algebra R B]
    (y : T →ₐ[R] B) (ε : B →ₐ[R] R) (he : RingHom.ker ε.toRingHom ^ 2 = ⊥)
    (f : Fin n → T) (b : Module.Basis (Fin n) T Ω[T⁄R]) (hb : ∀ i, b i = D R T (f i))
    (t : T) : ∃ l : Fin n → R, y t - algebraMap R B (ε (y t)) =
      ∑ i, algebraMap R B (l i) * (y (f i) - algebraMap R B (ε (y (f i)))) := by
  let ψ := (Algebra.ofId R B).comp (ε.comp y)
  let : Algebra T B := ψ.toAlgebra
  have : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have hker (z : T) : y z - ψ z ∈ RingHom.ker ε.toRingHom := by
    change ε (y z - algebraMap R B (ε (y z))) = 0
    rw [map_sub, ε.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  let δ : Derivation R T B :=
    { (y.toLinearMap - ψ.toLinearMap) with
      map_one_eq_zero' := by change y 1 - ψ 1 = 0; rw [map_one, map_one, sub_self]
      leibniz' := by
        intro a c
        have hz : (y a - ψ a) * (y c - ψ c) = 0 := by
          rw [← Ideal.mem_bot, ← he, sq]
          exact Ideal.mul_mem_mul (hker a) (hker c)
        change y (a * c) - ψ (a * c) = a • (y c - ψ c) + c • (y a - ψ a)
        rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
        change _ = ψ a * _ + ψ c * _
        linear_combination hz }
  refine ⟨fun i ↦ ε (y (b.repr (D R T t) i)), ?_⟩
  have H := congrArg δ.liftKaehlerDifferential (b.sum_repr (D R T t))
  simp only [map_sum, map_smul, hb, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.smul_def] at H
  exact H.symm

omit [IsLocalRing R] in
private theorem first_order (x : A →ₐ[R] R) (g : A) (hg : IsUnit (x g)) (f : Fin n → A)
    (b : Module.Basis (Fin n) (Localization.Away g) Ω[Localization.Away g⁄R])
    (hb : ∀ i, b i = D R (Localization.Away g) (algebraMap A (Localization.Away g) (f i)))
    (a : A) : ∃ l : Fin n → R, a - algebraMap R A (x a) -
      ∑ i, algebraMap R A (l i) * (f i - algebraMap R A (x (f i))) ∈
        RingHom.ker x.toRingHom ^ 2 := by
  let I := RingHom.ker x.toRingHom
  let B := A ⧸ I ^ 2
  let π := Ideal.Quotient.mkₐ R (I ^ 2)
  have hu : IsUnit (π g) := by
    apply (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I two_ne_zero).mpr
    have he : Ideal.Quotient.mk I g = Ideal.Quotient.mk I (algebraMap R A (x g)) := by
      apply Ideal.Quotient.eq.mpr
      change x (g - algebraMap R A (x g)) = 0
      simp
    rw [he]
    exact (hg.map _).map _
  let T := Localization.Away g
  let y : T →ₐ[R] B := IsLocalization.Away.liftAlgHom g hu
  have hy (z : A) : y (algebraMap A T z) = π z := IsLocalization.Away.lift_eq g hu z
  have he : RingHom.ker x.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [x.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨l, hl⟩ := expansion y x.kerSquareLift he (fun i ↦ algebraMap A T (f i)) b hb
    (algebraMap A T a)
  have hx (z : A) : x.kerSquareLift (π z) = x z := rfl
  simp only [hy, hx] at hl
  refine ⟨l, Ideal.Quotient.eq.mp ?_⟩
  change π (a - algebraMap R A (x a)) = π (∑ i, algebraMap R A (l i) *
    (f i - algebraMap R A (x (f i))))
  simp only [map_sub, map_sum, map_mul, π.commutes]
  exact hl

end FirstOrder

/-- Agreement on the selected functions forces all section differences into
the maximal ideal times the finitely generated ideal of differences. -/
private theorem unique_section [Algebra.FinitePresentation R A] {n : ℕ}
    (x y z : A →ₐ[R] R) (hy : ∀ a, y a - x a ∈ maximalIdeal R)
    (hz : ∀ a, z a - x a ∈ maximalIdeal R) (f : Fin n → A)
    (hf : ∀ i, y (f i) = z (f i))
    (hlin : ∀ a, ∃ l : Fin n → R, a - algebraMap R A (x a) -
      ∑ i, algebraMap R A (l i) * (f i - algebraMap R A (x (f i))) ∈
        RingHom.ker x.toRingHom ^ 2) : y = z := by
  let J := (RingHom.ker z.toRingHom).map y.toRingHom
  have hfg : J.FG := (Algebra.FinitePresentation.ker_fG_of_surjective z
    (section_surjective z)).map y.toRingHom
  have hdiff (a : A) : y a - z a ∈ J := by
    apply (Ideal.mem_map_iff_of_surjective y.toRingHom (section_surjective y)).mpr
    refine ⟨a - algebraMap R A (z a), ?_, ?_⟩
    · change z (a - algebraMap R A (z a)) = 0
      simp
    · change y (a - algebraMap R A (z a)) = _
      simp
  have hsq (a : A) (ha : a ∈ RingHom.ker x.toRingHom ^ 2) :
      y a - z a ∈ maximalIdeal R * J := by
    rw [sq, ← smul_eq_mul] at ha
    refine Submodule.smul_induction_on (p := fun w ↦ y w - z w ∈ maximalIdeal R * J) ha ?_ ?_
    · intro u hu v hv
      have hu' : y u ∈ maximalIdeal R := by simpa [show x u = 0 from hu] using hy u
      have hv' : z v ∈ maximalIdeal R := by simpa [show x v = 0 from hv] using hz v
      rw [smul_eq_mul, map_mul, map_mul, show y u * y v - z u * z v =
        y u * (y v - z v) + z v * (y u - z u) by ring]
      exact add_mem (Ideal.mul_mem_mul hu' (hdiff v)) (Ideal.mul_mem_mul hv' (hdiff u))
    · intro u v hu hv
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hu hv
  have hsmall (a : A) : y a - z a ∈ maximalIdeal R * J := by
    obtain ⟨l, hl⟩ := hlin a
    have h := hsq _ hl
    simp only [map_sub, map_sum, map_mul, y.commutes, z.commutes, hf, sub_sub_sub_cancel_right] at h
    exact h
  have hJ : J = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ hfg _
      (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    intro r hr
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective y.toRingHom
      (section_surjective y)).mp hr
    have h := hsmall a
    rw [show z a = 0 from ha, sub_zero] at h
    exact h
  ext a
  have h := hdiff a
  rwa [hJ, Ideal.mem_bot, sub_eq_zero] at h

end

variable {R A : Type u} [CommRing R] [HenselianLocalRing R] [CommRing A] [Algebra R A]

/-- Imposing the desired coordinates cuts out an étale algebra. Its given
residue point lifts over the Henselian base. -/
private theorem realize_tuple [Algebra.Smooth R A] {n : ℕ} (x : A →ₐ[R] R)
    (g : A) (hg : IsUnit (x g)) (f : Fin n → A)
    (b : Module.Basis (Fin n) (Localization.Away g) Ω[Localization.Away g⁄R])
    (hb : ∀ i, b i = D R (Localization.Away g) (algebraMap A (Localization.Away g) (f i)))
    (v : Fin n → R) (hv : ∀ i, v i - x (f i) ∈ maximalIdeal R) :
    ∃ y : A →ₐ[R] R, (∀ a, y a - x a ∈ maximalIdeal R) ∧ (fun i ↦ y (f i)) = v := by
  let T := Localization.Away g
  let ι := IsScalarTower.toAlgHom R A T
  let p : Fin n → T := fun i ↦ ι (f i) - algebraMap R T (v i)
  let I := Ideal.span (Set.range p)
  have : Algebra.Smooth A T := Algebra.Smooth.of_isLocalization_Away g
  have : Algebra.Smooth R T := Algebra.Smooth.comp R A T
  have : Algebra.Etale R (T ⧸ I) :=
    AlgebraicGeometry.etale_quotient_span_of_basis_kaehlerDifferential p b (by
      intro i
      rw [hb]
      simp [p, ι, T])
  let e : T →ₐ[R] R := IsLocalization.Away.liftAlgHom g hg
  have he (a : A) : e (ι a) = x a := IsLocalization.Away.lift_eq g hg a
  let ρ := (Algebra.ofId R (ResidueField R)).comp e
  have hI : I ≤ RingHom.ker ρ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change residue R (e (ι (f i) - algebraMap R T (v i))) = 0
    rw [map_sub, he, e.commutes, Algebra.algebraMap_self, RingHom.id_apply, residue_eq_zero_iff]
    simpa only [neg_sub] using (maximalIdeal R).neg_mem (hv i)
  obtain ⟨σ, hσ⟩ := HenselianSections.exists_lift_of_etale residue_surjective
    (Ideal.Quotient.liftₐ I ρ hI)
  let y := σ.comp (Ideal.Quotient.mkₐ R I)
  refine ⟨y.comp ι, fun a ↦ ?_, funext fun i ↦ ?_⟩
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← he a]
    exact AlgHom.congr_fun hσ (Ideal.Quotient.mk I (ι a))
  · have h : y (p i) = 0 := by
      change σ (Ideal.Quotient.mk I (p i)) = 0
      have hm : p i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
    simpa [p, sub_eq_zero] using h

end HenselianParameters

open HenselianParameters

/-- Select parameters giving a bijection on the residue fibre and generating
the conormal module at the section. -/
theorem henselianParameters : HenselianParametersStatement.{u} := by
  intro R A _ _ _ _ _ x S hS
  obtain ⟨n, f, hf, g, hg, b, hb⟩ := choose_basis x S hS
  have hlin := first_order x g hg f b hb
  refine ⟨n, f, hf, ⟨fun y hy i ↦ hy (f i), ?_, ?_⟩, hlin⟩
  · intro y hy z hz he
    exact unique_section x y z hy hz f (congrFun he) hlin
  · intro v hv
    exact realize_tuple x g hg f b hb v hv

end Langlands.CommutativeAlgebra
