import Langlands.GroupScheme.CorepresentedSmooth

/-! # Smooth fixed subgroups of involutions on affine group schemes -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Corepresented

section Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- The ideal imposing equality with the action of an algebra endomorphism `θ`. -/
def fixedEndomorphismIdeal (θ : A →ₐ[R] A) : Ideal A :=
  Ideal.span (Set.range fun a => θ a - a)

/-- A map from the coordinate ring kills the fixed ideal exactly when it is fixed by
precomposition with the endomorphism. -/
theorem fixedEndomorphismIdeal_le_ker_iff {C : Type*} [CommRing C] [Algebra R C]
    (θ : A →ₐ[R] A) (f : A →ₐ[R] C) :
    fixedEndomorphismIdeal θ ≤ RingHom.ker f.toRingHom ↔ f.comp θ = f := by
  rw [fixedEndomorphismIdeal, Ideal.span_le]
  constructor
  · intro h
    ext a
    change f (θ a) = f a
    have ha : f (θ a - a) = 0 := h ⟨a, rfl⟩
    simpa only [map_sub, sub_eq_zero] using ha
  · rintro h _ ⟨a, rfl⟩
    change f (θ a - a) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun h a

/-- If two is invertible, averaging lifts along a square-zero extension proves formal
smoothness of the fixed quotient of a formally smooth algebra with involution. -/
theorem formallySmooth_fixedEndomorphismQuotient [Algebra.FormallySmooth R A]
    (θ : A →ₐ[R] A) (hθ : Function.Involutive θ) (h₂ : IsUnit (2 : R)) :
    Algebra.FormallySmooth R (A ⧸ fixedEndomorphismIdeal θ) := by
  let J := fixedEndomorphismIdeal θ
  let q := Ideal.Quotient.mkₐ R J
  have hq : q.comp θ = q := by
    apply (fixedEndomorphismIdeal_le_ker_iff θ q).mp
    change J ≤ RingHom.ker (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker]
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI f => ?_
  let qI := Ideal.Quotient.mkₐ R I
  obtain ⟨g₀, hg₀⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ (f.comp q)
  change qI.comp g₀ = f.comp q at hg₀
  have hred (a : A) : qI (g₀ (θ a)) = qI (g₀ a) := by
    change (qI.comp g₀) (θ a) = (qI.comp g₀) a
    rw [hg₀]
    change f ((q.comp θ) a) = f (q a)
    exact congrArg f (AlgHom.congr_fun hq a)
  have hdiff (a : A) : g₀ (θ a) - g₀ a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, map_sub, hred, sub_self]
  have hprod (a b : A) : (g₀ (θ a) - g₀ a) * (g₀ (θ b) - g₀ b) = 0 := by
    have h : (g₀ (θ a) - g₀ a) * (g₀ (θ b) - g₀ b) ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hdiff a) (hdiff b)
    simpa only [hI, Ideal.mem_bot] using h
  let two : Cˣ := Units.map (algebraMap R C).toMonoidHom h₂.unit
  have htwo : (two : C) = 2 := by
    change algebraMap R C (h₂.unit : R) = 2
    rw [h₂.unit_spec, map_ofNat]
  let half : C := ↑two⁻¹
  have hhalf : half + half = 1 := by
    rw [← mul_two, ← htwo, two.inv_mul]
  let g₁ : A →ₐ[R] C :=
    { toFun := fun a => half * (g₀ a + g₀ (θ a))
      map_one' := by simp only [map_one, mul_add, mul_one, hhalf]
      map_zero' := by simp only [map_zero, add_zero, mul_zero]
      map_add' := by
        intro a b
        simp only [map_add]
        ring
      map_mul' := by
        intro a b
        simp only [map_mul]
        linear_combination half ^ 2 * hprod a b -
          half * (g₀ a * g₀ b + g₀ (θ a) * g₀ (θ b)) * hhalf
      commutes' := by
        intro r
        rw [θ.commutes, g₀.commutes, mul_add, ← add_mul, hhalf, one_mul] }
  have hfixed : g₁.comp θ = g₁ := by
    ext a
    change half * (g₀ (θ a) + g₀ (θ (θ a))) = half * (g₀ a + g₀ (θ a))
    rw [hθ, add_comm]
  have hhalfI : qI half + qI half = 1 := by rw [← map_add, hhalf, map_one]
  have hg₁ : qI.comp g₁ = f.comp q := by
    ext a
    change qI (half * (g₀ a + g₀ (θ a))) = (f.comp q) a
    rw [map_mul, map_add, hred, mul_add, ← add_mul, hhalfI, one_mul, ← AlgHom.comp_apply, hg₀]
  let g := Ideal.Quotient.liftₐ J g₁ ((fixedEndomorphismIdeal_le_ker_iff θ g₁).mpr hfixed)
  have hg : g.comp q = g₁ := Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨g, ?_⟩
  apply Ideal.Quotient.algHom_ext R
  change (qI.comp g).comp q = f.comp q
  rw [AlgHom.comp_assoc, hg]
  exact hg₁

end Algebra

section GroupScheme

variable {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} {B : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat).CorepresentableBy B) (t : F ⟶ F)

/-- The algebra endomorphism corresponding to an endomorphism of a corepresented group functor. -/
def endomorphismCoordinateMap : B ⟶ B :=
  e.homEquiv.symm (t.app B (e.homEquiv (𝟙 B)))

/-- Precomposition by the coordinate map classifies the action on any test algebra. -/
theorem endomorphismCoordinateMap_comp {C : CommAlgCat.{u} R} (x : F.obj C) :
    endomorphismCoordinateMap e t ≫ e.homEquiv.symm x = e.homEquiv.symm (t.app C x) := by
  apply e.homEquiv.injective
  rw [e.homEquiv_comp, endomorphismCoordinateMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (t.naturality (e.homEquiv.symm x)) (e.homEquiv (𝟙 B))
  change t.app C (F.map (e.homEquiv.symm x) (e.homEquiv (𝟙 B))) =
    F.map (e.homEquiv.symm x) (t.app B (e.homEquiv (𝟙 B))) at h
  have hx : F.map (e.homEquiv.symm x) (e.homEquiv (𝟙 B)) = x := by
    have h := e.homEquiv_comp (e.homEquiv.symm x) (𝟙 B)
    rw [Category.id_comp, Equiv.apply_symm_apply] at h
    exact h.symm
  rw [hx] at h
  exact h.symm

/-- An involution on the points acts by an involution on coordinates. -/
theorem involutive_endomorphismCoordinateMap
    (ht : ∀ (C : CommAlgCat.{u} R) (x : F.obj C), t.app C (t.app C x) = x) :
    Function.Involutive (endomorphismCoordinateMap e t).hom := by
  intro b
  have h := endomorphismCoordinateMap_comp e t (t.app B (e.homEquiv (𝟙 B)))
  rw [ht, Equiv.symm_apply_apply] at h
  exact congrArg (fun f : B ⟶ B => f.hom b) h

/-- The subgroup fixed by the natural endomorphism on a test algebra. -/
def endomorphismFixedSubgroup (C : CommAlgCat.{u} R) : Subgroup (F.obj C) :=
  (t.app C).hom.eqLocus (MonoidHom.id (F.obj C))

/-- The coordinate fixed ideal cuts out the pointwise fixed subgroup on all test algebras. -/
theorem isCutOutBy_endomorphismFixedSubgroup :
    IsCutOutBy e (endomorphismFixedSubgroup t)
      (fixedEndomorphismIdeal (endomorphismCoordinateMap e t).hom) := by
  intro C x
  change t.app C x = x ↔
    fixedEndomorphismIdeal (endomorphismCoordinateMap e t).hom ≤
      RingHom.ker (e.homEquiv.symm x).hom.toRingHom
  rw [fixedEndomorphismIdeal_le_ker_iff, ← CommAlgCat.hom_comp,
    endomorphismCoordinateMap_comp]
  exact ⟨fun h => congrArg (fun y => (e.homEquiv.symm y).hom) h,
    fun h => e.homEquiv.symm.injective (CommAlgCat.hom_ext h)⟩

/-- The closed affine subgroup scheme fixed by the natural endomorphism. -/
abbrev endomorphismFixedGroupScheme : GroupScheme (Spec R) :=
  cutGroupScheme (isCutOutBy_endomorphismFixedSubgroup e t)

/-- The fixed subgroup of an involution on a smooth affine group is smooth over a
noetherian base in which two is invertible. -/
theorem smooth_endomorphismFixedGroupScheme [IsNoetherianRing R] [Algebra.Smooth R B]
    (h₂ : IsUnit (2 : R))
    (ht : ∀ (C : CommAlgCat.{u} R) (x : F.obj C), t.app C (t.app C x) = x) :
    Smooth (endomorphismFixedGroupScheme e t).X.hom := by
  let J := fixedEndomorphismIdeal (endomorphismCoordinateMap e t).hom
  let : Algebra.Smooth R (B ⧸ J) :=
    ⟨formallySmooth_fixedEndomorphismQuotient _ (involutive_endomorphismCoordinateMap e t ht) h₂,
      finitePresentation_quotient J⟩
  exact smooth_cutGroupScheme (isCutOutBy_endomorphismFixedSubgroup e t)

end GroupScheme

end Langlands.GroupScheme.Corepresented
