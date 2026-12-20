import Langlands.AlgebraicGeometry.NormalizationKernel.Complement
import Langlands.AlgebraicGeometry.Units.FiniteAlgebraAffine
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Unit representatives after arbitrary scalar extension -/

noncomputable section

universe u

open Module Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.NormalizationKernel

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A retraction whose level at one singles out representatives of unit cosets. -/
structure Slice (i : A →ₐ[k] B) where
  proj : B →ₗ[k] A
  retract : ∀ a, proj (i a) = a
  transverse : ∀ u : Bˣ, ∀ a, proj (u.val * i a) = 0 → a = 0
  regular : ∀ u : Bˣ, ∀ a, proj (u.val * i a) = 1 → IsUnit a

theorem exists_slice [IsAlgClosed k] [FiniteDimensional k B] (i : A →ₐ[k] B)
    (hi : Function.Injective i) : Nonempty (Slice i) := by
  obtain ⟨C, hc, ht, hr⟩ := exists_transverse_complement i hi
  let e := (LinearEquiv.ofInjective i.toLinearMap hi).symm
  let p := e.toLinearMap.comp ((LinearMap.range i.toLinearMap).projectionOnto C hc)
  have hp (a : A) : p (i a) = a := by
    rw [show p = _ from rfl, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hc
      (show i a ∈ LinearMap.range i.toLinearMap from ⟨a, rfl⟩)]
    exact (LinearEquiv.ofInjective i.toLinearMap hi).symm_apply_apply a
  have hk (b : B) (hb : p b = 0) : b ∈ C := by
    rw [← Submodule.ker_projectionOnto hc, LinearMap.mem_ker]
    exact e.injective (hb.trans (map_zero e).symm)
  refine ⟨p, hp, fun u a h => ht u a (hk _ h), fun u a h => hr u a (hk _ ?_)⟩
  have h1 := hp 1
  rw [map_one] at h1
  rw [map_sub, h, h1, sub_self]

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The algebra map after extension of scalars. -/
abbrev extend (i : A →ₐ[k] B) : R ⊗[k] A →ₐ[R] R ⊗[k] B :=
  Algebra.TensorProduct.map (AlgHom.id R R) i

variable {R} {S : Type u} [CommRing S] [Algebra k S]

/-- Change the parameter algebra in a tensor product. -/
abbrev coeff (A : Type u) [CommRing A] [Algebra k A] (φ : R →ₐ[k] S) :=
  Algebra.TensorProduct.map φ (AlgHom.id k A)

lemma coeff_extend (i : A →ₐ[k] B) (φ : R →ₐ[k] S) (a : R ⊗[k] A) :
    coeff B φ (extend R i a) = extend S i (coeff A φ a) := by
  induction a using TensorProduct.inductionOn with
  | tmul => simp [coeff, extend]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma coeff_baseChange (p : B →ₗ[k] A) (φ : R →ₐ[k] S) (b : R ⊗[k] B) :
    coeff A φ (p.baseChange R b) = p.baseChange S (coeff B φ b) := by
  induction b using TensorProduct.inductionOn with
  | tmul => simp [coeff]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace Slice

variable {i : A →ₐ[k] B} (s : Slice i)

@[simp] theorem proj_one : s.proj 1 = 1 := by simpa using s.retract 1

@[simp] theorem baseChange_retract (a : R ⊗[k] A) :
    s.proj.baseChange R (extend R i a) = a := by
  induction a using TensorProduct.inductionOn with
  | tmul => simp [extend, s.retract]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem baseChange_one : s.proj.baseChange R 1 = 1 := by
  simpa only [map_one] using s.baseChange_retract (1 : R ⊗[k] A)

/-- Solve the slice equation by projecting multiplication by a unit back to the subalgebra. -/
def operator (x : R ⊗[k] B) : Module.End R (R ⊗[k] A) :=
  (s.proj.baseChange R).comp ((Algebra.lmul R _ x).comp (extend R i).toLinearMap)

lemma operator_apply (x : R ⊗[k] B) (a : R ⊗[k] A) :
    s.operator x a = s.proj.baseChange R (x * extend R i a) := rfl

lemma coeff_operator (φ : R →ₐ[k] S) (x : R ⊗[k] B) (a : R ⊗[k] A) :
    coeff A φ (s.operator x a) = s.operator (coeff B φ x) (coeff A φ a) := by
  rw [operator_apply, operator_apply, coeff_baseChange, map_mul, coeff_extend]

lemma lid_operator (x : k ⊗[k] B) (a : k ⊗[k] A) :
    Algebra.TensorProduct.lid k A (s.operator x a) =
      s.proj (Algebra.TensorProduct.lid k B x * i (Algebra.TensorProduct.lid k A a)) := by
  have h1 (b : k ⊗[k] B) : Algebra.TensorProduct.lid k A (s.proj.baseChange k b) =
      s.proj (Algebra.TensorProduct.lid k B b) := by
    induction b using TensorProduct.inductionOn with
    | tmul => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : Algebra.TensorProduct.lid k B (extend k i a) = i (Algebra.TensorProduct.lid k A a) := by
    induction a using TensorProduct.inductionOn with
    | tmul => simp [extend]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [operator_apply, h1, map_mul, h2]

variable [FiniteDimensional k A]

lemma det_map (φ : R →ₐ[k] S) (x : R ⊗[k] B) :
    LinearMap.det (s.operator (coeff B φ x)) = φ (LinearMap.det (s.operator x)) := by
  let b := finBasis k A
  rw [← LinearMap.det_toMatrix (b.baseChange S), ← LinearMap.det_toMatrix (b.baseChange R),
    AlgHom.map_det]
  congr 1
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    ext l j
    simp [LinearMap.toMatrix_apply, operator_apply, coeff, extend,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
  | add x y hx hy =>
    have hadd {D : Type u} [CommRing D] [Algebra k D] (x y : D ⊗[k] B) :
        s.operator (x + y) = s.operator x + s.operator y := by
      apply LinearMap.ext
      intro a
      simp only [operator_apply, add_mul, map_add, LinearMap.add_apply]
    simp only [map_add, hadd, hx, hy]

private lemma det_ground (x : (k ⊗[k] B)ˣ) : IsUnit (LinearMap.det (s.operator x.val)) := by
  apply (LinearMap.isUnit_iff_isUnit_det _).mp
  rw [LinearMap.isUnit_iff_ker_eq_bot]
  refine eq_bot_iff.mpr fun a ha => ?_
  have h := congrArg (Algebra.TensorProduct.lid k A) (LinearMap.mem_ker.mp ha)
  rw [lid_operator, map_zero] at h
  apply (Algebra.TensorProduct.lid k A).injective
  rw [map_zero]
  exact s.transverse (Units.map (Algebra.TensorProduct.lid k B).toAlgHom.toMonoidHom x) _ h

variable [IsAlgClosed k]

private lemma unit_of_points [Algebra.FiniteType k R] {x : R} (h : ∀ φ : R →ₐ[k] k, IsUnit (φ x)) :
    IsUnit x := by
  by_contra hx
  obtain ⟨m, hm, hl⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hx)
  obtain ⟨φ, hφ⟩ := StabilizerImageDichotomy.exists_algHom_of_isMaximal (k := k) m
  exact (h φ).ne_zero ((hφ x).mpr (hl (Ideal.subset_span (Set.mem_singleton _))))

set_option maxHeartbeats 600000 in
private theorem finite_type_solution [Algebra.FiniteType k R] (x : (R ⊗[k] B)ˣ) :
    IsUnit (LinearMap.det (s.operator x.val)) ∧ ∃ a : (R ⊗[k] A)ˣ, s.operator x.val a.val = 1 := by
  have hd : IsUnit (LinearMap.det (s.operator x.val)) := by
    apply unit_of_points (k := k)
    intro φ
    rw [← det_map]
    exact s.det_ground (Units.map (coeff B φ).toMonoidHom x)
  refine ⟨hd, ?_⟩
  obtain ⟨a, ha⟩ := ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr hd)).surjective 1
  suffices hu : IsUnit a from ⟨hu.unit, ha⟩
  apply (Algebra.lmul_isUnit_iff (R := R)).mp
  apply (LinearMap.isUnit_iff_isUnit_det _).mpr
  change IsUnit (Algebra.norm R a)
  apply unit_of_points (k := k)
  intro φ
  rw [← FiniteAlgebraUnits.norm_map (finBasis k A)]
  have he := congrArg (Algebra.TensorProduct.lid k A) (congrArg (coeff A φ) ha)
  rw [coeff_operator, lid_operator, map_one, map_one] at he
  have hu := s.regular (Units.map (Algebra.TensorProduct.lid k B).toAlgHom.toMonoidHom (Units.map (coeff B φ).toMonoidHom x)) _ he
  have hu' : IsUnit (coeff A φ a) := by
    simpa using hu.map (Algebra.TensorProduct.lid k A).symm
  exact (LinearMap.isUnit_iff_isUnit_det _).mp ((Algebra.lmul_isUnit_iff (R := k)).mpr hu')

open FiniteAlgebraUnits

/-- Every unit has a unique multiplier from the smaller algebra taking it into the slice,
over every parameter algebra including nonreduced algebras. -/
theorem solution [FiniteDimensional k B] (x : (R ⊗[k] B)ˣ) :
    ∃! a : (R ⊗[k] A)ˣ, s.proj.baseChange R (x.val * extend R i a.val) = 1 := by
  let b := finBasis k B
  have : Algebra.FiniteType k (candidateRing b) :=
    Algebra.FiniteType.trans (S := coordinateRing k (finrank k B)) inferInstance inferInstance
  obtain ⟨hd, a, ha⟩ := s.finite_type_solution (algebraicUniversalUnit b)
  let φ := unitCoefficientMap b x
  have hx : coeff B φ (algebraicUniversalUnit b).val = x.val :=
    congrArg Units.val (algebraicPoint_unitCoefficientMap b x)
  have hs := congrArg (coeff A φ) ha
  rw [coeff_operator, hx, map_one] at hs
  have hd' := hd.map φ
  rw [← det_map, hx] at hd'
  have hinj := ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hd')).injective
  refine ⟨Units.map (coeff A φ).toMonoidHom a, hs, fun c hc => ?_⟩
  exact Units.ext (hinj (hc.trans hs.symm))

end Slice

end Langlands.AlgebraicGeometry.NormalizationKernel
