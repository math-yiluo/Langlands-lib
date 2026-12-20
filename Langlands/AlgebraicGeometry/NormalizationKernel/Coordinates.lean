import Langlands.AlgebraicGeometry.NormalizationKernel.Slice
import Langlands.GroupScheme.CorepresentedPoints
import Langlands.AlgebraicGeometry.FiniteTypeDomainDimension

/-! # An affine commutative group scheme for the quotient of finite algebra units -/

noncomputable section

universe u

open Module CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj ENat

namespace Langlands.AlgebraicGeometry.NormalizationKernel

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (i : A →ₐ[k] B) (R : Type u) [CommRing R] [Algebra k R]

/-- Units modulo the image of the smaller algebra's units. -/
abbrev Cosets := (R ⊗[k] B)ˣ ⧸ (Units.map (extend R i).toMonoidHom).range

variable {R} {S D : Type u} [CommRing S] [Algebra k S] [CommRing D] [Algebra k D]

abbrev coset : (R ⊗[k] B)ˣ →* Cosets i R :=
  QuotientGroup.mk' (Units.map (extend R i).toMonoidHom).range

lemma coset_eq {x y : (R ⊗[k] B)ˣ} : coset i x = coset i y ↔
    ∃ a : (R ⊗[k] A)ˣ, x.val * extend R i a.val = y.val := by
  rw [coset, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, congrArg Units.val h⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ⟨a, rfl⟩, Units.ext ha⟩

/-- Coefficient change for cosets. -/
def cosetMap (φ : R →ₐ[k] S) : Cosets i R →* Cosets i S :=
  QuotientGroup.map _ _ (Units.map (coeff B φ).toMonoidHom) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨Units.map (coeff A φ).toMonoidHom a,
      Units.ext (coeff_extend i φ a.val).symm⟩)

@[simp] lemma cosetMap_coset (φ : R →ₐ[k] S) (x : (R ⊗[k] B)ˣ) :
    cosetMap i φ (coset i x) = coset i (Units.map (coeff B φ).toMonoidHom x) := rfl

/-- The group-valued functor on coefficient algebras. -/
def cosetFunctor : CommAlgCat.{u} (CommRingCat.of k) ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (Cosets i R)
  map f := CommGrpCat.ofHom (cosetMap i f.hom)
  map_id R := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    apply congrArg (coset i (R := R))
    apply Units.ext
    change coeff B (AlgHom.id k R) x.val = x.val
    simp [coeff]
  map_comp {R S D} f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    apply congrArg (coset i (R := D))
    apply Units.ext
    exact AlgHom.congr_fun (Algebra.TensorProduct.map_comp g.hom f.hom
      (AlgHom.id k B) (AlgHom.id k B)) x.val

variable {i}

namespace Slice

variable (s : Slice i)

def linearPart : B →ₗ[k] LinearMap.ker s.proj :=
  (LinearMap.id - i.toLinearMap.comp s.proj).codRestrict _ (by
    intro x
    simp [LinearMap.mem_ker, s.retract])

@[simp] lemma linearPart_apply (b : B) : (s.linearPart b).val = b - i (s.proj b) := rfl

@[simp] lemma linearPart_ker (b : LinearMap.ker s.proj) : s.linearPart b.val = b := by
  apply Subtype.ext
  simp [LinearMap.mem_ker.mp b.property]

lemma change_split (x : R ⊗[k] B) :
    (LinearMap.ker s.proj).subtype.baseChange R (s.linearPart.baseChange R x) =
      x - extend R i (s.proj.baseChange R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [extend, TensorProduct.tmul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

variable [FiniteDimensional k B]

abbrev dimension := finrank k (LinearMap.ker s.proj)
abbrev poly := MvPolynomial (Fin s.dimension) k
abbrev basis := finBasis k (LinearMap.ker s.proj)

/-- A point of the affine space `1 + ker proj` in polynomial coordinates. -/
def vector (f : s.poly →ₐ[k] R) : R ⊗[k] B :=
  1 + ∑ j, f (MvPolynomial.X j) ⊗ₜ[k] (s.basis j).val

lemma proj_vector (f : s.poly →ₐ[k] R) : s.proj.baseChange R (s.vector f) = 1 := by
  simp [vector, map_sum, fun j => LinearMap.mem_ker.mp (s.basis j).property]

lemma vector_coeff (f : s.poly →ₐ[k] R) (φ : R →ₐ[k] S) :
    s.vector (φ.comp f) = coeff B φ (s.vector f) := by
  simp only [vector, map_add, map_one, map_sum]
  simp [coeff]

lemma vector_repr (f : s.poly →ₐ[k] R) (j : Fin s.dimension) :
    (s.basis.baseChange R).repr (s.linearPart.baseChange R (s.vector f - 1)) j =
      f (MvPolynomial.X j) := by
  simp [vector, map_sum, Basis.repr_self, Finsupp.single_apply]

lemma vector_injective : Function.Injective (s.vector (R := R)) := by
  intro f g h
  apply MvPolynomial.algHom_ext
  intro j
  rw [← vector_repr, ← vector_repr, h]

lemma vector_surjective (x : R ⊗[k] B) (hx : s.proj.baseChange R x = 1) :
    ∃ f : s.poly →ₐ[k] R, s.vector f = x := by
  let y := s.linearPart.baseChange R x
  let f : s.poly →ₐ[k] R := MvPolynomial.aeval (fun j => (s.basis.baseChange R).repr y j)
  have he : ∑ j, f (MvPolynomial.X j) ⊗ₜ[k] s.basis j = y := by
    apply (s.basis.baseChange R).repr.injective
    ext j
    simp [f, map_sum, Basis.repr_self, Finsupp.single_apply]
  have h := congrArg ((LinearMap.ker s.proj).subtype.baseChange R) he
  rw [show y = _ from rfl, change_split, hx, map_one] at h
  refine ⟨f, ?_⟩
  rw [map_sum] at h
  simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply] at h
  rw [vector, h, add_sub_cancel]

/-- Determinant of multiplication by the generic vector on the affine slice. -/
def equation : s.poly := Algebra.norm s.poly (s.vector (AlgHom.id k s.poly))

abbrev ring := Localization.Away s.equation

lemma vector_isUnit (f : s.poly →ₐ[k] R) : IsUnit (s.vector f) ↔ IsUnit (f s.equation) := by
  rw [equation, ← FiniteAlgebraUnits.norm_map (finBasis k B)]
  change IsUnit (s.vector f) ↔ IsUnit (Algebra.norm R
    (coeff B f (s.vector (AlgHom.id k s.poly))))
  rw [← vector_coeff, AlgHom.comp_id]
  exact (Algebra.lmul_isUnit_iff (R := R)).symm.trans (LinearMap.isUnit_iff_isUnit_det _)

lemma equation_ne_zero : s.equation ≠ 0 := by
  obtain ⟨f, hf⟩ := s.vector_surjective (1 : k ⊗[k] B) s.baseChange_one
  have hu := (s.vector_isUnit f).mp (hf.symm ▸ isUnit_one)
  intro h
  exact hu.ne_zero (by rw [h, map_zero])

abbrev restrict (f : s.ring →ₐ[k] R) := f.comp (IsScalarTower.toAlgHom k s.poly s.ring)

def unit (f : s.ring →ₐ[k] R) : (R ⊗[k] B)ˣ :=
  ((s.vector_isUnit (s.restrict f)).mpr
    ((IsLocalization.Away.algebraMap_isUnit s.equation).map f)).unit

lemma unit_val (f : s.ring →ₐ[k] R) : (s.unit f).val = s.vector (s.restrict f) := rfl

/-- The determinant-open affine space maps to unit cosets. -/
def point (f : s.ring →ₐ[k] R) : Cosets i R := coset i (s.unit f)

lemma point_comp (f : s.ring →ₐ[k] R) (φ : R →ₐ[k] S) :
    s.point (φ.comp f) = cosetMap i φ (s.point f) := by
  apply congrArg (coset i (R := S))
  exact Units.ext (s.vector_coeff (s.restrict f) φ)

variable [FiniteDimensional k A] [IsAlgClosed k]

theorem point_bijective : Function.Bijective (s.point (R := R)) := by
  constructor
  · intro f g h
    obtain ⟨a, ha⟩ := (coset_eq i).mp h
    have he : a = 1 := (s.solution (s.unit f)).unique (by
      rw [ha, unit_val, proj_vector]) (by simp [unit_val, proj_vector])
    rw [he, Units.val_one, map_one, mul_one] at ha
    apply IsLocalization.algHom_ext (Submonoid.powers s.equation)
    exact s.vector_injective ha
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨a, ha, -⟩ := s.solution x
    obtain ⟨f, hf⟩ := s.vector_surjective _ ha
    have hu := (s.vector_isUnit f).mp (by rw [hf]; exact x.isUnit.mul (a.isUnit.map _))
    let g : s.ring →ₐ[k] R := IsLocalization.Away.liftAlgHom s.equation hu
    have hg : s.restrict g = f := AlgHom.ext (fun t => IsLocalization.Away.lift_eq _ hu t)
    refine ⟨g, ((coset_eq i).mpr ⟨a, ?_⟩).symm⟩
    rw [unit_val, hg, hf]

abbrev algebra : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of (CommRingCat.of k) s.ring

def corepresentation : (cosetFunctor i ⋙ forget CommGrpCat).CorepresentableBy s.algebra where
  homEquiv :=
    { toFun := fun f => s.point f.hom
      invFun := fun x => CommAlgCat.ofHom ((Equiv.ofBijective _ s.point_bijective).symm x)
      left_inv := fun f => CommAlgCat.hom_ext ((Equiv.ofBijective _ s.point_bijective).left_inv f.hom)
      right_inv := (Equiv.ofBijective _ s.point_bijective).right_inv }
  homEquiv_comp g f := s.point_comp f.hom g.hom

/-- The quotient with its group law transported from unit cosets. -/
abbrev group : CommGroupScheme (Spec (CommRingCat.of k)) :=
  GroupScheme.Corepresented.commGroupScheme (cosetFunctor i) s.corepresentation

/-- The comparison on arbitrary schemes uses the algebra of global sections. -/
def points (T : Over (Spec (CommRingCat.of k))) : (T ⟶ s.group.X) ≃*
    Cosets i ((algΓ (CommRingCat.of k)).obj T).unop :=
  GroupScheme.Corepresented.pointsEquiv (cosetFunctor i ⋙ forget₂ CommGrpCat GrpCat)
    s.corepresentation T

theorem points_natural {T P : Over (Spec (CommRingCat.of k))} (f : T ⟶ P) (x : P ⟶ s.group.X) :
    s.points T (f ≫ x) = cosetMap i ((algΓ (CommRingCat.of k)).map f).unop.hom (s.points P x) :=
  GroupScheme.Corepresented.pointsEquiv_naturality (cosetFunctor i ⋙ forget₂ CommGrpCat GrpCat)
    s.corepresentation f x

theorem affine : IsAffineHom s.group.X.hom := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k s.ring)))
  exact isAffineHom_of_isAffine _

theorem finiteType : LocallyOfFiniteType s.group.X.hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k s.ring)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap k s.ring).FiniteType
  rw [RingHom.finiteType_algebraMap]
  exact Algebra.FiniteType.trans (S := s.poly) inferInstance inferInstance

theorem dim : topologicalKrullDim s.group.X.left = (s.dimension : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum s.ring) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    SchemeFiberGeometry.ringKrullDim_away_eq_of_finiteType_domain k s.poly _ s.equation_ne_zero]
  change ringKrullDim (MvPolynomial (Fin s.dimension) k) = _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

omit [IsAlgClosed k] [FiniteDimensional k A] in
theorem dimension_add : s.dimension + finrank k A = finrank k B := by
  have h := LinearMap.finrank_range_add_finrank_ker s.proj
  rw [LinearMap.range_eq_top.mpr (fun a => ⟨i a, s.retract a⟩), finrank_top, add_comm] at h
  exact h

end Slice

end Langlands.AlgebraicGeometry.NormalizationKernel
