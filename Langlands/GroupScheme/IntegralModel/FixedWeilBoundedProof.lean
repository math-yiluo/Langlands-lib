import Langlands.GroupScheme.IntegralModel.FixedWeilBounded
import Langlands.GroupScheme.IntegralModel.GenericCoordinateDenominator
import Langlands.LocalField.TameLaurentPi
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Etale.Field

/-! # Integral points and component valuations of a fixed Weil model

The comparison uses the prescribed generic isomorphism of the integral model
and naturality of the given isomorphism on affine tests.
-/

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj WithZero

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison

namespace FixedWeilBounds

section Components
open Stacks.DiscreteValuationRing.Ramification
variable (R F : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- The maximal ideal valuation of the integral closure detects its units,
without any restriction on the ramification index. -/
private theorem field_valuation (L : Type u) [Field L] [Algebra F L] [Algebra R L]
    [IsScalarTower R F L] [Module.Finite F L] :
    ∃ v : Lˣ →* Multiplicative ℤ, ∀ z : Lˣ,
      v z = 1 ↔ IsIntegral R z.val ∧ IsIntegral R (z⁻¹).val := by
  let := isDiscreteValuationRing_integralClosure R F L
  let := isFractionRing_integralClosure R F L
  let m := IsDiscreteValuationRing.maximalIdeal (integralClosure R L)
  let w := m.valuation L
  let v := WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map w.toMonoidWithZeroHom.toMonoidHom)
  have h (x : L) : w x ≤ 1 ↔ IsIntegral R x := by
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx
      exact y.property
    · intro hx
      exact m.valuation_le_one (⟨x, hx⟩ : integralClosure R L)
  refine ⟨v, fun z => ?_⟩
  have hv : v z = 1 ↔ w z.val = 1 := by
    rw [← WithZero.coe_inj, WithZero.coe_one]
    exact iff_of_eq (congrArg (· = (1 : ℤᵐ⁰)) (WithZero.coe_unitsWithZeroEquiv_eq_units_val
      (Units.map w.toMonoidWithZeroHom.toMonoidHom z)))
  rw [hv, ← h, ← h, Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀]
  · exact le_antisymm_iff
  · exact zero_lt_iff.mpr ((map_ne_zero w).mpr z.ne_zero)

/-- Swap the tensor factors to decompose the generic fibre, then test
integrality of both the element and its inverse in every field factor. -/
private theorem component_valuation (B : Type u) [CommRing B] [Algebra R B]
    [Algebra.Etale F (F ⊗[R] B)] :
    ∃ (I : Type u) (_ : Finite I) (v : (B ⊗[R] F)ˣ →* (I → Multiplicative ℤ)),
      ∀ z, v z = 1 ↔ IsIntegral R z.val ∧ IsIntegral R (z⁻¹).val := by
  obtain ⟨I, hI, L, hL, hA, e, he⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (F ⊗[R] B)).mp inferInstance
  let : ∀ i, Algebra R (L i) := fun i => Algebra.compHom (L i) (algebraMap R F)
  have : ∀ i, IsScalarTower R F (L i) := fun i => IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ i, Module.Finite F (L i) := fun i => (he i).1
  let t := (Algebra.TensorProduct.comm R B F).trans (e.restrictScalars R)
  let p (i : I) := (Pi.evalAlgHom R L i).comp t.toAlgHom
  have h (x : B ⊗[R] F) : (∀ i, IsIntegral R (p i x)) ↔ IsIntegral R x := by
    refine ⟨fun hx => ?_, fun hx i => hx.map (p i)⟩
    obtain ⟨φ, hφ⟩ := Langlands.LocalField.TameLaurent.integralClosurePi R L
    obtain ⟨y, hy⟩ := φ.surjective (fun i => ⟨p i x, hx i⟩)
    have hy' : y.val = t x := by
      funext i
      rw [← hφ, hy]
      rfl
    have ht : IsIntegral R (t x) := hy' ▸ y.property
    simpa only [AlgEquiv.symm_apply_apply] using ht.map t.symm
  choose v hv using fun i => field_valuation R F (L i)
  let f (i : I) := Units.map (p i).toMonoidHom
  refine ⟨I, hI, MonoidHom.pi (fun i => (v i).comp (f i)), fun z => ?_⟩
  rw [funext_iff, ← h, ← h, ← forall_and]
  apply forall_congr'
  intro i
  change v i (f i z) = 1 ↔ _
  rw [hv, ← map_inv]
  rfl

end Components

/-- Take coordinates in a basis of the image to obtain a surjection with the same kernel. -/
private theorem free_image {G I : Type u} [Group G] [Finite I]
    (f : G →* (I → Multiplicative ℤ)) :
    ∃ (n : ℕ) (v : G →* (Fin n → Multiplicative ℤ)), Function.Surjective v ∧ v.ker = f.ker := by
  let e := MulEquiv.piMultiplicative (fun _ : I => ℤ)
  let g := e.symm.toMonoidHom.comp f
  let S : Submodule ℤ (I → ℤ) := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup' g.range)
  let b := Module.finBasis ℤ S
  let d : g.range ≃* (Fin (Module.finrank ℤ S) → Multiplicative ℤ) :=
    (AddEquiv.toMultiplicative b.equivFun.toAddEquiv).trans (MulEquiv.piMultiplicative _)
  refine ⟨_, d.toMonoidHom.comp g.rangeRestrict, d.surjective.comp g.rangeRestrict_surjective, ?_⟩
  ext a
  change d (g.rangeRestrict a) = 1 ↔ f a = 1
  rw [← map_one d, d.injective.eq_iff, Subtype.ext_iff]
  change e.symm (f a) = 1 ↔ _
  rw [← map_one e.symm, e.symm.injective.eq_iff]

section Lift
open FixedWeil
variable (R B F : Type u) [CommRing R] [CommRing B] [CommRing F] [Algebra R B]
  [Algebra R F]

private abbrev testMap : CommAlgCat.of R R ⟶ CommAlgCat.of R F :=
  CommAlgCat.ofHom (Algebra.ofId R F)

private abbrev unitMap : (B ⊗[R] R)ˣ →* (B ⊗[R] F)ˣ :=
  Units.map ((AffineWeil.tensorFunctor R B).map (testMap R F)).hom.toMonoidHom

private theorem unitMap_val (z : (B ⊗[R] R)ˣ) :
    (unitMap R B F z).val = algebraMap B (B ⊗[R] F) (Algebra.TensorProduct.rid R B B z.val) := by
  change Algebra.TensorProduct.map (AlgHom.id R B) (Algebra.ofId R F) z.val = _
  induction z.val using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b r =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul]
    change b ⊗ₜ[R] algebraMap R F r = (r • b) ⊗ₜ[R] (1 : F)
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

variable [IsIntegralClosure B R (B ⊗[R] F)]

private theorem unitMap_inj : Function.Injective (unitMap R B F) := by
  intro a b h
  have he := congrArg Units.val h
  rw [unitMap_val, unitMap_val] at he
  exact Units.ext <| (Algebra.TensorProduct.rid R B B).injective <|
    IsIntegralClosure.algebraMap_injective B R (B ⊗[R] F) he

private theorem unitMap_range (z : (B ⊗[R] F)ˣ) :
    z ∈ (unitMap R B F).range ↔ IsIntegral R z.val ∧ IsIntegral R (z⁻¹).val := by
  have hi (y : (B ⊗[R] R)ˣ) : IsIntegral R (unitMap R B F y).val := by
    rw [unitMap_val]
    exact (IsIntegralClosure.isIntegral_iff (A := B)).mpr ⟨_, rfl⟩
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_inv]
    exact ⟨hi y, hi _⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hx
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hy
    have hxy : x * y = 1 := by
      apply IsIntegralClosure.algebraMap_injective B R (B ⊗[R] F)
      rw [map_mul, hx, hy, Units.mul_inv, map_one]
    let a : Bˣ := ⟨x, y, hxy, (mul_comm _ _).trans hxy⟩
    let e := Algebra.TensorProduct.rid R B B
    refine ⟨Units.map e.symm.toMonoidHom a, Units.ext ?_⟩
    rw [unitMap_val]
    change algebraMap B _ (e (e.symm x)) = _
    rw [e.apply_symm_apply, hx]

variable {R B F} {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- The unique unit lifts of all values assemble into an equivariant homomorphism. -/
private theorem fixed_range (χ : FixedWeil.points ρ τ (CommAlgCat.of R F)) :
    χ ∈ (FixedWeil.map ρ τ (testMap R F)).range ↔
      ∀ x, χ.val x ∈ (unitMap R B F).range := by
  constructor
  · rintro ⟨y, rfl⟩ x
    exact ⟨y.val x, rfl⟩
  intro h
  let f := unitMap R B F
  let e := MonoidHom.ofInjective (unitMap_inj R B F)
  let y := e.symm.toMonoidHom.comp (χ.val.codRestrict f.range h)
  have hy (x) : f (y x) = χ.val x :=
    congrArg Subtype.val (e.apply_symm_apply (χ.val.codRestrict f.range h x))
  have hy' : y ∈ FixedWeil.points ρ τ (CommAlgCat.of R R) := by
    intro w x
    apply unitMap_inj R B F
    change f _ = f _
    rw [hy, χ.property w x, ← hy]
    exact Units.ext (act_naturality ρ (testMap R F) w _).symm
  exact ⟨⟨y, hy'⟩, Subtype.ext (MonoidHom.ext hy)⟩

end Lift

section Comparison
variable {R B F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [CommRing B] [Algebra R B]
    {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
    {ρ : W →* (B →ₐ[R] B)} {τ : W →* (X ≃ₗ[ℤ] X)}
    {T : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel R F T) (e : M.group.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ)

/-- Use the inverse of the generic identification, then project away the base change. -/
private def modelPoint : rationalPoints T →* M.group.affinePoints (CommAlgCat.of R F) :=
  (baseChangeBasePointsEquiv (Spec.algebraMap R F) M.group).toMonoidHom.comp
    (rationalPoints.map M.genericIso.inv)

private theorem modelPoint_eq (g : rationalPoints T) :
    modelPoint M g = M.genericModelPointEquiv F (rationalCoeffEquiv F T g) := by
  apply Over.OverMorphism.ext
  rw [genericModelPointEquiv_left, rationalCoeffEquiv_left]
  exact baseChangeBasePointsEquiv_left (Spec.algebraMap R F) M.group _

private theorem modelPoint_integral (y : M.integralSections) :
    modelPoint M (M.integralPointMap y) = M.group.affinePointMap (testMap R F)
      (rationalPointEquiv R M.group.X y) := by
  have he : rationalPoints.map M.genericIso.inv (M.integralPointMap y) =
      baseChangeSectionHom (Spec.algebraMap R F) M.group y := by
    change (_ ≫ M.genericIso.hom.hom.hom) ≫ M.genericIso.inv.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id]
    exact Category.comp_id _
  change baseChangeBasePointsEquiv (Spec.algebraMap R F) M.group
    (rationalPoints.map M.genericIso.inv (M.integralPointMap y)) = _
  rw [he]
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  exact congrArg (Spec.algebraMap R F ≫ ·) (rationalPointEquiv_left R M.group.X y).symm

private def characterPoint : rationalPoints T →* FixedWeil.points ρ τ (CommAlgCat.of R F) :=
  (e.hom.app (CommAlgCat.of R F)).hom.comp (modelPoint M)

private theorem characterPoint_injective : Function.Injective (characterPoint M e) := by
  intro g h he
  have h' := (e.app (CommAlgCat.of R F)).groupIsoToMulEquiv.injective
    (a₁ := modelPoint M g) (a₂ := modelPoint M h) he
  rw [modelPoint_eq, modelPoint_eq] at h'
  exact (rationalCoeffEquiv F T).injective ((M.genericModelPointEquiv F).injective h')

private theorem characterPoint_integral (y : M.integralSections) :
    characterPoint M e (M.integralPointMap y) = FixedWeil.map ρ τ (testMap R F)
      (e.hom.app (CommAlgCat.of R R) (rationalPointEquiv R M.group.X y)) := by
  change e.hom.app (CommAlgCat.of R F) (modelPoint M _) = _
  rw [modelPoint_integral]
  exact ConcreteCategory.congr_hom (e.hom.naturality (testMap R F)) _

/-- Integral points in the given generic group are detected on all lattice elements. -/
private theorem integral_iff [IsIntegralClosure B R (B ⊗[R] F)] (g : rationalPoints T) :
    g ∈ M.integralPoints ↔ ∀ x, (characterPoint M e g).val x ∈ (unitMap R B F).range := by
  rw [← fixed_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (characterPoint_integral M e y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, rfl⟩ := (e.app (CommAlgCat.of R R)).groupIsoToMulEquiv.surjective y
    obtain ⟨z, rfl⟩ := (rationalPointEquiv R M.group.X).surjective s
    refine ⟨z, characterPoint_injective M e ?_⟩
    rw [characterPoint_integral]
    exact hy

private def evaluate (x : Multiplicative X) : rationalPoints T →* (B ⊗[R] F)ˣ :=
  (MonoidHom.eval x).comp ((FixedWeil.points ρ τ (CommAlgCat.of R F)).subtype.comp
    (characterPoint M e))

private theorem basis_test {D : Type u} [CommGroup D] [Module.Finite ℤ X] [Module.Free ℤ X]
    (f : Multiplicative X →* D) :
    (∀ i, f (.ofAdd (Module.finBasis ℤ X i)) = 1) ↔ ∀ x, f x = 1 := by
  refine ⟨fun h x => ?_, fun h _ => h _⟩
  have hf : (MonoidHom.toAdditiveRight f).toIntLinearMap = 0 :=
    (Module.finBasis ℤ X).ext fun i => show f (.ofAdd _) = 1 from h i
  exact congrArg (fun y : Additive D => y.toMul) (LinearMap.congr_fun hf x.toAdd)

include e in
private theorem free_quotient [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsIntegralClosure B R (B ⊗[R] F)] [Algebra.Etale F (F ⊗[R] B)]
    [Module.Finite ℤ X] [Module.Free ℤ X] :
    ∃ (n : ℕ) (v : rationalPoints T →* (Fin n → Multiplicative ℤ)),
      Function.Surjective v ∧ v.ker = M.integralPoints := by
  obtain ⟨I, _, v, hv⟩ := component_valuation R F B
  let b := Module.finBasis ℤ X
  let f := MonoidHom.pi (fun p : Fin (Module.finrank ℤ X) × I =>
    (Pi.evalMonoidHom (fun _ : I => Multiplicative ℤ) p.2).comp
      (v.comp (evaluate M e (.ofAdd (b p.1)))))
  obtain ⟨n, w, hw, hk⟩ := free_image f
  refine ⟨n, w, hw, hk.trans ?_⟩
  ext g
  rw [MonoidHom.mem_ker, integral_iff M e]
  have hc : ∀ x, (characterPoint M e g).val x ∈ (unitMap R B F).range ↔
      (v.comp (characterPoint M e g).val) x = 1 := by
    intro x
    rw [unitMap_range, MonoidHom.comp_apply, hv]
  simp_rw [hc]
  rw [← basis_test]
  constructor
  · intro h i
    exact funext fun j => congrFun h (i, j)
  · intro h
    exact funext fun p => congrFun (h p.1) p.2

end Comparison

section Bounds
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
open Langlands.LocalField.Laurent
variable {K : Type u} [Field K]
local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K

/-- For a pure tensor a bound on the second factor gives a cyclic module.
Sums of tensors use sums of finite modules. -/
private theorem tensor_bound {A B G : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : G → A →ₐ[R] F) (H : Set G)
    (h : ∀ a, ∃ d : F, d ≠ 0 ∧ ∀ g ∈ H, φ g a ≤ᵥ d) (z : B ⊗[R] A) :
    ∃ S : Submodule R (B ⊗[R] F), S.FG ∧ ∀ g ∈ H,
      Algebra.TensorProduct.map (AlgHom.id R B) (φ g) z ∈ S := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨S, hS, hs⟩ := hx
    obtain ⟨T, hT, ht⟩ := hy
    refine ⟨S ⊔ T, hS.sup hT, fun g hg => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hs g hg) (ht g hg)
  | tmul b a =>
    obtain ⟨d, hd, hb⟩ := h a
    refine ⟨Submodule.span R {b ⊗ₜ[R] d}, Submodule.fg_span_singleton _, fun g hg => ?_⟩
    have hq : Valued.v (φ g a / d) ≤ (1 : ℤᵐ⁰) := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hd))]
      exact (vle_iff K _ _).mp (hb g hg)
    obtain ⟨r, hr⟩ := (LaurentSeries.val_le_one_iff_eq_coe K _).mp hq
    change algebraMap R F r = _ at hr
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    rw [← TensorProduct.tmul_smul, Algebra.smul_def, hr, div_mul_cancel₀ _ hd]

variable {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))} [IsAffine T.X.left]
  (M : IntegralModel (PowerSeries K) (LaurentSeries K) T)

private theorem rational_eval (g : rationalPoints T) (a : AffineCoordinateRing F T.X) :
    rationalPointAlgebraHom F T.X g a =
      T.affinePointEvaluation (CommAlgCat.of F F) (rationalCoeffEquiv F T g) a := by
  rw [rationalCoeffEquiv_eq]
  exact affineSchemePointEquiv_apply_eq_evaluation T _ a

private theorem bounded_integral :
    IsAlgebraicallyBounded F T.X (M.integralPoints : Set (rationalPoints T)) := by
  intro a
  obtain ⟨s, hs, he⟩ := M.exists_mul_evaluation_mem_range a
  have hs' : algebraMap R F s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
  refine ⟨(algebraMap R F s)⁻¹, inv_ne_zero hs', fun g hg => ?_⟩
  obtain ⟨r, hr⟩ := he g hg
  rw [rational_eval, vle_iff, map_inv₀, ← one_div,
    le_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hs')),
    mul_comm, ← map_mul, ← hr]
  exact (LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨r, rfl⟩

variable {B : Type u} [CommRing B] [Algebra (PowerSeries K) B]
    {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
    {ρ : W →* (B →ₐ[PowerSeries K] B)} {τ : W →* (X ≃ₗ[ℤ] X)}
    (e : M.group.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ)

/-- Apply the tensor bound to the value of a character at the universal point of the model. -/
private theorem evaluation_bound (H : Subgroup (rationalPoints T))
    (hH : IsAlgebraicallyBounded F T.X (H : Set (rationalPoints T)))
    (x : Multiplicative X) :
    ∃ S : Submodule R (B ⊗[R] F), S.FG ∧ ∀ g ∈ H, (evaluate M e x g).val ∈ S := by
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let A := AffineCoordinateRing R M.group.X
  let φ (g : rationalPoints T) : A →ₐ[R] F :=
    (affineSchemePointEquiv R M.group.X F (modelPoint M g)).toAlgHom
  have hφ (a : A) : ∃ d : F, d ≠ 0 ∧ ∀ g ∈ H, φ g a ≤ᵥ d := by
    obtain ⟨d, hd, h⟩ := hH (M.genericCoordinate a)
    refine ⟨d, hd, fun g hg => ?_⟩
    have he : φ g a = rationalPointAlgebraHom F T.X g (M.genericCoordinate a) := by
      rw [rational_eval]
      unfold φ
      rw [modelPoint_eq]
      exact M.genericModelPointEquiv_evaluation F _ a
    rw [he]
    exact h g hg
  let u : M.group.affinePoints (CommAlgCat.of R A) := (affineSchemeOverIso R M.group.X).inv
  let χ : FixedWeil.points ρ τ (CommAlgCat.of R A) := e.hom.app (CommAlgCat.of R A) u
  obtain ⟨S, hS, hs⟩ := tensor_bound φ (H : Set _) hφ (χ.val x).val
  refine ⟨S, hS, fun g hg => ?_⟩
  let f : CommAlgCat.of R A ⟶ CommAlgCat.of R F := CommAlgCat.ofHom (φ g)
  have hu : M.group.affinePointMap f u = modelPoint M g := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (φ g).toRingHom) ≫ M.group.X.left.isoSpec.inv = _
    refine (congrArg (· ≫ M.group.X.left.isoSpec.inv)
      (affineSchemePointEquiv_spec R F (X := M.group.X) (modelPoint M g))).trans ?_
    have cancel (p : Spec (CommRingCat.of F) ⟶ M.group.X.left) :
        (p ≫ M.group.X.left.isoSpec.hom) ≫ M.group.X.left.isoSpec.inv = p := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact cancel (modelPoint M g).left
  have he : characterPoint M e g = FixedWeil.map ρ τ f χ := by
    change e.hom.app (CommAlgCat.of R F) (modelPoint M g) = _
    rw [← hu]
    exact ConcreteCategory.congr_hom (e.hom.naturality f) u
  change ((characterPoint M e g).val x).val ∈ S
  rw [he]
  exact hs g hg

include e in
private theorem greatest [IsIntegralClosure B R (B ⊗[R] F)] : M.HasGreatestBoundedPoints := by
  refine ⟨bounded_integral M, ?_⟩
  intro H hH g hg
  rw [integral_iff M e]
  intro x
  have hi (y : rationalPoints T) (hy : y ∈ H) : IsIntegral R (evaluate M e x y).val := by
    obtain ⟨S, hS, hs⟩ := evaluation_bound M e H hH x
    apply integral_of_powers_mem_fg R _ hS
    intro n
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact hs _ (H.pow_mem hy n)
  rw [unitMap_range]
  change IsIntegral R (evaluate M e x g).val ∧ IsIntegral R ((evaluate M e x g)⁻¹).val
  rw [← map_inv]
  exact ⟨hi g hg, hi _ (H.inv_mem hg)⟩

end Bounds
end FixedWeilBounds

open FixedWeilBounds in
/-- The normalized fixed Weil model realizes the greatest bounded subgroup.
The quotient of generic points by this subgroup is free abelian of finite rank. -/
theorem fixedWeilBounded : FixedWeilBoundedStatement.{u, v} := by
  intro K _ _ B _ _ _ _ _ _ X _ _ _ W _ _ _ ρ τ T _ M e
  exact ⟨greatest M e, free_quotient M e⟩

end Langlands.GroupScheme.IntegralModel
