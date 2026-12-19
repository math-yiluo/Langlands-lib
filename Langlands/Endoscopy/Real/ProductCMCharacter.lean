import Langlands.Endoscopy.Real.ProductCMExtension
import Langlands.Endoscopy.Real.ProductTorusCorrection

/-! # Exact angular exponents by one finite correction -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity
  Global.InfinityType Global.CompletionPadic ClassFieldTheory.Global IsDedekindDomain
open NumberField (IsCMField maximalRealSubfield)

universe u
variable {E : Type u} [Field E] [NumberField E]

/-- The prescribed powers of `z / conjugate z` in the chosen coordinates. -/
def angular (m : InfinitePlace E → ℕ) : (InfiniteAdeles E)ˣ →ₜ* ℂˣ where
  toFun x := ∏ v, complexCharacter (m v) (-(m v : ℤ)) (coordinate v x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun v _ =>
    (complexCharacter _ _).continuous.comp (coordinate v).continuous

variable (m : InfinitePlace E → ℕ)

theorem angular_apply (x : (InfiniteAdeles E)ˣ) :
    angular m x = ∏ v, (coordinate v x / star (coordinate v x)) ^ m v := by
  change (∏ v, complexCharacter (m v) (-(m v : ℤ)) (coordinate v x)) = _
  simp only [complexCharacter_anticyclotomic, zpow_natCast]

theorem angular_unitary (x : (InfiniteAdeles E)ˣ) : ‖(angular m x : ℂ)‖ = 1 := by
  change ‖(Units.coeHom ℂ) (∏ v, complexCharacter (m v) (-(m v : ℤ)) (coordinate v x))‖ = 1
  rw [map_prod, _root_.norm_prod]
  exact Finset.prod_eq_one fun _ _ => complexCharacter_anticyclotomic_unitary _ _

/-- The finite sign forced by the prescribed infinity character. -/
def sign : ℂˣ := (-1) ^ (∑ v, m v)

theorem sign_sq : sign m ^ 2 = 1 := by
  rw [sign, ← pow_mul, mul_comm, pow_mul]
  simp

theorem orderCharacter_integral (w : FinitePlace E) (a : ℂˣ) (x : Ideles E)
    (hx : x ∈ integralIdeles E) : orderCharacter w a (finiteIdeleProjection E w x) = 1 := by
  have hu : finiteIdeleProjection E w x ∈ (w.adicCompletionIntegers E).units :=
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr (hx w)
  let y := (Submonoid.ofClass (w.adicCompletionIntegers E)).unitsEquivUnitsType
    ⟨finiteIdeleProjection E w x, hu⟩
  exact unramified_orderCharacter w a y

variable [IsCMField E]

theorem angular_ratio (x : Ideles E) : angular m (infinityProjection x) =
    ∏ v, coordinate v (infinityProjection (ideleConjugationRatio x)) ^ m v := by
  rw [angular_apply, ideleConjugationRatio_apply, map_div]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_div]
  have h : coordinate v (infinityProjection (ideleEquiv (IsCMField.complexConj E).toRingEquiv x)) =
      star (coordinate v (infinityProjection x)) := by
    apply Units.ext
    rw [Units.coe_star]
    exact ideleComplexConj_infinite_coordinate x v
  rw [h]

theorem angular_axis (b : Eˣ) (hb : conjugationRatio b = -1) :
    angular m (infinityProjection (diagonalUnits E b)) = sign m := by
  rw [angular_ratio, ideleConjugationRatio_diagonal, hb, infinityProjection_diagonal, sign,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [coordinate_diagonal_units]
  congr 1
  apply Units.ext
  change v.embedding (-1) = (-1 : ℂ)
  simp

/-- Arithmetic inputs at the place selected for the sign. -/
structure Axis (E : Type u) [Field E] [NumberField E] [IsCMField E] where
  w : FinitePlace E
  fixed : finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv w = w
  b : Eˣ
  anti : conjugationRatio b = -1
  odd : Odd ((topologicalData w).ord (finiteIdeleProjection E w (diagonalUnits E b)))
  even : ∀ x : Ideles E, ideleConjugationRatio x = 1 →
    Even ((topologicalData w).ord (finiteIdeleProjection E w x))

variable (B : Axis E)

/-- A character on the ideles, to be prescribed on the open subgroup `domain`. -/
def prescription : Ideles E →ₜ* ℂˣ :=
  ((angular m).comp infinityProjection) *
  ((orderCharacter B.w (sign m)).comp (finiteIdeleProjection E B.w))

theorem prescription_apply (x : Ideles E) : prescription m B x =
    angular m (infinityProjection x) * orderCharacter B.w (sign m) (finiteIdeleProjection E B.w x) :=
  rfl

theorem prescription_integral (x : Ideles E) (hx : x ∈ integralIdeles E) :
    prescription m B x = angular m (infinityProjection x) := by
  rw [prescription_apply, orderCharacter_integral _ _ x hx, mul_one]

theorem prescription_fixed (x : Ideles E) (h : ideleConjugationRatio x = 1) :
    prescription m B x = 1 := by
  have he : Even ((topologicalData B.w).ord (finiteIdeleProjection E B.w x)) := B.even x h
  obtain ⟨k, hk⟩ := he
  rw [prescription_apply, angular_ratio, h, orderCharacter_apply, hk, ← two_mul, zpow_mul,
    zpow_ofNat, sign_sq]
  simp

theorem prescription_axis : prescription m B (diagonalUnits E B.b) = 1 := by
  rw [prescription_apply, angular_axis m B.b B.anti, orderCharacter_odd _ (sign_sq m) _ B.odd,
    ← sq, sign_sq]

/-- Full local specification at infinity and at nonsplit places of the quadratic extension. -/
structure Realized (χ : HeckeCharacter E) : Prop where
  unitary : χ.IsUnitary
  real : ∀ x : Ideles (maximalRealSubfield E), χ.onIdeles (ideleInclusion x) = 1
  conjugate : ∀ x, χ (ideleClassComplexConj x) = (χ x)⁻¹
  infinity : χ.atInfinity = angular m
  unramified : ∀ v, χ.IsUnramifiedAt v
  selected : χ.finiteComponent B.w = orderCharacter B.w (sign m)
  other : ∀ v, finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv v = v →
    v ≠ B.w → χ.finiteComponent v = 1

theorem globalize (ht : NumberField.Units.torsionOrder E = 2) :
    ∃ χ : HeckeCharacter E, Realized m B χ := by
  have hf := prescription_fixed m B
  obtain ⟨χ, h⟩ := extend ht hf B.b B.anti (prescription_axis m B)
  refine ⟨χ, h.unitary ?_, h.real hf, h.conjugate hf, ?_, h.unramified ?_, ?_, ?_⟩
  · intro x hx
    rw [prescription_integral m B x hx, angular_unitary]
  · apply ContinuousMonoidHom.ext
    intro x
    rw [h.infinity, prescription_integral _ _ _ (infiniteIdelesInclusion_mem x),
      infinityProjection_inclusion]
  · intro x hx he
    rw [prescription_integral _ _ _ hx, show infinityProjection x = 1 from Units.ext he, map_one]
  · apply ContinuousMonoidHom.ext
    intro a
    rw [h.finite _ B.fixed, prescription_apply, finiteIdeleProjection_inclusion,
      show infinityProjection (finiteIdeleInclusion E B.w a) = 1 from Units.ext rfl, map_one, one_mul]
  · intro v hv hne
    apply ContinuousMonoidHom.ext
    intro a
    have hp : finiteIdeleProjection E B.w (finiteIdeleInclusion E v a) = 1 :=
      ideleCoordinate_ofAdicCompletion_of_ne hne.symm a
    rw [h.finite _ hv, prescription_apply, hp, map_one,
      show infinityProjection (finiteIdeleInclusion E v a) = 1 from Units.ext rfl, map_one, one_mul]
    rfl

end Langlands.Endoscopy.Real.ProductGlobalization.CM
