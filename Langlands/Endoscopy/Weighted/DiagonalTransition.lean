import Langlands.Endoscopy.Weighted.DiagonalGeometry
import Langlands.Endoscopy.Weighted.DiagonalLocalization

/-! # Changing coordinates on the diagonal overlap -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool)

/-- The principal open of the split chart where both projective coordinates are nonzero. -/
abbrev OpenPatch := Localization.Away ((P.chart s).t n)

/-- Restriction from the split chart to its parameter open. -/
def inside : P.Patch s →ₐ[K] P.OpenPatch s := IsScalarTower.toAlgHom K _ _

/-- The parameter of the opposite chart. -/
def reciprocal : P.OpenPatch s := IsLocalization.Away.invSelf ((P.chart s).t n)

theorem parameter_unit : IsUnit (P.inside s ((P.chart s).t n)) :=
  IsLocalization.Away.algebraMap_isUnit _

@[simp] theorem mul_reciprocal : P.inside s ((P.chart s).t n) * P.reciprocal s = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem reciprocal_unit : IsUnit (P.reciprocal s) :=
  IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (P.mul_reciprocal s))

theorem open_ext {R : Type*} [CommRing R] {f g : P.OpenPatch s →+* R}
    (hb : ∀ c, f (algebraMap K _ c) = g (algebraMap K _ c))
    (ht : f (P.inside s ((P.chart s).t n)) = g (P.inside s ((P.chart s).t n)))
    (hz : ∀ σ, f (P.inside s ((P.chart s).z n σ)) =
      g (P.inside s ((P.chart s).z n σ))) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((P.chart s).t n))
  apply (P.chart s).ringHom_ext n _ ht hz
  intro c
  simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using hb c

/-- Equality on the parameter determines equality on its reciprocal. -/
theorem map_reciprocal {R : Type*} [CommRing R] (f : P.OpenPatch s →+* R)
    {v : R} (hv : f (P.inside s ((P.chart s).t n)) * v = 1) :
    f (P.reciprocal s) = v := by
  apply ((P.parameter_unit s).map f).mul_left_cancel
  rw [← map_mul, mul_reciprocal, map_one, hv]

variable {s} {r : Bool}

private theorem exchange (h : s ≠ r) (σ : Gal(K/k)) :
    (P.chart s).a σ = (P.chart r).b σ ∧ (P.chart s).b σ = (P.chart r).a σ := by
  cases s <;> cases r <;> simp_all [chart]

/-- Restriction to the opposite chart in the new coordinates. -/
def cross (h : s ≠ r) : P.Patch s →ₐ[K] P.OpenPatch r :=
  (P.chart s).lift n (P.reciprocal r)
    (fun σ => P.inside r ((P.chart r).z n σ) * P.reciprocal r) (by
      intro σ
      rw [mul_pow, ← map_pow, DiagonalChart.z_pow, DiagonalChart.rhs, DiagonalChart.rhs,
        (P.exchange h σ).1, (P.exchange h σ).2, map_add, map_mul, map_pow,
        AlgHom.commutes, AlgHom.commutes, add_mul, mul_assoc, ← mul_pow,
        mul_reciprocal, one_pow, mul_one, add_comm])

@[simp] theorem cross_t (h : s ≠ r) :
    P.cross h ((P.chart s).t n) = P.reciprocal r := by rw [cross, DiagonalChart.lift_t]

@[simp] theorem cross_z (h : s ≠ r) (σ : Gal(K/k)) :
    P.cross h ((P.chart s).z n σ) =
      P.inside r ((P.chart r).z n σ) * P.reciprocal r := by rw [cross, DiagonalChart.lift_z]

/-- Change of coordinates on the common principal open. -/
def changeChart (h : s ≠ r) : P.OpenPatch s →ₐ[K] P.OpenPatch r :=
  IsLocalization.Away.liftAlgHom ((P.chart s).t n) (f := P.cross h)
    (by rw [cross_t]; exact P.reciprocal_unit r)

@[simp] theorem changeChart_inside (h : s ≠ r) (x : P.Patch s) :
    P.changeChart h (P.inside s x) = P.cross h x := by
  change P.changeChart h (algebraMap (P.Patch s) _ x) = _
  rw [changeChart, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem changeChart_reciprocal (h : s ≠ r) :
    P.changeChart h (P.reciprocal s) = P.inside r ((P.chart r).t n) := by
  apply P.map_reciprocal s (P.changeChart h).toRingHom
  simpa using (mul_comm (P.reciprocal r) _).trans (P.mul_reciprocal r)

theorem changeChart_twice (h : s ≠ r) (x : P.OpenPatch s) :
    P.changeChart h.symm (P.changeChart h x) = x := by
  have he : (P.changeChart h.symm).toRingHom.comp (P.changeChart h).toRingHom =
      RingHom.id _ := by
    apply P.open_ext s
    · simp
    · simp
    · intro σ
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingHom.id_apply, changeChart_inside, cross_z, map_mul, changeChart_reciprocal]
      rw [mul_assoc, mul_comm (P.reciprocal s), mul_reciprocal, mul_one]
  exact DFunLike.congr_fun he x

variable (s)

/-- Semilinear transport on the common open. -/
abbrev openDescent : Langlands.CentralSimple.SemilinearGaloisAction k K (P.OpenPatch s) :=
  awayDescent (P.descent s) (P.parameter s)

@[simp] theorem openDescent_inside (τ : Gal(K/k)) (x : P.Patch s) :
    (P.openDescent s).act τ (P.inside s x) = P.inside s (P.transport s τ x) :=
  awayDescent_act (P.descent s) (P.parameter s) τ x

@[simp] theorem openDescent_reciprocal (τ : Gal(K/k)) :
    (P.openDescent s).act τ (P.reciprocal s) = P.reciprocal s := by
  apply P.map_reciprocal s
  rw [openDescent_inside, transport_t, mul_reciprocal]

/-- Extension of a deck transformation to the open. -/
def openDeck (ξ : rootsOfUnity n K) : P.OpenPatch s →ₐ[K] P.OpenPatch s :=
  IsLocalization.Away.liftAlgHom ((P.chart s).t n) (f := (P.inside s).comp (P.scale s ξ))
    (by rw [AlgHom.comp_apply, scale_t]; exact P.parameter_unit s)

@[simp] theorem openDeck_inside (ξ : rootsOfUnity n K) (x : P.Patch s) :
    P.openDeck s ξ (P.inside s x) = P.inside s (P.scale s ξ x) := by
  change P.openDeck s ξ (algebraMap (P.Patch s) _ x) = _
  rw [openDeck, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem openDeck_reciprocal (ξ : rootsOfUnity n K) :
    P.openDeck s ξ (P.reciprocal s) = P.reciprocal s := by
  apply P.map_reciprocal s (P.openDeck s ξ).toRingHom
  simp

theorem openDescent_deck (τ : Gal(K/k)) (ξ : rootsOfUnity n K) (x : P.OpenPatch s) :
    (P.openDescent s).act τ (P.openDeck s ξ x) =
      P.openDeck s ξ ((P.openDescent s).act τ x) := by
  have he : ((P.openDescent s).act τ).comp (P.openDeck s ξ).toRingHom =
      (P.openDeck s ξ).toRingHom.comp ((P.openDescent s).act τ) := by
    apply P.open_ext s <;> simp [Langlands.CentralSimple.SemilinearGaloisAction.act_algebraMap,
      AlgEquiv.mul_apply]
  exact DFunLike.congr_fun he x

variable {s}

theorem changeChart_descent (h : s ≠ r) (τ : Gal(K/k)) (x : P.OpenPatch s) :
    (P.openDescent r).act τ (P.changeChart h x) =
      P.changeChart h ((P.openDescent s).act τ x) := by
  have he : ((P.openDescent r).act τ).comp (P.changeChart h).toRingHom =
      (P.changeChart h).toRingHom.comp ((P.openDescent s).act τ) := by
    apply P.open_ext s <;> simp [Langlands.CentralSimple.SemilinearGaloisAction.act_algebraMap]
  exact DFunLike.congr_fun he x

theorem changeChart_deck (h : s ≠ r) (ξ : rootsOfUnity n K) (x : P.OpenPatch s) :
    P.openDeck r ξ (P.changeChart h x) = P.changeChart h (P.openDeck s ξ x) := by
  have he : (P.openDeck r ξ).toRingHom.comp (P.changeChart h).toRingHom =
      (P.changeChart h).toRingHom.comp (P.openDeck s ξ).toRingHom := by
    apply P.open_ext s <;> simp [mul_assoc]
  exact DFunLike.congr_fun he x

variable (s)

/-- The coordinate ring of the descended overlap, in the coordinates of chart `s`. -/
abbrev Overlap := (P.openDescent s).fixed

/-- Restriction on the descended patch. -/
def restrictPatch : P.rationalPatch s →ₐ[k] P.Overlap s :=
  awayFixedMap (P.descent s) (P.parameter s)

theorem restrictPatch_localization :
    letI := (P.restrictPatch s).toRingHom.toAlgebra
    IsLocalization.Away (P.parameter s) (P.Overlap s) :=
  awayFixedMap_localization (P.descent s) (P.parameter s)

@[simp] theorem restrictPatch_val (x : P.rationalPatch s) :
    (P.restrictPatch s x).val = P.inside s x.val := rfl

/-- The cyclic transformations restricted to the descended overlap. -/
def overlapDeck (ξ : rootsOfUnity n K) : P.Overlap s →ₐ[k] P.Overlap s :=
  (((P.openDeck s ξ).restrictScalars k).comp (P.Overlap s).val).codRestrict _ fun x τ =>
    (P.openDescent_deck s τ ξ x.val).trans (congrArg _ (x.property τ))

theorem overlapDeck_restrict (ξ : rootsOfUnity n K) (x : P.rationalPatch s) :
    P.overlapDeck s ξ (P.restrictPatch s x) = P.restrictPatch s (P.rationalDeck s ξ x) :=
  Subtype.ext (P.openDeck_inside s ξ x.val)

variable {s}

private def transitionHom (h : s ≠ r) : P.Overlap s →ₐ[k] P.Overlap r :=
  (((P.changeChart h).restrictScalars k).comp (P.Overlap s).val).codRestrict _ fun x τ =>
    (P.changeChart_descent h τ x.val).trans (congrArg _ (x.property τ))

/-- The descended transition isomorphism. -/
def transition (h : s ≠ r) : P.Overlap s ≃ₐ[k] P.Overlap r :=
  AlgEquiv.ofAlgHom (P.transitionHom h) (P.transitionHom h.symm)
    (AlgHom.ext fun x => Subtype.ext (P.changeChart_twice h.symm x.val))
    (AlgHom.ext fun x => Subtype.ext (P.changeChart_twice h x.val))

theorem transition_deck (h : s ≠ r) (ξ : rootsOfUnity n K) (x : P.Overlap s) :
    P.overlapDeck r ξ (P.transition h x) = P.transition h (P.overlapDeck s ξ x) :=
  Subtype.ext (P.changeChart_deck h ξ x.val)

theorem transition_parameter (h : s ≠ r) :
    P.restrictPatch r (P.parameter r) * P.transition h (P.restrictPatch s (P.parameter s)) = 1 := by
  apply Subtype.ext
  change P.inside r ((P.chart r).t n) * P.changeChart h (P.inside s ((P.chart s).t n)) = 1
  rw [changeChart_inside, cross_t, mul_reciprocal]

end Langlands.Endoscopy.Weighted.DiagonalPencil
