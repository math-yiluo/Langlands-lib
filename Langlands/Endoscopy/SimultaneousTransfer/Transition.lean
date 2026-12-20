import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H J K V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {S : Stable E} {T : Stable B}

/-- A change of auxiliary data on the fiber product over a chart identification.
The multiplier is used only on corresponding pairs of lifts. -/
structure Transition (S : Stable E) (T : Stable B) where
  base : rationalPoints H ≃ₜ rationalPoints K
  weight : rationalPoints J → rationalPoints V → ℂˣ
  first : ∀ p q, base (E.project p) = B.project q → ∀ c,
    weight (E.includeCenter c * p) q = S.χ c * weight p q
  second : ∀ p q, base (E.project p) = B.project q → ∀ c,
    weight p (B.includeCenter c * q) = (T.χ c)⁻¹ * weight p q
  locally : ∀ p q, base (E.project p) = B.project q →
    ∃ U W, IsOpen U ∧ IsOpen W ∧ p ∈ U ∧ q ∈ W ∧
      ∀ x ∈ U, ∀ y ∈ W, base (E.project x) = B.project y → weight x y = weight p q

namespace Transition
variable (L : Transition S T)

def symm : Transition T S where
  base := L.base.symm
  weight q p := (L.weight p q)⁻¹
  first q p h c := by
    rw [L.second p q (L.base.symm_apply_eq.mp h).symm, mul_inv, inv_inv]
  second q p h c := by
    rw [L.first p q (L.base.symm_apply_eq.mp h).symm, mul_inv]
  locally q p h := by
    obtain ⟨U, W, hu, hw, hp, hq, f⟩ := L.locally p q (L.base.symm_apply_eq.mp h).symm
    exact ⟨W, U, hw, hu, hq, hp, fun y hy x hx e =>
      congrArg Inv.inv (f x hx y hy (L.base.symm_apply_eq.mp e).symm)⟩

theorem exists_lift (q : rationalPoints V) : ∃ p, L.base (E.project p) = B.project q := by
  obtain ⟨p, hp⟩ := S.action.surjective (L.base.symm (B.project q))
  exact ⟨p, L.base.eq_symm_apply.mp hp⟩

private def lift (q : rationalPoints V) := (L.exists_lift q).choose

private def formula (f : E.testSpace S.χ) (q : rationalPoints V) : ℂ :=
  L.weight (L.lift q) q * f.val (L.lift q)

private theorem formula_eq (f : E.testSpace S.χ) {p : rationalPoints J} {q : rationalPoints V}
    (h : L.base (E.project p) = B.project q) : L.formula f q = L.weight p q * f.val p := by
  have e : E.project (L.lift q) = E.project p :=
    L.base.injective ((L.exists_lift q).choose_spec.trans h.symm)
  have ker : L.lift q * p⁻¹ ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, e, map_inv, mul_inv_cancel]
  rw [S.action.kernel] at ker
  obtain ⟨c, hc⟩ := ker
  have he : L.lift q = E.includeCenter c * p := by rw [hc, inv_mul_cancel_right]
  unfold formula
  rw [he, L.first p q h, f.property.2.1, Units.val_mul]
  calc
    _ = ((S.χ c : ℂ) * ((S.χ c)⁻¹ : ℂˣ).val) * ((L.weight p q : ℂ) * f.val p) := by ring
    _ = _ := by rw [Units.mul_inv, one_mul]

private theorem formula_mem (f : E.testSpace S.χ) : L.formula f ∈ B.testSpace T.χ := by
  refine ⟨?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro q
    obtain ⟨p, h⟩ := L.exists_lift q
    obtain ⟨U, W, hu, hw, hp, hq, w⟩ := L.locally p q h
    obtain ⟨R, hr, hp', fr⟩ := f.property.1.exists_open p
    have cont : Continuous B.project := continuous_rationalPointMap F B.π.hom.hom
    refine ⟨W ∩ B.project ⁻¹' (L.base '' (E.project '' (U ∩ R))),
      hw.inter ((L.base.isOpenMap _ (S.action.openMap _ (hu.inter hr))).preimage cont),
      ⟨hq, E.project p, ⟨p, ⟨hp, hp'⟩, rfl⟩, h⟩, ?_⟩
    rintro y ⟨hy, _, ⟨x, ⟨hx, hx'⟩, rfl⟩, e⟩
    rw [L.formula_eq f e, L.formula_eq f h, w x hx y hy e, fr x hx']
  · intro c q
    obtain ⟨p, h⟩ := L.exists_lift q
    have k : B.includeCenter c ∈ B.project.ker := T.action.kernel.symm ▸
      (show B.includeCenter c ∈ B.includeCenter.range from ⟨c, rfl⟩)
    have e : L.base (E.project p) = B.project (B.includeCenter c * q) := by
      rw [map_mul, MonoidHom.mem_ker.mp k, one_mul, h]
    rw [L.formula_eq f e, L.formula_eq f h, L.second p q h, Units.val_mul, mul_assoc]
  · obtain ⟨U, hu, support⟩ := f.property.2.2
    refine ⟨L.base '' U, hu.image L.base.continuous, ?_⟩
    intro q hq
    obtain ⟨p, h⟩ := L.exists_lift q
    exact ⟨E.project p, support p (fun z => hq (by rw [L.formula_eq f h, z, mul_zero])), h⟩

/-- The change on tests, evaluating on any lift in the fiber. -/
def tests : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ where
  toFun f := ⟨L.formula f, L.formula_mem f⟩
  map_add' f g := by
    apply Subtype.ext
    funext q
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    funext q
    exact mul_left_comm _ _ _

theorem tests_apply (f : E.testSpace S.χ) {p : rationalPoints J} {q : rationalPoints V}
    (h : L.base (E.project p) = B.project q) :
    (L.tests f).val q = L.weight p q * f.val p := L.formula_eq f h

theorem inverse (f : E.testSpace S.χ) : L.symm.tests (L.tests f) = f := by
  apply Subtype.ext
  funext p
  obtain ⟨q, e⟩ := L.symm.exists_lift p
  have h : L.base (E.project p) = B.project q := (L.base.symm_apply_eq.mp e).symm
  rw [L.symm.tests_apply _ e, L.tests_apply f h]
  change ((L.weight p q)⁻¹ : ℂˣ).val * ((L.weight p q : ℂ) * f.val p) = _
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Canonical for the given transition function on the fiber product. -/
def testEquiv : E.testSpace S.χ ≃ₗ[ℂ] B.testSpace T.χ :=
  LinearEquiv.ofLinearMap L.tests L.symm.tests (LinearMap.ext fun f => L.symm.inverse f)
    (LinearMap.ext fun f => L.inverse f)

end Transition

/-- An isomorphism of the two downstairs twisted spaces, including the
displacement of the chosen origin. -/
structure ChartIso (θ : H ≅ H) (σ : K ≅ K) where
  group : H ≅ K
  offset : rationalPoints K
  transports : θ.hom ≫ group.hom = group.hom ≫ (adjointAt σ offset).hom

namespace ChartIso

variable (I : ChartIso θ σ)

def map (x : rationalPoints H) : rationalPoints K :=
  rationalPoints.map I.group.hom x * I.offset

/-- Simultaneous geometric conjugation in the fiber product of the two
extensions after identifying their base groups. -/
def joint (E : Auxiliary θ φ) (B : Auxiliary σ ψ)
    (p : rationalPoints J) (q : rationalPoints V) (r : rationalPoints J) (z : rationalPoints V) :
    Prop :=
  let b := toAlgebraicClosure F
  let C := GroupScheme.baseChange b
  ∃ x : rationalPoints (C.obj J), ∃ y : rationalPoints (C.obj V),
    rationalPoints.map (C.map (E.π ≫ I.group.hom)) x = rationalPoints.map (C.map B.π) y ∧
    (rationalTwist (C.mapIso φ)).conj x (baseChangeBasePoint b J p) = baseChangeBasePoint b J r ∧
    (rationalTwist (C.mapIso ψ)).conj y (baseChangeBasePoint b V q) = baseChangeBasePoint b V z

end ChartIso

/-- On the regular downstairs locus the rational classes in paired stable
classes can be represented by simultaneous geometric conjugates. -/
def TransitionClassStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (H J K V : GroupScheme (Spec (CommRingCat.of F)))
    (θ : H ≅ H) (φ : J ≅ J) (σ : K ≅ K) (ψ : V ≅ V)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (I : ChartIso θ σ)
    (p : Regular φ) (q : Regular ψ), I.map (E.project p.val) = B.project q.val →
    Nonempty (RegularModel θ (E.project p.val)) →
    ∀ R : StableRepresentatives φ p, ∃ U : StableRepresentatives ψ q,
    ∃ e : ↥R.reps ≃ ↥U.reps, ∀ r : ↥R.reps,
      I.map (E.project r.val.val) = B.project (e r).val.val ∧
      I.joint E B p.val q.val r.val.val (e r).val.val

end Langlands.Endoscopy.SimultaneousTransfer
