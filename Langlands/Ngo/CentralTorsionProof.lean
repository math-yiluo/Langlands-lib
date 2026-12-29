import Langlands.Ngo.CentralTorsion
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Langlands.GroupScheme.Rational.PointTopology
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.IntegralDomain

/-! # A common root of unity for the values of all characters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open Endoscopy.Nonstandard
universe u i y

namespace CentralTorsion
variable {U K : Type u} [Field U] [Field K] [Algebra U K]
  {X : Type u} [AddCommGroup X]

private theorem common_unit [Module.Free ℤ X] [Module.Finite ℤ X]
    (a : Multiplicative X →* Kˣ)
    (h : ∀ x : X, ∃ z : Uˣ, IsOfFinOrder z ∧ a (ofAdd x) = Units.map (algebraMap U K).toMonoidHom z) :
    ∃ (ζ : Uˣ) (f : X →ₗ[ℤ] ℤ), IsOfFinOrder ζ ∧ ∀ x, a (ofAdd x) = Units.map (algebraMap U K).toMonoidHom ζ ^ f x := by
  have : Group.FG (Multiplicative X) :=
    AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  have : Group.FG a.range := Group.fg_of_surjective a.rangeRestrict_surjective
  have : Finite a.range := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro g
    obtain ⟨x, hx⟩ := g.property
    obtain ⟨z, hz, he⟩ := h x.toAdd
    obtain ⟨n, hn, hnz⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext ?_⟩
    change g.val ^ n = (1 : Kˣ)
    rw [← hx, show a x = Units.map (algebraMap U K).toMonoidHom z from he, ← map_pow, hnz, map_one]
  obtain ⟨g, hg⟩ := exists_zpow_surjective a.range
  obtain ⟨x, hx⟩ := g.property
  obtain ⟨ζ, hζ, he⟩ := h x.toAdd
  have hv : g.val = Units.map (algebraMap U K).toMonoidHom ζ := hx.symm.trans he
  let d : ℤ →+ Additive a.range :=
    { toFun := fun n => Additive.ofMul (g ^ n)
      map_zero' := congrArg Additive.ofMul (zpow_zero g)
      map_add' := fun m n => congrArg Additive.ofMul (zpow_add g m n) }
  let b : X →+ Additive a.range := MonoidHom.toAdditiveRight a.rangeRestrict
  have hd : Function.Surjective d.toIntLinearMap := by
    intro z
    obtain ⟨n, hn⟩ := hg z.toMul
    exact ⟨n, congrArg Additive.ofMul hn⟩
  obtain ⟨f, hf⟩ := Module.projective_lifting_property d.toIntLinearMap b.toIntLinearMap hd
  refine ⟨ζ, f, hζ, fun t => ?_⟩
  have ht : g ^ f t = a.rangeRestrict (ofAdd t) :=
    congrArg Additive.toMul (LinearMap.congr_fun hf t)
  rw [← hv]
  exact congrArg Subtype.val ht.symm

variable {T : CommGroupScheme (Spec (.of K))} (L : X ≃ₗ[ℤ] characterLattice T)

private theorem ext (hT : IsSplitTorus T.toGrp) {p q : rationalPoints T.toGrp}
    (h : ∀ x, chartValue L p x = chartValue L q x) : p = q := by
  apply (rationalPointEquiv K T.X).injective
  apply SplitCharacterPoint.ext_of_isSplitTorus hT
  intro χ
  obtain ⟨x, rfl⟩ := L.surjective χ
  have hx := h x
  unfold chartValue at hx
  rw [rationalCharacterEval_eq_affineUnitsEquiv, rationalCharacterEval_eq_affineUnitsEquiv] at hx
  exact hx

private def values (p : rationalPoints T.toGrp) : Multiplicative X →* Kˣ where
  toFun x := chartValue L p x.toAdd
  map_one' := by
    change chartValue L p 0 = _
    rw [chartValue, map_zero, rationalCharacterEval_eq_affineUnitsEquiv]
    exact SplitCharacterPoint.value_zero (T := T) (rationalPointEquiv K T.X p)
  map_mul' x y := by
    change chartValue L p (x.toAdd + y.toAdd) = _
    rw [chartValue, map_add, map_add, rationalCharacterEval_add]
    rfl

private theorem on_cochar (c : cocharacterLattice T) (b : Kˣ) (x : X) :
    chartValue L (CocharacterUniformizer.cocharacterPoints K T c b) x =
      b ^ latticePairing T (L x) c :=
  CocharacterUniformizer.rationalCharacterEval_cocharacterPoints K T (L x) c b

end CentralTorsion

open CentralTorsion

/-- Lift exponents in a finite cyclic image to an integral linear form,
then apply perfect duality and separation by characters. -/
theorem centralTorsion : CentralTorsionStatement.{u,i,y} := by
  intro U K _ _ _ T hT D L C hLC p
  constructor
  · rintro ⟨h, hroot⟩
    obtain ⟨ζ, f, hζ, hf⟩ := common_unit (values L p) h
    obtain ⟨y, hy⟩ := D.datum.flip.toPerfPair.surjective f
    have hv (x : D.X) : chartValue L p x =
        Units.map (algebraMap U K).toMonoidHom ζ ^ D.datum.toLinearMap x y := by
      rw [show D.datum.toLinearMap x y = f x from DFunLike.congr_fun hy x]
      exact hf x
    refine ⟨ζ, y, hζ, fun j => ?_, CentralTorsion.ext L hT (fun x => ?_)⟩
    · apply Units.ext
      apply (algebraMap U K).injective
      have he := (hv (D.datum.root j)).symm.trans (hroot j)
      rw [← map_zpow] at he
      exact (congrArg Units.val he).trans (map_one (algebraMap U K)).symm
    · rw [on_cochar, hLC, hv]
  · rintro ⟨ζ, y, hζ, hroot, rfl⟩
    constructor
    · intro x
      exact ⟨ζ ^ D.datum.toLinearMap x y, hζ.zpow, by rw [on_cochar, hLC, map_zpow]⟩
    · intro j
      rw [on_cochar, hLC, ← map_zpow, hroot, map_one]

end Langlands.Ngo
