import Langlands.Ngo.CameralScalarExtension
import Langlands.Ngo.Local.EndoscopicArc

/-! # Scalar comparison at a parameter and on the formal disc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R]
  {I : Type v} {J : Type w} {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum I X Y} {G : RootDatum J X Y}
  (a : toralInvariants k P →+* R) (c : toralInvariants K P →+* R)
  (hc : ∀ f, c (invariantScalarMap k K P f) = a f)

/-- Identify the test categories' restriction functors at compatible parameters. -/
def parameterTestIso : parameterTest a ≅ parameterTest c ⋙ scalarTest k K P := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  exact Iso.refl _

variable [Finite I] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base} (hg : GoodCharacteristic k b)

/-- The natural isomorphism of fixed functors at two compatible parameters. -/
def parameterScalarFixed :
    parameterTest a ⋙ fixed k P ≅ parameterTest c ⋙ fixed K P := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  exact Functor.isoWhiskerLeft (parameterTest c) (scalarFixed (K := K) hg)

/-- The natural isomorphism of root functors at two compatible parameters. -/
def parameterScalarRoot :
    parameterTest a ⋙ rootFunctor k P ≅ parameterTest c ⋙ rootFunctor K P := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  exact Functor.isoWhiskerLeft (parameterTest c) (scalarRoot (K := K) hg)

theorem parameterScalarRoot_inclusion :
    (parameterScalarRoot a c hc hg).hom ≫ Functor.whiskerLeft (parameterTest c) (inclusion K P) =
      Functor.whiskerLeft (parameterTest a) (inclusion k P) ≫
        (parameterScalarFixed a c hc hg).hom := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  rfl

variable [Finite J] [G.IsReduced] {bG : G.Base} (hG : GoodCharacteristic k bG)
  (h : IsRootSubdatum G P)

omit [Finite I] [Finite J] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] [P.IsReduced] [G.IsReduced] in
include hc in
/-- Compatibility of a pair of parameters passes to the ambient quotient. -/
theorem parameter_transfer (f : toralInvariants k G) :
    c (Subalgebra.inclusion (invariants_le K h) (invariantScalarMap k K G f)) =
      a (Subalgebra.inclusion (invariants_le k h) f) :=
  hc (Subalgebra.inclusion (invariants_le k h) f)

theorem parameterScalarFixed_transfer (B : CommAlgCat.{u} (CommRingCat.of R))
    (x : fixedPoints k G ((transferTest k h).obj ((parameterTest a).obj B))) :
    (parameterScalarFixed a c hc hg).hom.app B (transferPoints h ((parameterTest a).obj B) x) =
      transferPoints h ((parameterTest c).obj B)
        ((parameterScalarFixed (a.comp (Subalgebra.inclusion (invariants_le k h)).toRingHom)
          (c.comp (Subalgebra.inclusion (invariants_le K h)).toRingHom)
          (parameter_transfer a c hc h) hG).hom.app B x) := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  exact scalarFixed_transfer hg hG h ((parameterTest c).obj B) x

theorem parameterScalarRoot_transfer (B : CommAlgCat.{u} (CommRingCat.of R))
    (x : rootPoints k G ((transferTest k h).obj ((parameterTest a).obj B))) :
    (parameterScalarRoot a c hc hg).hom.app B (transferRootPoints h ((parameterTest a).obj B) x) =
      transferRootPoints h ((parameterTest c).obj B)
        ((parameterScalarRoot (a.comp (Subalgebra.inclusion (invariants_le k h)).toRingHom)
          (c.comp (Subalgebra.inclusion (invariants_le K h)).toRingHom)
          (parameter_transfer a c hc h) hG).hom.app B x) := by
  have ha : a = c.comp (invariantScalarMap k K P) := RingHom.ext (fun f => (hc f).symm)
  subst a
  exact scalarRoot_transfer hg hG h ((parameterTest c).obj B) x

section Arc

variable (d : toralInvariants k P →ₐ[k] PowerSeries K)

/-- Restriction to a disc with coefficients in the extension field. -/
def arcScalarRoot :
    parameterTest d.toRingHom ⋙ rootFunctor k P ≅
      parameterTest (Local.extendArc d).toRingHom ⋙ rootFunctor K P :=
  parameterScalarRoot _ _ (Local.extendArc_apply d) hg

omit [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [P.IsReduced] [G.IsReduced] in
/-- Extension of an arc commutes with the inclusion of invariant rings. -/
theorem extendArc_transfer :
    Local.extendArc (d.comp (Subalgebra.inclusion (invariants_le k h))) =
      Local.transferArc (invariants_le K h) (Local.extendArc d) := by
  have := finite_weylGroup G
  obtain ⟨e, he⟩ := (toralScalarExtension k K X J Y G (.inl inferInstance)).2
  apply AlgHom.ext
  intro f
  obtain ⟨u, rfl⟩ := e.surjective f
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul r x =>
    rw [show r ⊗ₜ[k] x = r • ((1 : K) ⊗ₜ[k] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
      map_smul, map_smul, he, Local.extendArc_apply]
    exact congrArg (r • ·) (Local.extendArc_apply d (Subalgebra.inclusion (invariants_le k h) x)).symm

/-- At an extended arc the comparison for the root condition respects transfer. -/
theorem arcScalarRoot_transfer (B : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : rootPoints k G ((transferTest k h).obj ((parameterTest d.toRingHom).obj B))) :
    (arcScalarRoot hg d).hom.app B (transferRootPoints h ((parameterTest d.toRingHom).obj B) x) =
      transferRootPoints h ((parameterTest (Local.extendArc d).toRingHom).obj B)
        ((parameterScalarRoot (d.comp (Subalgebra.inclusion (invariants_le k h))).toRingHom
          (Local.transferArc (invariants_le K h) (Local.extendArc d)).toRingHom
          (parameter_transfer _ _ (Local.extendArc_apply d) h) hG).hom.app B x) :=
  parameterScalarRoot_transfer _ _ (Local.extendArc_apply d) hg hG h B x

end Arc
end Langlands.Ngo.Cameral
