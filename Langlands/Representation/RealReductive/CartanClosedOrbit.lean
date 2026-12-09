import Langlands.Representation.RealReductive.LieAlgebraConjugationSlice
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Topology.Algebra.Polynomial

/-! # Closed adjoint orbits of semisimple Lie algebra elements -/

noncomputable section

set_option autoImplicit false

open Filter Polynomial
open scoped Topology

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

section PolynomialRoots

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- In the commutant of a root of a separable polynomial, that root is isolated. -/
theorem eventually_eq_of_commute_aeval_eq_zero (x : A) {p : ℝ[X]} (hp : p.Separable)
    (hx : aeval x p = 0) :
    ∀ᶠ y in 𝓝 x, Commute x y → aeval y p = 0 → y = x := by
  let B := Algebra.adjoin ℝ ({x} : Set A)
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.property b.property) }
  let xB : B := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let P := p.map (algebraMap ℝ B)
  have hroot : P.IsRoot xB := by
    change P.eval xB = 0
    rw [show P.eval xB = aeval xB p from eval_map_algebraMap p xB]
    apply Subtype.ext
    change B.val (aeval xB p) = B.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact hx
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hroot)
  have hQeval : Q.eval xB = P.derivative.eval xB := by
    rw [hQ, derivative_mul]
    simp
  have hunit : IsUnit (Q.eval xB) := by
    obtain ⟨a, b, hab⟩ := (separable_def' P).mp hp.map
    have he := congrArg (fun q : B[X] => q.eval xB) hab
    have hr : P.eval xB = 0 := hroot
    simp only [eval_add, eval_mul, eval_one, hr, mul_zero, zero_add, ← hQeval] at he
    exact ⟨⟨Q.eval xB, b.eval xB, (mul_comm _ _).trans he, he⟩, rfl⟩
  have hunitA : IsUnit (Q.eval₂ B.val.toRingHom x) := by
    have he : Q.eval₂ B.val.toRingHom x = B.val (Q.eval xB) :=
      eval₂_at_apply B.val.toRingHom xB
    rw [he]
    exact hunit.map B.val.toRingHom
  have hnear : ∀ᶠ y in 𝓝 x, IsUnit (Q.eval₂ B.val.toRingHom y) :=
    (Q.continuous_eval₂ B.val.toRingHom).continuousAt.eventually_mem
      (Units.isOpen.mem_nhds hunitA)
  filter_upwards [hnear] with y hy hxy hyp
  have hcoeff (k : ℕ) : Commute (B.val (Q.coeff k)) y :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (Q.coeff k).property hxy.symm).symm
  have hP : P.eval₂ B.val.toRingHom y = 0 := by
    change (p.map (algebraMap ℝ B)).eval₂ B.val.toRingHom y = 0
    rw [eval₂_map]
    exact hyp
  have he : (y - x) * Q.eval₂ B.val.toRingHom y = 0 := by
    rw [hQ, eval₂_mul_noncomm _ _ hcoeff, eval₂_sub, eval₂_X, eval₂_C] at hP
    exact hP
  obtain ⟨u, hu⟩ := hy
  rw [← hu] at he
  apply sub_eq_zero.mp
  have hz := congrArg (fun a : A => a * (↑u⁻¹ : A)) he
  simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using hz

end PolynomialRoots

section AdjointOrbit

open LieAlgebra Module

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The orbit of a Lie algebra element under the adjoint action of the group. -/
def lieAlgebraAdjointOrbit (X : R.lieAlgebra) : Set R.lieAlgebra :=
  Set.range fun g : G => R.adjoint g X

private theorem aeval_adjoint_eq_zero_iff (g : G) (X : R.lieAlgebra) (p : ℝ[X]) :
    aeval ((R.adjoint g X : R.lieAlgebra) : A) p = 0 ↔ aeval (X : A) p = 0 := by
  let c := MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct (R.toUnits g))
  have he : c (X : A) = ((R.adjoint g X : R.lieAlgebra) : A) := by
    rw [R.coe_adjoint_apply]
    rfl
  rw [← he, aeval_algHom_apply]
  exact map_eq_zero_iff c c.injective

private theorem isSemisimple_ad_of_separable_aeval_eq_zero (X : R.lieAlgebra)
    {p : ℝ[X]} (hp : p.Separable) (hX : aeval (X : A) p = 0) :
    (ad ℝ R.lieAlgebra X).IsSemisimple := by
  have hl : (Algebra.lmul ℝ A (X : A)).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
    rw [aeval_algHom_apply, hX, map_zero]
  have hr : Module.End.IsSemisimple (LinearMap.mulRight ℝ (X : A)) := by
    let c := (MulOpposite.opLinearEquiv ℝ (M := A)).symm.conjAlgEquiv ℝ
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
    change aeval (c (Algebra.lmul ℝ Aᵐᵒᵖ (MulOpposite.op (X : A)))) p = 0
    rw [aeval_algHom_apply, aeval_algHom_apply, aeval_op_apply, hX, MulOpposite.op_zero,
      map_zero, map_zero]
  have hs : (ad ℝ A (X : A)).IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right _ _) hl hr
  have hw : R.lieAlgebra.toSubmodule ∈ (ad ℝ A (X : A)).invtSubmodule :=
    fun _ hY => R.lieAlgebra.lie_mem X.property hY
  exact hs.restrict hw

private theorem isCompl_range_ker_of_isSemisimple {M : Type*} [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] (f : End ℝ M) (hf : f.IsSemisimple) :
    IsCompl (LinearMap.range f) (LinearMap.ker f) := by
  have hk : LinearMap.ker f ∈ f.invtSubmodule := fun a h => by
    change f a ∈ LinearMap.ker f
    rw [LinearMap.mem_ker.mp h]
    exact (LinearMap.ker f).zero_mem
  obtain ⟨Q, hQ, hc⟩ := Module.End.isSemisimple_iff.mp hf _ hk
  have hr : LinearMap.range f ≤ Q := by
    rintro _ ⟨Y, rfl⟩
    have hY : Y ∈ LinearMap.ker f ⊔ Q := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hY
    rw [map_add, LinearMap.mem_ker.mp hU, zero_add]
    exact hQ hV
  exact (Submodule.isCompl_iff_disjoint _ _ f.finrank_range_add_finrank_ker.ge).mpr
    (hc.disjoint.symm.mono_left hr)

private theorem eventually_mem_adjointOrbit_of_aeval_eq_zero (X : R.lieAlgebra)
    {p : ℝ[X]} (hp : p.Separable) (hX : aeval (X : A) p = 0) :
    ∀ᶠ Y : R.lieAlgebra in 𝓝 X, aeval (Y : A) p = 0 → Y ∈ R.lieAlgebraAdjointOrbit X := by
  let D := ad ℝ R.lieAlgebra X
  have hc := isCompl_range_ker_of_isSemisimple D
    (R.isSemisimple_ad_of_separable_aeval_eq_zero X hp hX)
  obtain ⟨e, h0, he⟩ := R.exists_lieAlgebraConjugationSlice_chart X hc
  have he0 : e 0 = X := (he h0).trans (R.lieAlgebraConjugationSlice_zero X)
  have htarget : X ∈ e.target :=
    (congrArg (fun y : R.lieAlgebra => y ∈ e.target) he0).mp (e.map_source h0)
  have hxinv : e.symm X = 0 := (congrArg (fun y : R.lieAlgebra => e.symm y) he0).symm.trans
    (e.left_inv h0)
  let v (Y : R.lieAlgebra) : A := (X : A) + ((e.symm Y).2 : R.lieAlgebra)
  have hv : ContinuousAt v X :=
    continuousAt_const.add (continuous_subtype_val.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (continuous_snd.continuousAt.comp
        (e.continuousAt_symm htarget))))
  have hvX : v X = (X : A) := by
    rw [show v X = (X : A) + ((e.symm X).2 : R.lieAlgebra) from rfl, hxinv]
    exact add_zero _
  have htendsto : Tendsto v (𝓝 X) (𝓝 (X : A)) := hvX ▸ hv.tendsto
  filter_upwards [e.open_target.mem_nhds htarget,
    htendsto.eventually (eventually_eq_of_commute_aeval_eq_zero (X : A) hp hX)]
    with Y hY hiso hYp
  let z := e.symm Y
  have hslice : R.lieAlgebraConjugationSlice X z = Y :=
    (he (e.map_target hY)).symm.trans (e.right_inv hY)
  let g := R.exp (-(z.1 : R.lieAlgebra))
  have haz : R.adjoint g (X + (z.2 : R.lieAlgebra)) = Y := hslice
  have hvp : aeval (v Y) p = 0 :=
    (R.aeval_adjoint_eq_zero_iff g (X + z.2) p).mp (by rwa [haz])
  have hz : Commute (X : A) ((z.2 : R.lieAlgebra) : A) := by
    have hb := congrArg (fun U : R.lieAlgebra => (U : A)) (LinearMap.mem_ker.mp z.2.property)
    exact sub_eq_zero.mp hb
  have hV : X + (z.2 : R.lieAlgebra) = X :=
    Subtype.ext (hiso ((Commute.refl (X : A)).add_right hz) hvp)
  exact ⟨g, hV ▸ haz⟩

private theorem adjointOrbit_eq_of_mem {X Y : R.lieAlgebra}
    (hY : Y ∈ R.lieAlgebraAdjointOrbit X) :
    R.lieAlgebraAdjointOrbit Y = R.lieAlgebraAdjointOrbit X := by
  obtain ⟨g, rfl⟩ := hY
  ext Z
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    change R.adjoint (h * g) X = R.adjoint h (R.adjoint g X)
    rw [map_mul, LinearEquiv.mul_apply]
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change R.adjoint (h * g⁻¹) (R.adjoint g X) = R.adjoint h X
    rw [map_mul, map_inv, LinearEquiv.mul_apply]
    exact congrArg (R.adjoint h) ((R.adjoint g).symm_apply_apply X)

/-- The adjoint orbit of a Lie algebra element annihilated by a separable polynomial is closed. -/
theorem isClosed_lieAlgebraAdjointOrbit_of_separable (X : R.lieAlgebra)
    {p : ℝ[X]} (hp : p.Separable) (hX : aeval (X : A) p = 0) :
    IsClosed (R.lieAlgebraAdjointOrbit X) := by
  let S : Set R.lieAlgebra := {Y | aeval (Y : A) p = 0}
  have hS : IsClosed S :=
    isClosed_eq (p.continuous_aeval.comp continuous_subtype_val) continuous_const
  let T : Set S := Subtype.val ⁻¹' (R.lieAlgebraAdjointOrbit X)
  have hT : IsClosed T := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro Y hY
    have ht := continuous_subtype_val.continuousAt (x := Y)
    filter_upwards [ht.tendsto.eventually
      (R.eventually_mem_adjointOrbit_of_aeval_eq_zero (Y : R.lieAlgebra) hp Y.property)]
      with Z hZ
    intro hZX
    apply hY
    have hYo : (Y : R.lieAlgebra) ∈ R.lieAlgebraAdjointOrbit (Y : R.lieAlgebra) :=
      ⟨1, by change R.adjoint 1 Y = Y; simp⟩
    rw [← R.adjointOrbit_eq_of_mem (hZ Z.property), R.adjointOrbit_eq_of_mem hZX] at hYo
    exact hYo
  have he : Subtype.val '' T = R.lieAlgebraAdjointOrbit X := by
    ext Y
    refine ⟨fun ⟨Z, hZ, hZY⟩ => hZY ▸ hZ, ?_⟩
    rintro ⟨g, rfl⟩
    exact ⟨⟨R.adjoint g X, (R.aeval_adjoint_eq_zero_iff g X p).mpr hX⟩, ⟨g, rfl⟩, rfl⟩
  rw [← he]
  exact hS.isClosedMap_subtype_val T hT

/-- Semisimplicity of left multiplication suffices for closedness of the adjoint orbit. -/
theorem isClosed_lieAlgebraAdjointOrbit_of_isSemisimple (X : R.lieAlgebra)
    (hX : (Algebra.lmul ℝ A (X : A)).IsSemisimple) :
    IsClosed (R.lieAlgebraAdjointOrbit X) := by
  apply R.isClosed_lieAlgebraAdjointOrbit_of_separable X
    (PerfectField.separable_iff_squarefree.mpr hX.minpoly_squarefree)
  apply Algebra.lmul_injective (R := ℝ) (A := A)
  rw [← aeval_algHom_apply, map_zero]
  exact minpoly.aeval _ _

end AdjointOrbit

end Langlands.RealReductive.RealReductiveGroup
