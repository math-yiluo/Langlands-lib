import Langlands.Representation.RealReductive.ParabolicFiltrationTensor
import Langlands.Representation.RealReductive.ParabolicCenterProjection

/-! # Parabolic filtration by split weights -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra Langlands.Algebra.HarishChandra LieAlgebra LieModule
open scoped TensorProduct
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

/-- A finite splitting for the action of the split component, with the
zero Levi acting on the summands. -/
structure SplitWeightDecomposition (W : ModuleRep.{v,u,w} P.realParabolicPair)
    (ι : Type t) [Fintype ι] where
  weight : ι → P.ComplexDual
  layer : ι → ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair
  proj : ∀ i, W.Space →ₗ[ℂ] (layer i).Space
  incl : ∀ i, (layer i).Space →ₗ[ℂ] W.Space
  sum : ∀ x, ∑ i, incl i (proj i x) = x
  same : ∀ i y, proj i (incl i y) = y
  other : ∀ i j, i ≠ j → ∀ y, proj i (incl j y) = 0
  compact : ∀ i k x, proj i (W.groupAction k x) = (layer i).groupAction k (proj i x)
  levi : ∀ i (X : P.zeroLevi.lieAlgebra) x,
    proj i (W.lieAction (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)) x) =
      (layer i).lieAction (1 ⊗ₜ[ℝ] X) (proj i x)
  split : ∀ i H x, proj i (W.lieAction (P.realParabolicSplitVector H) x) =
    weight i H • proj i x

namespace SplitWeightDecomposition
variable {P} {W : ModuleRep.{v,u,w} P.realParabolicPair} {ι : Type t} [Fintype ι]
  (D : P.SplitWeightDecomposition W ι)

/-- Use the same regular element that determines the nilradical. -/
def height (i : ι) : ℝ := (D.weight i P.regularElement).re

theorem separates (x : W.Space) (hx : ∀ i, D.proj i x = 0) : x = 0 := by
  rw [← D.sum x]
  exact Finset.sum_eq_zero fun i _ => by rw [hx, map_zero]

theorem lie_incl (i : ι) (H : P.splitPart) (y : (D.layer i).Space) :
    W.lieAction (P.realParabolicSplitVector H) (D.incl i y) = D.weight i H • D.incl i y := by
  apply sub_eq_zero.mp
  apply D.separates
  intro j
  rw [map_sub, D.split, map_smul]
  by_cases h : j = i
  · subst j
    exact sub_self _
  · rw [D.other j i h, smul_zero, smul_zero, sub_self]

private theorem proj_raise (i j : ι) (hij : D.height i ≤ D.height j)
    (N : P.complexParabolicLie) {r : ℝ} (hr : 0 < r)
    (hN : ⁅P.realParabolicSplitVector P.regularElement, N⁆ = (r : ℂ) • N)
    (y : (D.layer j).Space) : D.proj i (W.lieAction N (D.incl j y)) = 0 := by
  have h := congrArg (fun a => D.proj i (W.lieAction a (D.incl j y))) hN
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, D.lie_incl, map_smul, map_sub, D.split, map_smul, map_smul,
    LinearMap.smul_apply, map_smul, ← sub_smul] at h
  have hne : D.weight i P.regularElement - D.weight j P.regularElement ≠ (r : ℂ) := by
    intro he
    have he' := congrArg Complex.re he
    rw [Complex.sub_re, Complex.ofReal_re] at he'
    exact hr.not_ge (he' ▸ (sub_nonpos.mpr hij : (D.weight i P.regularElement).re - (D.weight j P.regularElement).re ≤ 0))
  exact (smul_eq_zero.mp (by rw [sub_smul, h, sub_self] :
    (D.weight i P.regularElement - D.weight j P.regularElement - (r : ℂ)) •
      D.proj i (W.lieAction N (D.incl j y)) = 0)).resolve_left (sub_ne_zero.mpr hne)

private theorem proj_nil_incl (i j : ι) (hij : D.height i ≤ D.height j)
    (X : R.lieAlgebra) (hX : (X : A) ∈ P.nilradical) (y : (D.layer j).Space) :
    D.proj i (W.lieAction (P.realParabolicNilVector X hX) (D.incl j y)) = 0 := by
  have hx : X ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := hX
  rw [P.nilradical_eq_map_iwasawaNilpotentSpace,
    Submodule.comap_map_eq_of_injective R.lieAlgebra.toSubmodule.injective_subtype] at hx
  change X ∈ ⨆ μ : {t : ℝ // 0 < t}, (ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val at hx
  suffices ∃ hZ : (X : A) ∈ P.nilradical,
      D.proj i (W.lieAction (P.realParabolicNilVector X hZ) (D.incl j y)) = 0 from this.choose_spec
  refine Submodule.iSup_induction (motive := fun Z : R.lieAlgebra => ∃ hZ : (Z : A) ∈ P.nilradical,
    D.proj i (W.lieAction (P.realParabolicNilVector Z hZ) (D.incl j y)) = 0) _ hx ?_ ?_ ?_
  · intro μ Z hZ
    refine ⟨P.mem_nilradical_of_mem_eigenspace μ.prop hZ,
      D.proj_raise i j hij _ μ.prop ?_ y⟩
    apply Subtype.ext
    change ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie) (1 ⊗ₜ[ℝ] Z) =
      (μ.val : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Z)
    rw [ad_one_tmul_apply]
    exact BaseChangeEigenvectors.baseChange_tmul_eigen (K := ℂ) _ _ 1
      (Module.End.mem_eigenspace_iff.mp hZ)
  · have h0 : ((0 : R.lieAlgebra) : A) ∈ P.nilradical := P.nilradical.zero_mem
    refine ⟨h0, ?_⟩
    rw [show P.realParabolicNilVector 0 h0 = 0 from Subtype.ext (TensorProduct.tmul_zero _ _),
      map_zero, LinearMap.zero_apply, map_zero]
  · rintro Z U ⟨hZ, hz⟩ ⟨hU, hu⟩
    have h : ((Z + U : R.lieAlgebra) : A) ∈ P.nilradical := P.nilradical.add_mem hZ hU
    refine ⟨h, ?_⟩
    rw [show P.realParabolicNilVector (Z + U) h = P.realParabolicNilVector Z hZ +
      P.realParabolicNilVector U hU from Subtype.ext (TensorProduct.tmul_add _ _ _),
      map_add, LinearMap.add_apply, map_add, hz, hu, add_zero]

theorem proj_nil (i : ι) (x : W.Space) (hx : ∀ j, D.height j < D.height i → D.proj j x = 0)
    (X : R.lieAlgebra) (hX : (X : A) ∈ P.nilradical) :
    D.proj i (W.lieAction (P.realParabolicNilVector X hX) x) = 0 := by
  rw [← D.sum x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_ge (D.height j) (D.height i) with hj | hj
  · rw [hx j hj, map_zero, map_zero, map_zero]
  · exact D.proj_nil_incl i j hj X hX _

/-- The shift by minus rho compensates for normalized induction in the layer. -/
def filtration : P.CoefficientFiltration W ι where
  height := D.height
  parameter i := D.weight i - ComplexDual.ofReal P P.rho
  layer := D.layer
  proj := D.proj
  separates := D.separates
  compact i x _ k := D.compact i k x
  lie := by
    intro i x hx a
    let μ := D.weight i - ComplexDual.ofReal P P.rho
    let S : Submodule ℂ P.complexParabolicLie := {
      carrier := {b | D.proj i (W.lieAction b x) =
        P.realParabolicCoefficientLie (D.layer i) μ b (D.proj i x)}
      zero_mem' := by simp
      add_mem' := by
        intro b c hb hc
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hb hc ⊢
        rw [hb, hc]
      smul_mem' := by
        intro z b hb
        simp only [Set.mem_ofPred_eq, map_smul, LinearMap.smul_apply] at hb ⊢
        rw [hb] }
    refine P.complexParabolicLie_le_of_directions S ?_ ?_ ?_ a
    · intro X
      exact (D.levi i X x).trans
        (P.realParabolicCoefficientLie_zeroLevi (D.layer i) μ X (D.proj i x)).symm
    · intro H
      refine (D.split i H x).trans ?_
      rw [P.realParabolicCoefficientLie_split]
      change _ = (D.weight i H - (P.rho H : ℂ) + (P.rho H : ℂ)) • D.proj i x
      rw [sub_add_cancel]
    · intro X hX
      exact (D.proj_nil i x hx X hX).trans
        (P.realParabolicCoefficientLie_nil (D.layer i) μ X hX (D.proj i x)).symm

/-- Every vector of a layer lifts to the corresponding level. -/
theorem filtration_lift (i : ι) (y : (D.filtration.layer i).Space) :
    ∃ x ∈ D.filtration.level i, D.filtration.proj i x = y := by
  refine ⟨D.incl i y, ?_, D.same i y⟩
  intro j hj
  exact D.other j i (ne_of_apply_ne D.height hj.ne) y

end SplitWeightDecomposition
end Langlands.RealReductive.ParabolicPair
