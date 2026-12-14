import Langlands.Representation.RealReductive.CentralMatrixCoordinatesStatement
import Langlands.Representation.RealReductive.CartanDescentPolar
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Algebra.AdjointCentralizerBaseChange
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Matrix coordinates on the complex center -/

open Module Langlands.Algebra IsPositiveAdjointForm
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CentralCoord
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

local notation "V" => ℂ ⊗[ℝ] A
local notation "ι" => Fin (finrank ℂ V)

private def ρ : A →ₐ[ℝ] Module.End ℂ V :=
  (Module.End.baseChangeHom ℝ ℂ A).comp (Algebra.lmul ℝ A)

private def entry (b : Basis ι ℂ V) (i j : ι) : A →ₗ[ℝ] ℂ where
  toFun a := b.repr (ρ a (b j)) i
  map_add' a b' := by simp
  map_smul' r a := by rw [map_smul, LinearMap.smul_apply, LinearMapClass.map_smul_of_tower, Finsupp.smul_apply]; rfl

omit [FiniteDimensional ℝ A] in
private theorem matrix_mul (b : Basis ι ℂ V) (a c : A) (i j : ι) :
    entry b i j (a * c) = ∑ k, entry b i k a * entry b k j c := by
  have h := LinearMap.toMatrix_mul b (ρ a) (ρ c)
  rw [← map_mul] at h
  have he := (congrArg (fun M => M i j) h).trans Matrix.mul_apply
  simp only [LinearMap.toMatrix_apply] at he
  exact he

private theorem lower_bound (b : Basis ι ℂ V) (g : Aˣ) (j : ι) :
    ∃ i, 1 ≤ (finrank ℂ V : ℝ) * ‖entry b j i (g⁻¹).val‖ * ‖entry b i j g.val‖ := by
  let u (i : ι) := entry b j i (g⁻¹).val * entry b i j g.val
  have he : ∑ i, u i = 1 := by
    unfold u
    rw [← matrix_mul, Units.inv_mul]
    change b.repr (ρ (1 : A) (b j)) j = 1
    simp
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => ‖u k‖) ⟨j,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    (1 : ℝ) = ‖∑ k, u k‖ := by rw [he, norm_one]
    _ ≤ ∑ k, ‖u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, ‖u i‖ := Finset.sum_le_sum hi
    _ = _ := by simp [u, mul_assoc]

variable [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
local notation "Zr" => LieAlgebra.center ℝ R.lieAlgebra
local notation "L" => R.complexLieAlgebra

private theorem center_commutes (X : Zr) (Y : R.lieAlgebra) :
    Commute ((X.val : R.lieAlgebra) : A) (Y : A) := by
  have hz := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X.val).mp X.property Y
  exact (sub_eq_zero.mp (show (Y : A) * (X.val : A) - (X.val : A) * (Y : A) = 0 from congrArg Subtype.val hz)).symm

private theorem center_basis : ∃ b : Basis ι ℂ V, ∀ (X : Zr) (j : ι),
    ∃ c : ℂ, ρ ((X.val : R.lieAlgebra) : A) (b j) = c • b j := by
  classical
  let f (X : Zr) := ρ ((X.val : R.lieAlgebra) : A)
  have hc : Pairwise fun X Y => Commute (f X) (f Y) := fun X Y _ =>
    (center_commutes R X Y.val).map ρ
  have hs (X : Zr) : (f X).IsSemisimple := by
    exact isSemisimple_baseChange (A := ℂ) _ (R.isSemisimple_lmul_of_normal
      (center_commutes R X (R.daggerLie X.val)))
  have hmax (X : Zr) : ⨆ μ : ℂ, (f X).maxGenEigenspace μ = ⊤ := by
    simp_rw [(hs X).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact (hs X).iSup_eigenspace_eq_top
  have hspan := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f hc hmax
  simp_rw [(hs _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hspan
  let s : Set V := ⋃ χ : Zr → ℂ, ↑(⨅ X, (f X).eigenspace (χ X))
  have he : Submodule.span ℂ s = ⊤ := by
    simpa only [s, Submodule.span_iUnion, Submodule.span_eq] using hspan
  obtain ⟨t, ht, hts, hindep⟩ := exists_linearIndependent ℂ s
  let b : Basis t ℂ V := Basis.mk hindep (by rw [Subtype.range_coe, hts, he])
  let e := b.indexEquiv (finBasis ℂ V)
  refine ⟨b.reindex e, ?_⟩
  intro X j
  rw [Basis.reindex_apply, Basis.mk_apply]
  obtain ⟨χ,hχ⟩ := Set.mem_iUnion.mp (show (↑(e.symm j) : V) ∈ s from ht (e.symm j).property)
  exact ⟨χ X, Module.End.mem_eigenspace_iff.mp ((iInf_le (fun Z => (f Z).eigenspace (χ Z)) X) hχ)⟩

private theorem center_parts {Z : L} (hZ : Z ∈ LieAlgebra.center ℂ L) :
    ∃ U V' : Zr, Z = (1 : ℂ) ⊗ₜ[ℝ] U.val + Complex.I ⊗ₜ[ℝ] V'.val := by
  have h (x : R.lieAlgebra) : ⁅(1 : ℂ) ⊗ₜ[ℝ] x, Z⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℂ L L _).mp hZ _
  refine ⟨⟨reTensor R.lieAlgebra Z,?_⟩,⟨imTensor R.lieAlgebra Z,?_⟩,
    (one_tmul_re_add_I_tmul_im Z).symm⟩
  · apply (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mpr
    intro x
    rw [← reTensor_tmul_lie, h, map_zero]
  · apply (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mpr
    intro x
    rw [← imTensor_tmul_lie, h, map_zero]


private def μ (b : Basis ι ℂ V) (j : ι) : Dual ℂ L :=
  ((entry b j j).comp R.lieAlgebra.toSubmodule.subtype).liftBaseChange ℂ

private theorem central_action (b : Basis ι ℂ V)
    (hb : ∀ (X : Zr) (j : ι), ∃ c : ℂ, ρ ((X.val : R.lieAlgebra) : A) (b j) = c • b j)
    (j : ι) {Z : L} (hZ : Z ∈ LieAlgebra.center ℂ L) :
    (ρ.toLinearMap.comp R.lieAlgebra.toSubmodule.subtype).liftBaseChange ℂ Z (b j) =
      (μ R b j Z : ℂ) • b j := by
  have aux (X : Zr) (c : ℂ) :
      (ρ.toLinearMap.comp R.lieAlgebra.toSubmodule.subtype).liftBaseChange ℂ (c ⊗ₜ[ℝ] X.val) (b j) =
      (μ R b j (c ⊗ₜ[ℝ] X.val) : ℂ) • b j := by
    obtain ⟨d,hd⟩ := hb X j
    have he : entry b j j (X.val : A) = d := by
      change b.repr (ρ (X.val : A) (b j)) j = d
      rw [hd, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [μ, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply]
    change c • (ρ (X.val : A) (b j)) = (c • entry b j j (X.val : A)) • b j
    rw [hd, he, smul_smul, smul_eq_mul]
  obtain ⟨U,W,rfl⟩ := center_parts R hZ
  rw [map_add, LinearMap.add_apply, aux U, aux W, map_add, add_smul]

private theorem separates (b : Basis ι ℂ V)
    (hb : ∀ (X : Zr) (j : ι), ∃ c : ℂ, ρ ((X.val : R.lieAlgebra) : A) (b j) = c • b j)
    {Z : L} (hZ : Z ∈ LieAlgebra.center ℂ L)
    (hz : ∀ j, μ R b j Z = 0) : Z = 0 := by
  have hzero : (ρ.toLinearMap.comp R.lieAlgebra.toSubmodule.subtype).liftBaseChange ℂ Z = 0 := by
    apply b.ext
    intro j
    rw [central_action R b hb j hZ, hz j, zero_smul, LinearMap.zero_apply]
  obtain ⟨U,W,rfl⟩ := center_parts R hZ
  have hz' := LinearMap.congr_fun hzero ((1 : ℂ) ⊗ₜ[ℝ] (1 : A))
  rw [map_add, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.add_apply, one_smul, LinearMap.smul_apply, LinearMap.zero_apply] at hz'
  change (1 : ℂ) ⊗ₜ[ℝ] ((U.val : A) * 1) + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((W.val : A) * 1)) = 0 at hz'
  rw [mul_one, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hz'
  have hu : U.val = 0 := Subtype.ext (by simpa using congrArg (reTensor A) hz')
  have hw : W.val = 0 := Subtype.ext (by simpa using congrArg (imTensor A) hz')
  simp [hu, hw]

private theorem translated (b : Basis ι ℂ V)
    (hb : ∀ (X : Zr) (j : ι), ∃ c : ℂ, ρ ((X.val : R.lieAlgebra) : A) (b j) = c • b j)
    (i j : ι) (a : A) (Z : L) (hZ : Z ∈ LieAlgebra.center ℂ L) :
    ((entry b i j).comp ((LinearMap.mulLeft ℝ a).comp R.lieAlgebra.toSubmodule.subtype)).liftBaseChange
      ℂ Z = entry b i j a * μ R b j Z := by
  have aux (W : L) :
      ((entry b i j).comp ((LinearMap.mulLeft ℝ a).comp R.lieAlgebra.toSubmodule.subtype)).liftBaseChange
        ℂ W = b.repr (ρ a ((ρ.toLinearMap.comp R.lieAlgebra.toSubmodule.subtype).liftBaseChange ℂ W (b j))) i := by
    induction W using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, map_add,
        Finsupp.add_apply, hx, hy]
    | tmul c x =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
        map_smul, map_smul, Finsupp.smul_apply]
      change c • b.repr (ρ (a * (x : A)) (b j)) i = c • b.repr (ρ a (ρ (x : A) (b j))) i
      rw [map_mul, Module.End.mul_apply]
  rw [aux, central_action R b hb j hZ, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

end CentralCoord
open CentralCoord

/-- Use a simultaneous eigenbasis of the real center on the complexified ambient algebra. -/
theorem centralMatrixCoordinates {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CentralMatrixCoordinatesStatement R := by
  obtain ⟨b,hb⟩ := center_basis R
  exact ⟨entry b, μ R b, fun _ => separates R b hb, translated R b hb, lower_bound b⟩

end Langlands.RealReductive
