import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.RealCartanInverseCayley

/-! # The split component after one inverse Cayley transform -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private daggerLie_rootKernel
  from Langlands.Representation.RealReductive.RealCartanInverseCayley

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The real part of a Cartan root restricted to the split part of the Cartan. -/
def cartanSplitRoot (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ) :
    Module.Dual ℝ ↥(h.toSubmodule ⊓ R.pSpace) where
  toFun X := (α ⟨X.1, X.2.1⟩).re
  map_add' X Y := by
    change (α ((⟨X.1, X.2.1⟩ : h) + ⟨Y.1, Y.2.1⟩)).re = _
    rw [map_add, Complex.add_re]
  map_smul' c X := by
    change (α (c • (⟨X.1, X.2.1⟩ : h))).re = _
    rw [map_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul, RingHom.id_apply]

@[simp] theorem cartanSplitRoot_apply (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ)
    (X : ↥(h.toSubmodule ⊓ R.pSpace)) : R.cartanSplitRoot h α X = (α ⟨X.1, X.2.1⟩).re := rfl

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

/-- The split part after an inverse Cayley transform is the root kernel within
the previous split part. -/
theorem inverseCayleyCartan_splitPart (hh : R.IsThetaStableCartan h) :
    (P.inverseCayleyCartan hh.1).toSubmodule ⊓ R.pSpace =
      (LinearMap.ker (R.cartanSplitRoot h α)).map (h.toSubmodule ⊓ R.pSpace).subtype := by
  ext X
  constructor
  · rintro ⟨hX, hp⟩
    obtain ⟨Z, hZ, c, he⟩ := (P.mem_inverseCayleyCartan hh.1 X).mp hX
    let W : h := ⟨R.daggerLie Z, daggerLie_mem_of_isThetaStableCartan hh _ Z.property⟩
    have hW : (α W).re = 0 := daggerLie_rootKernel P hh Z hZ
    let Y : h := (2 : ℝ)⁻¹ • (Z + W)
    have hY : (α Y).re = 0 := by
      simp [Y, Complex.real_smul, Complex.mul_re, hZ, hW]
    have hd : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp hp)
    have hYX : (Y : R.lieAlgebra) = X := calc
      (Y : R.lieAlgebra) = (2 : ℝ)⁻¹ • (X + R.daggerLie X) := by
        change (2 : ℝ)⁻¹ • ((Z : R.lieAlgebra) + R.daggerLie Z) = _
        rw [he, map_add, map_smul, P.daggerLie_compactDirection, smul_neg]
        congr 1
        abel
      _ = X := by rw [hd]; module
    let y : ↥(h.toSubmodule ⊓ R.pSpace) := ⟨Y, Y.property, by rwa [hYX]⟩
    exact ⟨y, LinearMap.mem_ker.mpr hY, hYX⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨(P.mem_inverseCayleyCartan hh.1 _).mpr ⟨⟨Y.1, Y.2.1⟩, hY, 0, by simp⟩, Y.2.2⟩

include P in
/-- The real-root restriction is onto since the coroot belongs to the split
part and has root value `2`. -/
theorem cartanSplitRoot_surjective : Function.Surjective (R.cartanSplitRoot h α) := by
  have hp : (P.coroot : R.lieAlgebra) ∈ R.pSpace :=
    R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)
  let H : ↥(h.toSubmodule ⊓ R.pSpace) := ⟨P.coroot, P.coroot.property, hp⟩
  have hH : R.cartanSplitRoot h α H = 2 := P.coroot_value
  intro x
  refine ⟨(x / 2) • H, ?_⟩
  rw [map_smul, hH, smul_eq_mul]
  ring

/-- A single inverse Cayley transform removes exactly one split dimension. -/
theorem finrank_inverseCayleyCartan_splitPart (hh : R.IsThetaStableCartan h) :
    Module.finrank ℝ ↥((P.inverseCayleyCartan hh.1).toSubmodule ⊓ R.pSpace) + 1 =
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) := by
  rw [P.inverseCayleyCartan_splitPart hh, Submodule.finrank_map_subtype_eq]
  have hr := LinearMap.finrank_range_add_finrank_ker (R.cartanSplitRoot h α)
  rw [LinearMap.range_eq_top.mpr P.cartanSplitRoot_surjective, finrank_top,
    Module.finrank_self, add_comm] at hr
  exact hr

include P in
/-- The transformed Cartan supplies a cuspidal parabolic whose split component
is the original split component restricted to the root kernel. -/
theorem exists_cuspidalParabolic_inverseCayley (hh : R.IsThetaStableCartan h) :
    ∃ Q : ParabolicPair R, Q.IsCuspidal ∧ Q.splitPart =
      (LinearMap.ker (R.cartanSplitRoot h α)).map
        (R.lieAlgebra.toSubmodule.subtype.comp (h.toSubmodule ⊓ R.pSpace).subtype) := by
  have hc := P.isThetaStableCartan_inverseCayleyCartan hh
  obtain ⟨X, hp, hreg⟩ := exists_cartan_splitRegular hc
  obtain ⟨Q, hQ, _, hsplit⟩ := exists_cuspidalParabolic_of_cartan_splitRegular hc hp hreg
  exact ⟨Q, hQ, by rw [hsplit, P.inverseCayleyCartan_splitPart hh, Submodule.map_comp]⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
