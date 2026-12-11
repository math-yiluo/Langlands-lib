import Langlands.Representation.RealReductive.ParabolicRefinementNilradical
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace

/-! # The normalization exponent of a parabolic refinement -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace ParabolicPair

open private adOp_mapsTo_nilradical from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace
open private nilradical_le_lieAlgebra from
  Langlands.Representation.RealReductive.ParabolicRefinementNilradical

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

/-- The spectral parameter of the refinement obtained from the two inducing exponents. -/
def parabolicRefinementParameter (νQ : Q.ComplexDual) (νP : P.ComplexDual) :
    (P.refinement Q).ComplexDual :=
  ((show Q.splitPart →ₗ[ℝ] ℂ from νQ).coprod (show P.splitPart →ₗ[ℝ] ℂ from νP)).comp
    (P.refinementSplitEquiv Q).symm.toLinearMap

@[simp] theorem parabolicRefinementParameter_apply (νQ : Q.ComplexDual) (νP : P.ComplexDual)
    (X : Q.splitPart) (Y : P.splitPart) :
    P.parabolicRefinementParameter Q νQ νP (P.refinementSplitEquiv Q (X, Y)) = νQ X + νP Y :=
  congrArg
    ((show Q.splitPart →ₗ[ℝ] ℂ from νQ).coprod (show P.splitPart →ₗ[ℝ] ℂ from νP))
    ((P.refinementSplitEquiv Q).symm_apply_apply (X, Y))

/-- The restricted-root half-sum of a parabolic refinement adds the two normalization exponents. -/
theorem rho_refinement (X : Q.splitPart) (Y : P.splitPart) :
    (P.refinement Q).rho (P.refinementSplitEquiv Q (X, Y)) = Q.rho X + P.rho Y := by
  let S := P.refinement Q
  let H := P.refinementSplitEquiv Q (X, Y)
  have hX := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le X.2)
  let W : P.leviLieSubalgebra := ⟨(X : 𝔸) + Y, P.leviLie.add_mem
    hX.1 (P.splitPart_le_leviLie Y.2)⟩
  let A := (adOp (H : 𝔸)).restrict (adOp_mapsTo_nilradical S (S.splitLeviInclusion H))
  let B := (adOp (X : 𝔸)).restrict (adOp_mapsTo_nilradical Q (Q.splitLeviInclusion X))
  let C := (adOp (W : 𝔸)).restrict (adOp_mapsTo_nilradical P W)
  let e := P.refinementNilradicalEquiv Q
  have hconj : e.conj (B.prodMap C) = A := by
    apply LinearMap.ext
    intro Z
    obtain ⟨⟨U, V⟩, rfl⟩ := e.surjective Z
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply]
    apply Subtype.ext
    have hU := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp
      (nilradical_le_lieAlgebra Q U.2)).1
    have hzero : adOp (Y : 𝔸) (U : 𝔸) = 0 :=
      sub_eq_zero.mpr ((P.mem_leviLie.mp hU).2 Y Y.2).eq.symm
    change adOp (X : 𝔸) (U : 𝔸) + adOp (W : 𝔸) (V : 𝔸) =
      adOp (H : 𝔸) ((U : 𝔸) + V)
    rw [P.coe_refinementSplitEquiv]
    change adOp (X : 𝔸) (U : 𝔸) + adOp ((X : 𝔸) + Y) (V : 𝔸) =
      adOp ((X : 𝔸) + Y) ((U : 𝔸) + V)
    symm
    calc
      _ = adOp (X : 𝔸) (U : 𝔸) + adOp (Y : 𝔸) (U : 𝔸) +
          adOp ((X : 𝔸) + Y) (V : 𝔸) := by
        simp only [adOp_apply, mul_add, add_mul]
        abel
      _ = _ := by rw [hzero, add_zero]
  have htrace : S.leviNilradicalTrace (S.splitLeviInclusion H) =
      Q.leviNilradicalTrace (Q.splitLeviInclusion X) + P.leviNilradicalTrace W := by
    change LinearMap.trace ℝ S.nilradical A =
      LinearMap.trace ℝ Q.nilradical B + LinearMap.trace ℝ P.nilradical C
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap']
  have hS : S.leviSplitProjection (S.splitLeviInclusion H) = H :=
    Subtype.ext (S.splitProj_of_mem H.2)
  have hQ : Q.leviSplitProjection (Q.splitLeviInclusion X) = X :=
    Subtype.ext (Q.splitProj_of_mem X.2)
  have hP : P.leviSplitProjection W = Y := by
    apply Subtype.ext
    change P.splitProj ((X : 𝔸) + Y) = (Y : 𝔸)
    rw [map_add, hX.2, P.splitProj_of_mem Y.2, zero_add]
  simp only [leviNilradicalTrace_eq, hS, hQ, hP] at htrace
  change S.rho H = Q.rho X + P.rho Y
  linarith

end ParabolicPair

end Langlands.RealReductive
