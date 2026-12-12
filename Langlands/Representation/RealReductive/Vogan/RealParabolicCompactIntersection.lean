import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactPair
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Representation.RealReductive.IwasawaHeightFlow

/-!
# The compact Lie algebra of the real parabolic pair

The compact Lie algebra of the zero Levi maps onto the intersection
of the complex parabolic and compact Lie algebras.
-/

open scoped TensorProduct
open Langlands.Algebra.IsPositiveAdjointForm

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra

private theorem exists_zeroLevi_of_real_compact (X : R.lieAlgebra)
    (hX : (X : 𝔸) ∈ P.parabolicSubalgebra) (hK : X ∈ R.realKAlgebra) :
    ∃ Y : P.zeroLevi.lieAlgebra, Y ∈ P.zeroLevi.realKAlgebra ∧ P.zeroLeviLieMap hz Y = X := by
  have hD := R.mem_realKAlgebra.mp hK
  have hL : (X : 𝔸) ∈ P.leviLie := by
    apply P.mem_leviLie_of_mem_parabolicSubalgebra hX
    rw [hD]
    exact P.parabolicSubalgebra.neg_mem hX
  have hM : X ∈ P.zeroLeviLieAlgebra := by
    apply (P.mem_zeroLeviLieAlgebra X).mpr
    intro H hH
    refine ⟨((P.mem_leviLie.mp hL).2 H hH).eq, ?_⟩
    rw [traceForm_comm]
    exact R.traceForm_eq_zero_of_dagger (P.dagger_eq H hH) hD
  let Y : P.zeroLevi.lieAlgebra := ⟨X.val, (hz 𝔸 G R P X.val).mpr ⟨X.prop, hM⟩⟩
  exact ⟨Y, P.zeroLevi.mem_realKAlgebra.mpr hD, Subtype.ext rfl⟩

private theorem compact_complexification :
    R.kAlgebra = R.realKAlgebra.complexification := by
  apply LieSubalgebra.toSubmodule_injective
  rw [R.kAlgebra_toSubmodule]
  rfl

/-- In the real parabolic construction the embedded compact Lie algebra is
the intersection of the parabolic and ambient compact Lie algebras. -/
def RealParabolicCompactIntersectionStatement : Prop :=
  P.realParabolicIntermediatePair.kAlgebra = P.complexParabolicLie ⊓ R.kAlgebra

theorem realParabolicCompactIntersection : P.RealParabolicCompactIntersectionStatement := by
  unfold RealParabolicCompactIntersectionStatement
  apply le_antisymm
  · intro X hX
    obtain ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩ := hX
    exact ⟨(P.complexParabolicZeroLeviInclusion Z).prop,
      P.complexParabolicZeroLeviInclusion_mem_compact hZ⟩
  · intro X hX
    obtain ⟨hP, hK⟩ := hX
    obtain ⟨U, V, hUV⟩ := (P.realParabolicLie.mem_complexification_iff _).mp hP
    rw [compact_complexification] at hK
    obtain ⟨S, T, hST⟩ := (R.realKAlgebra.mem_complexification_iff _).mp hK
    have hU : (U : R.lieAlgebra) = S := by
      simpa only [map_add, reTensor_tmul, Complex.one_re, one_smul,
        Complex.I_re, zero_smul, add_zero] using
        congrArg (reTensor R.lieAlgebra) (hUV.symm.trans hST)
    have hV : (V : R.lieAlgebra) = T := by
      simpa only [map_add, imTensor_tmul, Complex.one_im, zero_smul,
        Complex.I_im, one_smul, zero_add] using
        congrArg (imTensor R.lieAlgebra) (hUV.symm.trans hST)
    obtain ⟨Y, hY, hY'⟩ := P.exists_zeroLevi_of_real_compact U U.prop (hU.symm ▸ S.prop)
    obtain ⟨Z, hZ, hZ'⟩ := P.exists_zeroLevi_of_real_compact V V.prop (hV.symm ▸ T.prop)
    let M : P.zeroLevi.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] Y + Complex.I ⊗ₜ[ℝ] Z
    have hM : M ∈ P.zeroLevi.kAlgebra := by
      rw [← LieSubalgebra.mem_toSubmodule, RealReductiveGroup.kAlgebra_toSubmodule]
      exact Submodule.add_mem _ (Submodule.tmul_mem_baseChange_of_mem _ hY)
        (Submodule.tmul_mem_baseChange_of_mem _ hZ)
    refine ⟨P.complexParabolicZeroLeviInclusion M, ⟨M, hM, rfl⟩, ?_⟩
    change (P.complexParabolicZeroLeviInclusion M).val = X
    dsimp only [M]
    rw [map_add]
    change (P.complexParabolicZeroLeviInclusion ((1 : ℂ) ⊗ₜ[ℝ] Y)).val +
      (P.complexParabolicZeroLeviInclusion (Complex.I ⊗ₜ[ℝ] Z)).val = X
    rw [coe_complexParabolicZeroLeviInclusion_tmul, coe_complexParabolicZeroLeviInclusion_tmul,
      hY', hZ', ← hUV]

#check RealParabolicCompactIntersectionStatement

end Langlands.RealReductive.ParabolicPair
