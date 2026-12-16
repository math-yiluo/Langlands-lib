import Langlands.Algebra.HarishChandra.MirrorVermaCharacter
import Langlands.Representation.RealReductive.CartanLeviSplitting
import Langlands.Representation.RealReductive.CartanCharacterPullback
import Langlands.Representation.RealReductive.ParabolicParameterComparison

/-! # Inducing Cartan characters on all Cartan splittings -/

noncomputable section
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.LinearLieGroup
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}

/-- The condition on real exponents is equivalent to the mirror Verma parameter
condition on the complex-linear extension. -/
theorem representsCartanCharacter_iff_parameter (hh : R.IsCartanSubalgebra H)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (L : H →ₗ[ℝ] ℂ) :
    R.RepresentsCartanCharacter hh χ L ↔
      IsHarishChandraParameter (complexifiedLieSubalgebra H) (R.complexCartanForm L) χ := by
  unfold RealReductiveGroup.RepresentsCartanCharacter
  rw [R.cartanSliceParameterCharacter_eq_complex]
  have hc := R.isSplitCartan_complexified splitCartanOfReductive H hh
  constructor
  · intro he
    rw [← he]
    obtain ⟨B⟩ := hc.nonempty_weightBasis
    obtain ⟨X,hX⟩ := B.exists_isRealRegular
    exact ⟨B,X,hX,sub_mem_vermaIdeal_parameter hc hX B _⟩
  · rintro ⟨B,X,hX,hp⟩
    apply AlgHom.ext
    intro z
    exact eq_of_sub_mem_vermaIdeal hc hX _ _
      (sub_mem_vermaIdeal_parameter hc hX B (R.complexCartanForm L) z) (hp z)

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- On every Cartan sum, adding the split exponent to a representative of the
inducing infinitesimal character gives a representative of the ambient one. -/
def InducesCartanCharacter (ν : P.ComplexDual) (ξ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ ⦃T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra⦄ ⦃H : LieSubalgebra ℝ R.lieAlgebra⦄
    ⦃e : (P.splitPart × T) ≃ₗ[ℝ] H⦄, P.IsCartanLeviSplitting e →
    ∀ (ht : P.zeroLevi.IsCartanSubalgebra T) (hh : R.IsCartanSubalgebra H)
      {l : T →ₗ[ℝ] ℂ} {L : H →ₗ[ℝ] ℂ}, P.zeroLevi.RepresentsCartanCharacter ht ξ l →
      (∀ a t, L (e (a,t)) = l t + ν a) → R.RepresentsCartanCharacter hh χ L

variable {P} {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {e : (P.splitPart × T) ≃ₗ[ℝ] H}
  {ξ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ} {χ : R.envelopingCenter →ₐ[ℂ] ℂ} {ν : P.ComplexDual}
  {l : T →ₗ[ℝ] ℂ} {L : H →ₗ[ℝ] ℂ}

private theorem complexCartanForm_eq_inductionParameter
    (hL : ∀ a t, L (e (a,t)) = l t + ν a) :
    R.complexCartanForm L = P.inductionParameter e (P.zeroLevi.complexCartanForm l) ν := by
  apply R.complexCartan_ext
  intro X
  obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective X
  rw [R.complexCartanForm_one, hL]
  exact (congrArg (· + ν a) (P.zeroLevi.complexCartanForm_one l t).symm).trans
    (P.inductionParameter_apply e _ ν a t).symm

set_option maxHeartbeats 900000 in
private theorem inducesCartanCharacter_of_centerProjection
    (p : R.envelopingCenter →ₐ[ℂ]
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule) :
    P.InducesCartanCharacter ν ξ
      ((ξ.comp (P.leviCenterSpecialization RealReductive.zeroLeviLieAlgebra ν)).comp p) := by
  intro T H e he ht hh l L hl hL
  obtain ⟨B⟩ := (R.isSplitCartan_complexified splitCartanOfReductive H hh).nonempty_weightBasis
  rw [representsCartanCharacter_iff_parameter] at hl ⊢
  rw [complexCartanForm_eq_inductionParameter hL]
  exact P.isHarishChandraParameter_of_centerProjection e RealReductive.zeroLeviLieAlgebra he ν hl B p hp

set_option maxHeartbeats 900000 in
/-- It suffices to identify the induced infinitesimal character for a single
parameter on a single Cartan sum. -/
theorem IsCartanLeviSplitting.inducesCartanCharacter (he : P.IsCartanLeviSplitting e)
    {ht : P.zeroLevi.IsCartanSubalgebra T} {hh : R.IsCartanSubalgebra H}
    (hl : P.zeroLevi.RepresentsCartanCharacter ht ξ l) (hL : R.RepresentsCartanCharacter hh χ L)
    (heq : ∀ a t, L (e (a,t)) = l t + ν a) : P.InducesCartanCharacter ν ξ χ := by
  obtain ⟨B⟩ := (R.isSplitCartan_complexified splitCartanOfReductive H hh).nonempty_weightBasis
  obtain ⟨p,hp⟩ := P.exists_centerProjection B (P.cartanRegularElement e)
    (P.cartanRegularElement_coe e he)
  have hc : P.InducesCartanCharacter ν ξ
      ((ξ.comp (P.leviCenterSpecialization RealReductive.zeroLeviLieAlgebra ν)).comp p) :=
    inducesCartanCharacter_of_centerProjection p hp
  have he' := hc he ht hh hl heq
  rw [← (Eq.trans (Eq.symm he') hL)]
  exact hc

theorem InducesCartanCharacter.zero (hχ : P.InducesCartanCharacter 0 ξ χ)
    (he : P.IsCartanLeviSplitting e) (ht : P.zeroLevi.IsCartanSubalgebra T)
    (hh : R.IsCartanSubalgebra H) (hl : P.zeroLevi.RepresentsCartanCharacter ht ξ l) :
    R.RepresentsCartanCharacter hh χ
      (l.comp ((LinearMap.snd ℝ P.splitPart T).comp e.symm.toLinearMap)) := by
  apply hχ he ht hh hl
  intro a t
  simp
  rfl

end ParabolicPair
end Langlands.RealReductive
