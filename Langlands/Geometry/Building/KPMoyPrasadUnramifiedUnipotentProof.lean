import Langlands.BruhatTits.IntegralModels.MinimalCongruentPowerTorsion
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels

/-! # KP Corollary 8.5.12(2) at constant positive depth over the maximal unramified integers

For `r > 0`, the special fibre of a smooth model `M` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` is unipotent:
every rational point of the special fibre is the reduction of an element `g` of
`G(K)ᵐᶜ_{x,r}`, some `p`-power of `g` lies in `G(K)ᵐᶜ_{x,r+1}`, which is the first congruence
subgroup of `M`, so every rational point has `p`-power order. The block models of multipliable
roots enter through `MultipliableRootBlockModelStatement`, proved by
`multipliableRootBlockModel`, and `unramifiedMoyPrasadUnipotentFibre` is the unconditional form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 1600000 in
/-- **KP Corollary 8.5.12(2) at constant positive depth, given the multipliable root
blocks.** -/
theorem unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks
    (hmult : MultipliableRootBlockModelStatement.{u}) :
    UnramifiedMoyPrasadUnipotentFibreStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r M hr hM hpts
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let κ := IsLocalRing.ResidueField (fixedFieldIntegers F)
  let p := ringChar κ
  have : Fact p.Prime := ⟨fixedFieldResidueChar_prime⟩
  have : CharP κ p := ringChar.charP κ
  have : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : Smooth M.group.X.hom := hM
  have : Smooth M.specialFibre.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd M.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have : IsAffineHom M.specialFibre.X.hom :=
    inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd M.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have hcong := unramifiedMoyPrasadCongruence_of_multipliableBlocks hmult F H B hT x r M hM
    hpts 1
  simp only [PNat.one_coe, Nat.cast_one, IntegralModel.congruenceSubgroupAt_one] at hcong
  apply isUnipotent_of_forall_pow_prime_pow_eq_one (p := p) M.specialFibre
  intro y
  obtain ⟨g, rfl⟩ := M.reduction_surjective hM y
  have hg : M.integralPointMap g ∈ B.minimalCongruentMoyPrasad hT x r := by
    rw [← hpts]
    exact ⟨g, rfl⟩
  obtain ⟨N, hN⟩ := exists_pow_mem_minimalCongruentMoyPrasad_add_one hmult B hT x hr hg
  refine ⟨N, ?_⟩
  rw [← map_pow, ← hcong] at hN
  obtain ⟨g', hg', hgg'⟩ := hN
  have hgg : g' = g ^ (p ^ N) :=
    M.integralPointMap_injective hgg'
  rw [← map_pow, ← hgg]
  exact hg'

/-- **KP Corollary 8.5.12(2) at constant depth over the maximal unramified integers.** For
`r > 0`, the special fibre of a smooth model `M` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` is unipotent.
The block models of multipliable roots are `multipliableRootBlockModel`. -/
theorem unramifiedMoyPrasadUnipotentFibre : UnramifiedMoyPrasadUnipotentFibreStatement.{u} :=
  unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks multipliableRootBlockModel

end Langlands.Geometry.Building
