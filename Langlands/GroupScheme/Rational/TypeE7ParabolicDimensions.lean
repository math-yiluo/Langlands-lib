import Langlands.GroupScheme.Rational.TypeE6ParabolicDimensions
import Langlands.LinearAlgebra.E7Casimir

/-! # Lie dimensions of split `E₇` and its parabolic omitting the final vertex -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.FiniteCartanMatrix

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance affineSource {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

private theorem card_negative_final_coefficient :
    Fintype.card {r : Fin 126 // E7Casimir.rootCoeff r (6 : Fin 7) < 0} = 27 := by
  decide +kernel

/-- In split simply connected `E₇`, the ambient Lie dimension is 133. The
cocharacter supported on the last simple vertex defines a parabolic of Lie
dimension 106. -/
def TypeE7ParabolicDimensionsStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → ∀ e : p.base.support ≃ Fin 7,
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) →
    Lie.dimension G = 133 ∧
      ∃ ν : cocharacterLattice p.torus,
        (∀ a : p.base.support, p.rootDatum.root' a.val ν = if e a = 6 then 2 else 0) ∧
        let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
        haveI := (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
        IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ) ∧
        Lie.dimension (Dynamic.Affine.parabolicScheme χ) = 106

theorem typeE7ParabolicDimensions : TypeE7ParabolicDimensionsStatement.{u} := by
  classical
  intro k _ G _ _ p hsc e hE
  let P := p.rootDatum
  let a : Fin 7 → p.rootIndex := fun i => (e.symm i).val
  let : Finite p.rootIndex := p.finiteRootIndex
  let : P.IsReduced := p.isReduced
  have hcart (i j : Fin 7) : P.pairing (a i) (a j) = CartanMatrix.E 7 i j := by
    simpa only [a, e.apply_symm_apply] using hE (e.symm i) (e.symm j)
  obtain ⟨f, hf⟩ : ∃ f : Fin 126 ≃ p.rootIndex,
      ∀ r, P.root (f r) = E7Casimir.comb P a (E7Casimir.rootCoeff r) := by
    choose φ hφ _ using E7Casimir.exists_index hcart
    have hlin : LinearIndependent ℤ fun i => P.root (a i) :=
      p.base.linearIndepOn_root.comp e.symm (fun _ _ h => e.symm.injective h)
    have hinj : Function.Injective φ := by
      intro r s h
      apply E7Casimir.rootCoeff_injective
      funext i
      have hroot := congrArg P.root h
      rw [hφ, hφ] at hroot
      exact Fintype.linearIndependent_iffₛ.mp hlin _ _ hroot i
    have hsurj : Function.Surjective φ := by
      intro r
      have hsupp (i : p.rootIndex) (hi : i ∈ p.base.support) : ∃ j, a j = i :=
        ⟨e ⟨i, hi⟩, congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)⟩
      obtain ⟨j, hj, -⟩ := E7Casimir.exists_rootCoeff hcart p.base hsupp r
      exact ⟨j, P.root.injective (by rw [hφ, hj])⟩
    exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩
  have hcard : Nat.card p.rootIndex = 126 := by
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have hspan : P.corootSpan ℤ = ⊤ := splitSimplyConnectedCorootSpan k G hsc p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootIndex P p.isRootDatum p.isReduced
  have hd : Lie.dimension G = 133 := by
    change Module.finrank k (Additive (lieKernel G k)) = _
    rw [p.isRootDatum.finrank_lie_eq_torus_add_card p.isConnectedReductive p.isSplitTorus
      p.isMaximalTorus, p.isSplitTorus.finrank_lieKernel_eq_cocharacter, hcard]
    rw [Module.finrank_eq_card_basis
      ((Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis p.base hspan).reindex e),
      Fintype.card_fin]
  let ν : cocharacterLattice p.torus := ∑ i, E7_columnMatrix i 6 • P.coroot (a i)
  have hν (v : Fin 7) : P.root' (a v) ν = (if v = 6 then 2 else 0) := by
    change P.toLinearMap (P.root (a v)) ν = _
    have hc := congrFun (congrFun E7_columnMatrix_mul v) (6 : Fin 7)
    simpa [ν, map_sum, map_smul, RootPairing.root_coroot_eq_pairing, smul_eq_mul, hcart,
      Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_comm] using hc
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let : IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
  refine ⟨hd, ν, fun i => ?_, ?_, ?_⟩
  · simpa only [a, e.symm_apply_apply] using hν (e i)
  · exact (parabolicDynamic k G p.isConnectedReductive _ (Dynamic.Affine.parabolicHom χ)
      (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)).mpr
      ⟨χ, (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2⟩
  · have hsign (r : Fin 126) : P.root' (f r) ν < 0 ↔
        E7Casimir.rootCoeff r (6 : Fin 7) < 0 := by
      change P.toLinearMap (P.root (f r)) ν < 0 ↔ _
      rw [hf]
      simp only [E7Casimir.comb, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      change (∑ i, E7Casimir.rootCoeff r i * P.root' (a i) ν) < 0 ↔ _
      simp only [hν, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega
    let ε : {r : Fin 126 // E7Casimir.rootCoeff r (6 : Fin 7) < 0} ≃
        {i : p.rootIndex // P.root' i ν < 0} :=
      f.subtypeEquiv (fun r => (hsign r).symm)
    have hcount : Nat.card {i : p.rootIndex // P.root' i ν < 0} = 27 := by
      rw [← Nat.card_congr ε, Nat.card_eq_fintype_card]
      exact card_negative_final_coefficient
    have hp := p.dimension_parabolic_add_card_negative ν
    rw [hcount, hd] at hp
    omega

end Langlands.GroupScheme
