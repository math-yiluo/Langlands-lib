import Langlands.GroupScheme.Rational.TypeE6ParabolicDimensions
import Langlands.LinearAlgebra.E8Casimir

/-! # Lie dimensions of the split E8 group and its long-endpoint parabolic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.FiniteCartanMatrix

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private local instance affineSource {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- A split simply connected group of type `E₈` has Lie dimension 248. The
cocharacter with simple-root pairings zero except for a one at vertex seven
defines an actual parabolic of Lie dimension 191. -/
def TypeE8ParabolicDimensionsStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → ∀ e : p.base.support ≃ Fin 8,
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
    Lie.dimension G = 248 ∧
      ∃ ν : cocharacterLattice p.torus,
        (∀ a : p.base.support, p.rootDatum.root' a.val ν = if e a = 7 then 1 else 0) ∧
        let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
        haveI := (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
        IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ) ∧
        Lie.dimension (Dynamic.Affine.parabolicScheme χ) = 191

theorem typeE8ParabolicDimensions : TypeE8ParabolicDimensionsStatement.{u} := by
  classical
  intro k _ G _ _ p hsc e hE
  let P := p.rootDatum
  let a : Fin 8 → p.rootIndex := fun i => (e.symm i).val
  let : Finite p.rootIndex := p.finiteRootIndex
  let : P.IsReduced := p.isReduced
  have hcart (i j : Fin 8) : P.pairing (a i) (a j) = CartanMatrix.E 8 i j := by
    simpa only [a, e.apply_symm_apply] using hE (e.symm i) (e.symm j)
  obtain ⟨hcard, hnegative⟩ := E8Casimir.card_and_card_negative_endpoint hcart p.base
    (fun i => (e.symm i).property) (fun i hi => ⟨e ⟨i, hi⟩, by simp [a]⟩)
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have hspan : P.corootSpan ℤ = ⊤ := splitSimplyConnectedCorootSpan k G hsc p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootIndex P p.isRootDatum p.isReduced
  have hd : Lie.dimension G = 248 := by
    change Module.finrank k (Additive (lieKernel G k)) = _
    rw [p.isRootDatum.finrank_lie_eq_torus_add_card p.isConnectedReductive p.isSplitTorus
      p.isMaximalTorus, p.isSplitTorus.finrank_lieKernel_eq_cocharacter, hcard]
    have h := Module.finrank_eq_card_basis
      ((Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis p.base hspan).reindex e)
    rw [h, Fintype.card_fin]
  let ν : cocharacterLattice p.torus := ∑ i, E8_columnMatrix i 7 • P.coroot (a i)
  have hν (v : Fin 8) : P.root' (a v) ν = (if v = 7 then 1 else 0) := by
    change P.toLinearMap (P.root (a v)) ν = _
    have hc := congrFun (congrFun E8_columnMatrix_mul v) 7
    simp only [ν, map_sum, map_smul, RootPairing.root_coroot_eq_pairing, smul_eq_mul, hcart]
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hc
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let : IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_parabolicHom χ).isAffineHom
  refine ⟨hd, ν, fun i => ?_, ?_, ?_⟩
  · simpa only [a, e.symm_apply_apply] using hν (e i)
  · exact (parabolicDynamic k G p.isConnectedReductive _ (Dynamic.Affine.parabolicHom χ)
      (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)).mpr
      ⟨χ, (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2⟩
  · have h := p.dimension_parabolic_add_card_negative ν
    rw [hnegative ν hν, hd] at h
    omega

end Langlands.GroupScheme
