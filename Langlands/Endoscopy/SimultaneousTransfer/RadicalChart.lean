import Langlands.Endoscopy.SimultaneousTransfer.RadicalExponential
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.HomConjugacy

/-! # Rational points of the radical in the parabolic chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}

theorem rationalTwist_ad_eq (α : G ≅ G) (p x : rationalPoints G) :
    (rationalTwist α).ad p x = rationalPoints.map (adjointAt α p).hom x := by
  apply ((rationalTwist α).left_bijective p).injective
  change (rationalTwist α).left _ p = (rationalTwist α).left _ p
  rw [← TwistedSpace.right_eq_left_ad, rationalPoints.map_apply, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  change p * rationalPoints.mapEquiv α x = (p * rationalPoints.mapEquiv α x * p⁻¹) * p
  rw [inv_mul_cancel_right]

namespace LeviCoordinates
variable [TopologicalSpace F] [T2Space F] [IsAffine G.X.left] [IsAffine M.X.left]
    {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β) [IsAffine L.U.X.left]

/-- The radical inclusion identifies its rational points with the chart subgroup. -/
def radicalEquiv : rationalPoints L.U ≃ₜ* L.chart.U := by
  let i := L.radical ≫ L.incl
  let f := rationalPoints.map i
  have hi : IsClosedSubgroup i := L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  have : IsClosedImmersion i.hom.hom.left := hi
  have he : IsClosedEmbedding f := isClosedEmbedding_rationalPointMap F i.hom.hom
  let g := f.codRestrict L.chart.U (fun x => by rw [L.range]; exact ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => he.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [L.range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := he.continuous.subtype_mk _
    continuous_invFun := he.isInducing.continuous_iff.mpr ?_ }
  have h : f ∘ e.symm = Subtype.val := funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous (f ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

@[simp] theorem radicalEquiv_val (x : rationalPoints L.U) :
    (L.radicalEquiv x).val = rationalPoints.map (L.radical ≫ L.incl) x := rfl

theorem adU_radicalEquiv (y : rationalPoints M) (x : rationalPoints L.U) :
    L.chart.adU y (L.radicalEquiv x) =
      L.radicalEquiv (rationalPoints.map (L.action y).hom x) := by
  apply Subtype.ext
  rw [L.chart.restrict, rationalTwist_ad_eq, radicalEquiv_val, radicalEquiv_val]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, L.square]

theorem adU_symm_radicalEquiv (y : rationalPoints M) (x : rationalPoints L.U) :
    (L.chart.adU y).symm (L.radicalEquiv x) =
      L.radicalEquiv (rationalPoints.map (L.action y).inv x) := by
  apply (L.chart.adU y).injective
  rw [ContinuousMulEquiv.apply_symm_apply, adU_radicalEquiv]
  exact congrArg L.radicalEquiv ((rationalPoints.mapEquiv (L.action y)).apply_symm_apply x).symm

/-- Coordinates on the rational points of the radical suffice for the chart hypothesis. -/
theorem expCoordinates_of_rational {d : ℕ}
    (e : Additive (lieKernel L.U F) ≃ₗ[F] (Fin d → F))
    (E : (Fin d → F) ≃ₜ rationalPoints L.U)
    (h0 : E 0 = 1) (hneg : ∀ x, E (-x) = (E x)⁻¹)
    (ha : ∀ y x, rationalPoints.map (L.action y).hom (E x) =
      E (e (Lie.targetMapLinear (L.action y).hom F (e.symm x))))
    (hb : ∀ y x, rationalPoints.map (L.action y).inv (E x) =
      E (e (Lie.targetMapLinear (L.action y).inv F (e.symm x))))
    (hW : ∀ y : rationalPoints M, ∃ (N : ℕ) (W : ℕ → Submodule F (Fin d → F)),
      W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧
      (∀ k, (W k).map (L.coordinateAction e y) = W k) ∧
      ∀ k a b s t, s ∈ W k → t ∈ W k →
        E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1)) :
    L.ExpCoordinates := by
  refine ⟨d, e, E.trans L.radicalEquiv.toHomeomorph, ?_, ?_, ?_, ?_, ?_⟩
  · change L.radicalEquiv (E 0) = 1
    rw [h0, map_one]
  · intro x
    change L.radicalEquiv (E (-x)) = (L.radicalEquiv (E x))⁻¹
    rw [hneg, map_inv]
  · intro y x
    exact (L.adU_radicalEquiv y (E x)).trans (congrArg L.radicalEquiv (ha y x))
  · intro y x
    exact (L.adU_symm_radicalEquiv y (E x)).trans (congrArg L.radicalEquiv (hb y x))
  · intro y
    obtain ⟨N, W, htop, hbot, hanti, hs, hm⟩ := hW y
    refine ⟨N, W, htop, hbot, hanti, hs, ?_⟩
    intro k a b s t h₁ h₂
    change E.symm (L.radicalEquiv.symm (L.radicalEquiv (E (a + s)) * L.radicalEquiv (E (b + t)))) -
      E.symm (L.radicalEquiv.symm (L.radicalEquiv (E a) * L.radicalEquiv (E b))) -
      (s + t) ∈ W (k + 1)
    simp only [← map_mul L.radicalEquiv, ContinuousMulEquiv.symm_apply_apply]
    exact hm k a b s t h₁ h₂

end LeviCoordinates
end Langlands.Endoscopy.SimultaneousTransfer
