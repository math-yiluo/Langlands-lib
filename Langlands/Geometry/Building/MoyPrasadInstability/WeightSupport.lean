import Langlands.Geometry.Building.MoyPrasadInstability.GenericWeights
import Langlands.GroupScheme.Torus.ActionWeightDecomposition
import Langlands.GroupScheme.Dynamic.RingLieProof

/-! # Integral cocharacter weights and their generic support -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace AutomorphicAction

variable {R : Type u} [CommRing R]
  {H U : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom U.X.hom]
  [LocallyOfFiniteType U.X.hom] (a : AutomorphicAction H U)
  (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ H)

/-- The finite integral Lie weight decomposition obtained by restricting the
action along a cocharacter and reading its rank-one coefficients. -/
def cocharacterCoefficients :
    Additive (lieKernel U R) →ₗ[R] ((PUnit.{u + 1} → ℤ) →₀ Additive (lieKernel U R)) :=
  splitTorus.universalActionCoefficients PUnit U (a.restrict (DynamicRingLie.torusHom R H χ))

theorem cocharacterCoefficients_mem (X : Additive (lieKernel U R)) (n : ℤ) :
    a.cocharacterCoefficients χ X (fun _ => n) ∈
      a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n) := by
  let c := a.restrict (DynamicRingLie.torusHom R H χ)
  have h : a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n) =
      c.lieWeightSpace (𝟙 _) (DynamicRingLie.rankOneCharacter R n) := by
    rw [DynamicRingLie.powerHom_eq_comapIso, AutomorphicAction.lieWeightSpace_comapIso]
    simp only [c, AutomorphicAction.lieWeightSpace_restrict, Category.id_comp]
  rw [h, AutomorphicAction.mem_lieWeightSpace]
  intro A _ _ t
  rw [Grp.id_hom_hom, Category.comp_id, DynamicRingLie.rankOneCharacter,
    splitTorus.characterValue_exponentCharacter]
  simpa only [cocharacterCoefficients, c, MulEquiv.symm_apply_apply] using
    splitTorus.universalActionCoefficients_weight PUnit U c
      (splitTorus.algebraPointsEquiv PUnit A t) X (fun _ => n)

theorem cocharacterCoefficients_sum (X : Additive (lieKernel U R)) :
    (a.cocharacterCoefficients χ X).sum (fun _ y => y) = X :=
  splitTorus.universalActionCoefficients_sum PUnit U _ X

end AutomorphicAction

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (M N : IntegralModel R K G)
  [LocallyOfFiniteType N.group.X.hom] (a : AutomorphicAction M.group N.group)
  (ha : ∀ (T : Over (Spec (CommRingCat.of K))) (g z : T ⟶ G.X),
    a.act (M.genericPointsEquiv T g) (N.genericPointsEquiv T z) =
      N.genericPointsEquiv T (g * z * g⁻¹))
  (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)

local notation "ψ" => Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom

include ha in
/-- The generic Lie map sends each integral weight coefficient to the
corresponding generic weight coefficient. -/
theorem weightCoeffs_lieMap (X : N.LieModule) :
    DynamicRingLie.weightCoeffs K G ψ (GenericLie.equiv R G (N.lieMap X)) =
      (a.cocharacterCoefficients χ X).mapRange
        (fun Y => GenericLie.equiv R G (N.lieMap Y))
        (by rw [N.lieMap.map_zero, (GenericLie.equiv R G).map_zero]) := by
  let f : N.LieModule →+ Additive (lieKernel G K) :=
    (GenericLie.equiv R G).toLinearMap.toAddMonoidHom.comp N.lieMap.toAddMonoidHom
  let q := splitTorus.universalAdjointCoefficients PUnit G (DynamicRingLie.torusHom K G ψ)
  let s := a.cocharacterCoefficients χ X
  have h (m : PUnit.{u + 1} → ℤ) : q (f (s m)) = Finsupp.single m (f (s m)) := by
    have hm : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun x => by cases x; rfl
    have hmem := a.cocharacterCoefficients_mem χ X (m PUnit.unit)
    rw [hm] at hmem
    have hg := lieMap_mem_weightSpace M N a ha χ (m PUnit.unit) (s m) hmem
    simpa only [hm] using DynamicRingLie.weightCoeffs_of_mem K G ψ (f (s m)) (m PUnit.unit) hg
  change q (f X) = s.mapRange f f.map_zero
  calc
    q (f X) = q (f (s.sum fun _ y => y)) := by rw [a.cocharacterCoefficients_sum χ X]
    _ = s.sum (fun _ y => q (f y)) := by
      change q (f (∑ m ∈ s.support, s m)) = ∑ m ∈ s.support, q (f (s m))
      rw [map_sum f]
      exact map_sum q.toAddMonoidHom (fun m => f (s m)) s.support
    _ = s.sum (fun m y => Finsupp.single m (f y)) := Finsupp.sum_congr fun m _ => h m
    _ = s.mapRange f f.map_zero := by
      conv_rhs => rw [← Finsupp.sum_single (s.mapRange f f.map_zero)]
      rw [Finsupp.sum_mapRange_index (fun m => Finsupp.single_zero m)]

include ha in
theorem cocharacterCoefficients_eq_zero_of_not_mem_range (s : ℕ → ℤ) (X : N.LieModule)
    (hX : GenericLie.equiv R G (N.lieMap X) ∈
      ⨆ j, weightSpace ψ (Gm.powerHom (Spec (CommRingCat.of K)) (s j)))
    (n : ℤ) (hn : n ∉ Set.range s) :
    a.cocharacterCoefficients χ X (fun _ => n) = 0 := by
  have hzero := (DynamicRingLie.mem_iSup_weightSpace_iff K G ψ s _).mp hX n hn
  rw [weightCoeffs_lieMap M N a ha χ X, Finsupp.mapRange_apply] at hzero
  apply N.lieMap_injective
  apply (GenericLie.equiv R G).injective
  rwa [N.lieMap.map_zero, (GenericLie.equiv R G).map_zero]

end IntegralModel
end Langlands.GroupScheme
