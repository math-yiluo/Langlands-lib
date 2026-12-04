import Langlands.Geometry.Building.HeisenbergLieWeights
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.Geometry.Building.UnramifiedRootVectorLattice

/-! # Intrinsic root vectors of Heisenberg chart tangents -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot

namespace Langlands.Geometry.Building

section RootVector

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [IsAffineHom U.X.hom]
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (hhigh : HasNoHigherRoots i a)
    {j : U ⟶ H} (hj : (subgroup i a).IsRepresentedBy j)
    (R : Type u) [CommRing R] [Algebra R k]

/-- Let `j : U → H` represent the root subgroup of `a`. The tangent of `U` corresponding to
the intrinsic root coordinate of a rational point `w` maps to the root vector coordinate
`rootVectorLie` of `j(w)`. -/
theorem map_representedRootLie_eq_rootVectorLie (w : rationalPoints U) :
    GenericLie.map R j ((GenericLie.equiv R U).symm
      ((representedRootLieEquiv hS i ha hhigh hj).symm
        (rootPointLieEquiv hS i ha hhigh (Additive.ofMul (hj.pointsEquiv _ w))))) =
      rootVectorLie i hS ha hhigh R (rationalPoints.map j w) := by
  let eLie := representedRootLieEquiv hS i ha hhigh hj
  let W₀ := rootPointLieEquiv hS i ha hhigh (Additive.ofMul (hj.pointsEquiv _ w))
  have hw : rationalPoints.map j w ∈ rootGroupPoints i a := (hj.pointsEquiv _ w).property
  apply (GenericLie.equiv R H).injective
  rw [rootVectorLie, extendPointLie_of_mem _ hw, equiv_vectorRootPointLie]
  change Lie.targetMapLinear j k (eLie.symm W₀) = W₀.val
  exact congrArg Subtype.val (eLie.apply_symm_apply W₀)

end RootVector

section BlockVector

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {i : S.toGrp ⟶ H} {a : characterLattice S} {R : Type u} [CommRing R] [Algebra R k]

omit [CommRing R] [Algebra R k] in
/-- A block vector coordinate does not see a factor in the doubled root group. -/
theorem IsBlockVectorLie.apply_mul_of_double {θ : rationalPoints H → GenericLie R H}
    (hθ : IsBlockVectorLie i a R θ) {v w : rationalPoints H} (hv : v ∈ rootGroupPoints i a)
    (hw : w ∈ rootGroupPoints i (2 • a)) : θ (v * w) = θ v := by
  have hwU : w ∈ rootGroupPoints i a := double_subgroup_le i a (Over.mk (𝟙 _)) hw
  rw [hθ.1 v hv w hwU, (hθ.2.1 w hwU).2 hw, add_zero]

end BlockVector

end Langlands.Geometry.Building

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

open Langlands.Geometry.Building

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom U.X.hom] [IsAffineHom U₂.X.hom]
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} [IsAffineHom C.V.X.hom]
    {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e₂ : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he₂ : IsNaturalVectorCoordinates e₂)
    (hb : IsBilinearVectorPairing e e₂ N.cocycle)

omit [IsAffineHom C.V.X.hom] in
/-- If the central coordinates are weight coordinates for `2a`, the chart tangent with zero
vector part and central part the coordinates of a rational point `w` of the doubled root
group maps to the root vector coordinate of `j₂(w)`. -/
theorem map_lieOf_center_eq_rootVectorLie
    (hwe₂ : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e₂)
    (hS : IsSplitTorus S.toGrp) (h₂₀ : 2 • a ≠ 0) (h₂high : HasNoHigherRoots i (2 • a))
    (R : Type u) [CommRing R] [Algebra R k] (w : rationalPoints U₂) :
    GenericLie.map R j (N.lieOf he he₂ hb R 0
      (Multiplicative.toAdd (rationalVectorCoordinates e₂ w))) =
      rootVectorLie i hS h₂₀ h₂high R (rationalPoints.map j₂ w) := by
  let eLie := representedRootLieEquiv hS i h₂₀ h₂high hj₂
  let W₀ := rootPointLieEquiv hS i h₂₀ h₂high (Additive.ofMul (hj₂.pointsEquiv _ w))
  let Z : GenericLie R U₂ := (GenericLie.equiv R U₂).symm (eLie.symm W₀)
  have hZW : GenericLie.map R j₂ Z = rootVectorLie i hS h₂₀ h₂high R (rationalPoints.map j₂ w) :=
    map_representedRootLie_eq_rootVectorLie i hS h₂₀ h₂high hj₂ R w
  have hZ : GenericLie.map R N.inclusion Z =
      N.lieOf he he₂ hb R 0 (Multiplicative.toAdd (rationalVectorCoordinates e₂ w)) := by
    apply lie_ext he he₂ hb
    · rw [lieVec_map_inclusion, lieVec_lieOf]
    · rw [lieCenter_map_inclusion]
      refine Eq.trans ?_ (lieCenter_lieOf he he₂ hb R 0 _).symm
      change vectorLieCoordinates e₂ he₂ (CommAlgCat.of k k) (eLie.symm W₀) = _
      refine (vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv
        hS i h₂₀ h₂high hj₂ hwe₂ w).trans ?_
      funext l
      rfl
  have hcomp : N.inclusion ≫ j = j₂ := by
    apply Grp.hom_ext
    exact N.inclusion_comp_hom
  rw [← hZ, ← GenericLie.map_comp, hcomp, hZW]

omit [IsAffineHom U₂.X.hom] in
/-- If the vector coordinates are weight coordinates for `a` and the central coordinates are
weight coordinates for `2a`, then for every block vector coordinate `θ` the chart tangent
with the vector chart coordinates of `g` and no central part maps to `θ (j g)`. -/
theorem map_lieOf_ratVec_eq_of_isBlockVectorLie
    (hwe : IsWeightVectorCoordinates C.action a e)
    (hwe₂ : IsWeightVectorCoordinates (subgroupAction i (2 • a) j₂ hj₂) (2 • a) e₂)
    (hS : IsSplitTorus S.toGrp) (ha : a ≠ 0)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i)
    (R : Type u) [CommRing R] [Algebra R k]
    (θ : rationalPoints G → GenericLie R G) (hθ : IsBlockVectorLie i a R θ)
    (g : rationalPoints U) :
    GenericLie.map R j (N.lieOf he he₂ hb R (ratVec he he₂ hb g) 0) =
      θ (rationalPoints.map j g) := by
  have hmem : rationalPoints.map j g ∈ rootGroupPoints i a := (hj.pointsEquiv _ g).property
  let eG := GenericLie.equiv R G
  let X : weightSpace i a := ⟨eG (θ (rationalPoints.map j g)), (hθ.2.2 _ hmem).1⟩
  let T := C.rootQuotientPointLieEquiv hS ha hhigh (Additive.ofMul (rationalPoints.map C.q g))
  have hT : IsTorusCommutatorTangent i a (subgroup i (2 • a)) (rationalPoints.map j g) T :=
    C.rootQuotientPointLieEquiv_isTorusCommutatorTangent hS ha hhigh g
  have hXT : X = T := IsTorusCommutatorTangent.eq_of_double hS ha
    (hasNoHigherRoots_two_nsmul hhigh) (hθ.2.2 _ hmem).2 hT
  apply eG.injective
  change eG (GenericLie.map R j (N.lieOf he he₂ hb R (ratVec he he₂ hb g) 0)) = X.val
  rw [map_lieOf_ratVec_zero_eq_quotientRootPointLie hwe hwe₂ hb hS ha hhigh,
    C.equiv_quotientRootPointLie_map, hXT]

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
