import Langlands.Endoscopy.Rigid.CommonTorsionTwist
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The comparison of two admissible tori on `K`-points

Let `e`, `e'` be isomorphisms of the pinned torus of `G` onto `T_K`, `T'_K` given by conjugation
by `h`, `h' ∈ G(K)` (`IsConjugatingIso`). Then `e ∘ e'⁻¹ : T'_K → T_K` followed by the inclusion
of `T` is the inclusion of `T'` followed by conjugation by `h h'⁻¹`. Transporting along
isomorphisms `φ₁ : T → S₁`, `φ₂ : T' → S₂` over `F` with `i_{S_j}(φ_j t) = y_j⁻¹ i(t) y_j`
on `K`-points, the map `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` is conjugation by `y₁⁻¹ h h'⁻¹ y₂` through
`i_{S₁}` and `i_{S₂}` on `K`-points.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.TransferFactor

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Points

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- `basePoints` sends the image under `i_K` of the rational point of `S_K` corresponding to
`y ∈ S(K)` to `i(y)`. -/
theorem basePoints_baseChange_map {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ G) (z : rationalPoints ((CommGroupScheme.baseChange
      (algebraBaseMap F K)).obj S).toGrp) :
    basePoints F K G (z ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
      affinePointsTarget S.toGrp i (CommAlgCat.of F K) (basePointsEquiv F K S z) := by
  rw [basePoints_eq_baseChangeCoeffEquiv']
  exact GaloisPointComparison.baseChangeCoeffEquiv_map F K i z

/-- If `m ≫ i_K = i'_K ≫ Int(g)` for a homomorphism `m : T'_K → T_K` over `K`, then
`i(m(x)) = g i'(x) g⁻¹` for every `x ∈ T'(K)`. -/
theorem affinePointsTarget_of_comp_innerIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (m : baseChanged F K T' ⟶ baseChanged F K T)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X)
    (h : CommGroupScheme.groupHom m ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i =
      (GroupScheme.baseChange (algebraBaseMap F K)).map i' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom)
    (x : affinePoints T'.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T.toGrp i (CommAlgCat.of F K) (basePointsEquiv F K T
        (rationalPoints.map (CommGroupScheme.groupHom m) ((basePointsEquiv F K T').symm x))) =
      basePoints F K G g * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) x *
        (basePoints F K G g)⁻¹ := by
  have hc : (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).constantPoint g
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))) = g := by
    unfold GroupScheme.constantPoint
    convert Category.id_comp _
    exact Over.OverMorphism.ext rfl
  rw [← basePoints_baseChange_map, ← MulEquiv.apply_symm_apply (basePointsEquiv F K T') x,
    ← basePoints_baseChange_map, MulEquiv.symm_apply_apply]
  change basePoints F K G ((basePointsEquiv F K T').symm x ≫
      (CommGroupScheme.groupHom m ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
    _
  rw [h]
  change basePoints F K G ((basePointsEquiv F K T').symm x ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).map i').hom.hom ≫
        (GroupScheme.innerIso _ g).hom.hom.hom)) = _
  rw [← Category.assoc, GroupScheme.comp_innerIso_hom, hc, map_mul, map_mul, map_inv]

end Points

section Choice

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsSepClosure F K] {dG : GaloisPinningData F K G}

/-- **Comparison of two conjugating isomorphisms.** If `e`, `e'` are conjugation by `h`, `h'`
from the pinned torus onto `T_K`, `T'_K`, then `(e ∘ e'⁻¹) ≫ i_K = i'_K ≫ Int(h h'⁻¹)`. -/
theorem groupHom_comp_inclusion_eq_innerIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso dG i h e) (he' : IsConjugatingIso dG i' h' e') :
    CommGroupScheme.groupHom (e'.inv ≫ e.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i =
      (GroupScheme.baseChange (algebraBaseMap F K)).map i' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm h * ((basePoints F K G).symm h')⁻¹)).hom := by
  have h1 := he.groupHom_comp_baseChange_eq
  have h2 := groupHom_inv_comp_eq_of_comp_eq e' _ _ _ he'.groupHom_comp_baseChange_eq
  rw [innerIso_mul_hom, ← Category.assoc, ← h2, Category.assoc, ← h1, ← Category.assoc]
  rfl

/-- **The comparison of two admissible tori on `K`-points.** Let `e`, `e'` be conjugation by
`h`, `h'`, and let `φ₁ : T → S₁`, `φ₂ : T' → S₂` be isomorphisms over `F` with
`i_{S₁}(φ₁ t) = y₁⁻¹ i(t) y₁` and `i_{S₂}(φ₂ t') = y₂⁻¹ i'(t') y₂` on `K`-points. Then
`φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹` satisfies `i_{S₁}(φ(x)) = a i_{S₂}(x) a⁻¹` with
`a = y₁⁻¹ h h'⁻¹ y₂`, for every `x ∈ S₂(K)`. -/
theorem affinePointsTarget_comparison {T T' S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    {e' : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (he : IsConjugatingIso dG i h e) (he' : IsConjugatingIso dG i' h' e')
    (φ₁ : T ≅ S₁) (φ₂ : T' ≅ S₂) {iS₁ : S₁.toGrp ⟶ G} {iS₂ : S₂.toGrp ⟶ G}
    {y₁ y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₁ : ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ₁.hom) (CommAlgCat.of F K) t) =
        y₁⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * y₁)
    (hφ₂ : ∀ t : affinePoints T'.toGrp (CommAlgCat.of F K),
      affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ₂.hom) (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) t * y₂)
    (x : affinePoints S₂.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget S₁.toGrp iS₁ (CommAlgCat.of F K) (basePointsEquiv F K S₁
        (rationalPoints.map (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom))
          ((basePointsEquiv F K S₂).symm x))) =
      (y₁⁻¹ * h * h'⁻¹ * y₂) * affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) x *
        (y₁⁻¹ * h * h'⁻¹ * y₂)⁻¹ := by
  set t' := affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom φ₂.inv) (CommAlgCat.of F K) x
    with ht'
  have hx : affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ₂.hom) (CommAlgCat.of F K) t' =
      x := affinePointsTarget_inv_hom φ₂.symm x
  set r := rationalPoints.map (CommGroupScheme.groupHom (e'.inv ≫ e.hom))
    ((basePointsEquiv F K T').symm t') with hr
  have hpt : rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom))
        ((basePointsEquiv F K S₂).symm x) =
      (basePointsEquiv F K S₁).symm (affinePointsTarget T.toGrp
        (CommGroupScheme.groupHom φ₁.hom) (CommAlgCat.of F K) (basePointsEquiv F K T r)) := by
    rw [basePointsEquiv_symm_affinePointsTarget, MulEquiv.symm_apply_apply, hr, ht',
      basePointsEquiv_symm_affinePointsTarget]
    rfl
  have hconj := affinePointsTarget_of_comp_innerIso i i' (e'.inv ≫ e.hom) _
    (groupHom_comp_inclusion_eq_innerIso he he') t'
  rw [hpt, MulEquiv.apply_symm_apply, hφ₁, hr, hconj, map_mul, map_inv,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have h2 := hφ₂ t'
  rw [hx] at h2
  have h3 : affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) t' =
      y₂ * affinePointsTarget S₂.toGrp iS₂ (CommAlgCat.of F K) x * y₂⁻¹ := by
    rw [h2]; group
  rw [h3]
  group

end Choice

end Langlands.Endoscopy.Rigid
