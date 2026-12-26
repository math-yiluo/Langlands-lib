import Langlands.Endoscopy.Weighted.FacetFrobeniusConjugate
import Langlands.GroupScheme.Descent.PullHomCoherence
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.Descent.FiniteStageIso

/-! # Homomorphisms over intermediate fields acting on points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section LevelPoints

variable {k : Type u} [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  {L : Type u} [Field L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω]
  {G H C : GroupScheme (Spec (CommRingCat.of k))}

/-- The action of a homomorphism defined over an intermediate field `L` on the points of a
group over `k` with values in `Ω`. -/
def levelPoints (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H) :
    G.affinePoints (CommAlgCat.of k Ω) →* H.affinePoints (CommAlgCat.of k Ω) :=
  (Lie.affineBaseChangeEquiv k L H Ω).toMonoidHom.comp
    ((((GroupScheme.baseChange (algebraBaseMap k L)).obj G).affinePointsTarget f
      (CommAlgCat.of L Ω)).comp (Lie.affineBaseChangeEquiv k L G Ω).symm.toMonoidHom)

theorem levelPoints_apply (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H) (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω f y =
      Lie.affineBaseChangeEquiv k L H Ω ((Lie.affineBaseChangeEquiv k L G Ω).symm y ≫ f.hom.hom) :=
  rfl

theorem levelPoints_comp (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (g : (GroupScheme.baseChange (algebraBaseMap k L)).obj H ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj C)
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (f ≫ g) y = levelPoints Ω g (levelPoints Ω f y) := by
  simp only [levelPoints_apply, MulEquiv.symm_apply_apply, Grp.comp_hom_hom, Category.assoc]

theorem levelPoints_id (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (𝟙 ((GroupScheme.baseChange (algebraBaseMap k L)).obj G)) y = y := by
  simp only [levelPoints_apply, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

/-- The structure map of a point, factored through `L`. -/
theorem affinePoint_structure (y : G.affinePoints (CommAlgCat.of k Ω)) :
    y.left ≫ G.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ algebraBaseMap k L := by
  rw [Over.w y]
  change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) =
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact IsScalarTower.algebraMap_apply k L Ω x

theorem affineBaseChangeEquiv_symm_left (y : G.affinePoints (CommAlgCat.of k Ω)) :
    ((Lie.affineBaseChangeEquiv k L G Ω).symm y).left =
      pullback.lift y.left (Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
        (affinePoint_structure Ω y) := by
  have h := Lie.affineBaseChangeEquiv_left k L G Ω ((Lie.affineBaseChangeEquiv k L G Ω).symm y)
  rw [MulEquiv.apply_symm_apply] at h
  have h' := Over.w ((Lie.affineBaseChangeEquiv k L G Ω).symm y)
  exact pullback.hom_ext (h.symm.trans (pullback.lift_fst _ _ _).symm)
    (h'.trans (pullback.lift_snd _ _ _).symm)

/-- The underlying morphism of the image of a point. -/
theorem levelPoints_left (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H) (y : G.affinePoints (CommAlgCat.of k Ω)) :
    (levelPoints Ω f y).left =
      pullback.lift y.left (Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
        (affinePoint_structure Ω y) ≫ f.hom.hom.left ≫ pullback.fst H.X.hom (algebraBaseMap k L) := by
  rw [levelPoints_apply, Lie.affineBaseChangeEquiv_left, Over.comp_left,
    affineBaseChangeEquiv_symm_left, Category.assoc]

/-- The same formula with any equal structure morphism. -/
theorem levelPoints_left' (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H) (y : G.affinePoints (CommAlgCat.of k Ω))
    (z : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L))
    (hz : z = Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (h : y.left ≫ G.X.hom = z ≫ algebraBaseMap k L) :
    (levelPoints Ω f y).left =
      pullback.lift y.left z h ≫ f.hom.hom.left ≫ pullback.fst H.X.hom (algebraBaseMap k L) := by
  subst hz
  exact levelPoints_left Ω f y

variable (k L) in
/-- The spectrum of the inclusion of `L` into `Ω` lies over the base. -/
theorem spec_algebraMap_comp_algebraBaseMap :
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ algebraBaseMap k L = algebraBaseMap k Ω := by
  change Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) =
    Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (IsScalarTower.algebraMap_apply k L Ω x).symm

/-- Extension of scalars from `L` to `Ω` does not change the action on points. -/
theorem levelPoints_pullHom (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
    (GroupScheme.baseChange (algebraBaseMap k L)).obj H) (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (Descent.pullHom (Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
      (spec_algebraMap_comp_algebraBaseMap k Ω L) (spec_algebraMap_comp_algebraBaseMap k Ω L) f) y =
      levelPoints Ω f y := by
  have hz : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
    rw [← Spec.map_comp]
    congr 1
  apply Over.OverMorphism.ext
  rw [levelPoints_left, Descent.pullHom_eval, levelPoints_left' Ω f y _ hz]

theorem descentConjugate_eq_pullHom {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) :
    descentConjugate b a ha f = Descent.pullHom a ha ha f := rfl

theorem galoisConjugate_left (τ : Ω ≃ₐ[k] Ω) (y : G.affinePoints (CommAlgCat.of k Ω)) :
    (GaloisPoint.conjugate k Ω G τ y).left = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ y.left :=
  rfl

theorem spec_galois_comp_inv (τ : Ω ≃ₐ[k] Ω) :
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (τ⁻¹).toRingHom) =
      𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact τ.apply_symm_apply x

omit [IsScalarTower k L Ω] in
theorem spec_algebraMap_comp_galoisBaseMap (σ : L ≃ₐ[k] L) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω (σ x)) :
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ galoisBaseMap k L σ =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (hτ x).symm

theorem lift_galoisConjugate (σ : L ≃ₐ[k] L) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω (σ x))
    (y : G.affinePoints (CommAlgCat.of k Ω))
    (h : y.left ≫ G.X.hom = (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      galoisBaseMap k L σ) ≫ algebraBaseMap k L) :
    pullback.lift y.left (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ galoisBaseMap k L σ) h =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
        pullback.lift (GaloisPoint.conjugate k Ω G τ⁻¹ y).left
          (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) (affinePoint_structure Ω _) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, galoisConjugate_left, ← Category.assoc,
      spec_galois_comp_inv]
    exact (Category.id_comp _).symm
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd,
      spec_algebraMap_comp_galoisBaseMap Ω σ τ hτ]

/-- The Galois conjugate of a homomorphism by `σ` acts on points through any extension `τ`
of `σ` to `Ω`. -/
theorem levelPoints_descentConjugate (σ : L ≃ₐ[k] L) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω (σ x))
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (descentConjugate (algebraBaseMap k L) (galoisBaseMap k L σ)
        (galoisBaseMap_over k L σ) f) y =
      GaloisPoint.conjugate k Ω H τ (levelPoints Ω f (GaloisPoint.conjugate k Ω G τ⁻¹ y)) := by
  apply Over.OverMorphism.ext
  rw [descentConjugate_eq_pullHom, galoisConjugate_left, levelPoints_left, Descent.pullHom_eval,
    levelPoints_left, lift_galoisConjugate Ω σ τ hτ, Category.assoc]

/-- Over an algebraically closed field, a homomorphism of reduced groups is determined by its
action on points. -/
theorem levelPoints_injective [IsAlgClosed Ω]
    [IsReduced ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.left]
    [LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom]
    [IsSeparated ((GroupScheme.baseChange (algebraBaseMap k L)).obj H).X.hom]
    {f g : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H}
    (h : ∀ y, levelPoints Ω f y = levelPoints Ω g y) : f = g := by
  apply Grp.hom_ext
  refine SplitExistence.ext_of_extPoints Ω _ _ fun x => ?_
  have hx := h (Lie.affineBaseChangeEquiv k L G Ω x)
  rw [levelPoints_apply, levelPoints_apply, MulEquiv.symm_apply_apply] at hx
  exact (Lie.affineBaseChangeEquiv k L H Ω).injective hx

/-- The value in `Ω` of a rational point over `Ω`. -/
def pointValue (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G)) :
    G.affinePoints (CommAlgCat.of k Ω) :=
  Lie.affineBaseChangeEquiv k Ω G Ω (((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G).constantPoint
    z ((algSpec (CommRingCat.of Ω)).obj (op (CommAlgCat.of Ω Ω))))

/-- An inner automorphism over `Ω` acts on points by conjugation. -/
theorem levelPoints_innerIso
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G))
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G).innerIso z).hom y =
      pointValue Ω z * y * (pointValue Ω z)⁻¹ := by
  rw [levelPoints_apply, comp_innerIso_hom, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  rfl

/-- Extension of scalars along a tower `L ⊆ L' ⊆ Ω`, for any morphism equal to the spectrum of
the inclusion, does not change the action on points. -/
theorem levelPoints_pullHom_of_eq {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [Algebra L' Ω] [IsScalarTower k L L'] [IsScalarTower k L' Ω] [IsScalarTower L L' Ω]
    (q : Spec (CommRingCat.of L') ⟶ Spec (CommRingCat.of L))
    (hq : q = Spec.map (CommRingCat.ofHom (algebraMap L L')))
    (hf : q ≫ algebraBaseMap k L = algebraBaseMap k L')
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (Descent.pullHom q hf hf f) y = levelPoints Ω f y := by
  have hz : Spec.map (CommRingCat.ofHom (algebraMap L' Ω)) ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
    rw [hq, ← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply L L' Ω x).symm
  apply Over.OverMorphism.ext
  rw [levelPoints_left, Descent.pullHom_eval, levelPoints_left' Ω f y _ hz]

/-- A homomorphism over `L` recovering one over `Ω` after extension of scalars, in the form of
the recovery equation of a finite model, acts in the same way on points. -/
theorem levelPoints_eq_of_recovery
    (q : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L))
    (hq : q = Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (hf : q ≫ algebraBaseMap k L = algebraBaseMap k Ω)
    (φ : (GroupScheme.baseChange (algebraBaseMap k Ω)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k Ω)).obj H)
    (φL : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (hrec : (Descent.pullbackComparison (algebraBaseMap k L) q (algebraBaseMap k Ω) hf G).inv ≫
        (GroupScheme.baseChange q).map φL =
      φ ≫ (Descent.pullbackComparison (algebraBaseMap k L) q (algebraBaseMap k Ω) hf H).inv)
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω φL y = levelPoints Ω φ y := by
  have hφ : φ = Descent.pullHom q hf hf φL := by
    unfold Descent.pullHom
    rw [← Category.assoc, hrec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hφ, levelPoints_pullHom_of_eq Ω q hq hf φL y]

omit [Algebra L Ω] [IsScalarTower k L Ω] in
/-- Every point with values in `Ω` is the value of a rational point over `Ω`. -/
theorem exists_pointValue_eq (c : G.affinePoints (CommAlgCat.of k Ω)) :
    ∃ z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k Ω)).obj G), pointValue Ω z = c := by
  let T := (algSpec (CommRingCat.of Ω)).obj (op (CommAlgCat.of Ω Ω))
  have hT : T.hom = 𝟙 _ := Spec.map_id (CommRingCat.of Ω)
  let e : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶ T := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ T.hom = 𝟙 _
    rw [hT, Category.id_comp])
  refine ⟨e ≫ (Lie.affineBaseChangeEquiv k Ω G Ω).symm c, ?_⟩
  have he : (Over.homMk T.hom (Category.comp_id _) :
      T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of Ω)))) ≫ e = 𝟙 T := by
    apply Over.OverMorphism.ext
    change T.hom ≫ 𝟙 _ = 𝟙 _
    rw [hT, Category.id_comp]
    rfl
  unfold pointValue GroupScheme.constantPoint
  rw [← Category.assoc, he, Category.id_comp, MulEquiv.apply_symm_apply]

/-- Automorphisms over `L` acting on points with values in `Ω`. -/
def levelPointsAut :
    CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) →*
      MulAut (G.affinePoints (CommAlgCat.of k Ω)) where
  toFun f :=
    { toFun := levelPoints Ω f.asIso.hom
      invFun := levelPoints Ω f.asIso.inv
      left_inv y := by rw [← levelPoints_comp, f.asIso.hom_inv_id, levelPoints_id]
      right_inv y := by rw [← levelPoints_comp, f.asIso.inv_hom_id, levelPoints_id]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun y => levelPoints_id (L := L) Ω y
  map_mul' f g := MulEquiv.ext fun y => levelPoints_comp Ω g.asIso.hom f.asIso.hom y

theorem levelPointsAut_apply
    (f : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k L)).obj G))
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPointsAut Ω f y = levelPoints Ω f.asIso.hom y := rfl

end LevelPoints

section Comparison

open Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- The finite-stage comparison is the inverse of the pullback comparison of the tower. -/
theorem FiniteStage.comparison_hom_eq (E : FinIntermediateField k Ω)
    (G : GroupScheme (Spec (CommRingCat.of k))) :
    (Descent.FiniteStage.comparison k Ω E G).hom =
      (Descent.pullbackComparison (algebraBaseMap k E.1)
        (Spec.map (CommRingCat.ofHom (algebraMap E.1 Ω))) (algebraBaseMap k Ω)
        (spec_algebraMap_comp_algebraBaseMap k Ω E.1) G).inv := by
  apply (cancel_mono (Descent.pullbackComparison (algebraBaseMap k E.1)
    (Spec.map (CommRingCat.ofHom (algebraMap E.1 Ω))) (algebraBaseMap k Ω)
    (spec_algebraMap_comp_algebraBaseMap k Ω E.1) G).hom).mp
  rw [Iso.inv_hom_id]
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc, Grp.id_hom_hom, Over.id_left,
      Category.id_comp, Descent.pullbackComparison_hom_fst]
    have h := Descent.FiniteStage.comparison_hom_fst_assoc k Ω E G
      (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k E.1))))
    rw [baseChangeCone_π_app] at h
    exact h.trans (by simp)
  · exact (Over.w _).trans (Over.w _).symm

end Comparison

section IsoModel

open Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- A finite model of an isomorphism acts on points like the isomorphism. -/
theorem levelPoints_isoModel {G H : GroupScheme (Spec (CommRingCat.of k))}
    {e : (GroupScheme.baseChange (algebraBaseMap k Ω)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k Ω)).obj H}
    (D : Descent.FiniteStage.IsoModel k Ω e) (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω D.iso.hom y = levelPoints Ω e.hom y := by
  have hrec := D.recovery
  rw [FiniteStage.comparison_hom_eq, FiniteStage.comparison_hom_eq] at hrec
  exact levelPoints_eq_of_recovery Ω _ (by congr 1) _ _ _ hrec y

/-- Pulling back along any morphism of spectra compatible with the inclusions into `Ω` does
not change the action on points. -/
theorem levelPoints_pullHom_of_comp {L L' : Type u} [Field L] [Algebra k L] [Algebra L Ω]
    [IsScalarTower k L Ω] [Field L'] [Algebra k L'] [Algebra L' Ω] [IsScalarTower k L' Ω]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    (q : Spec (CommRingCat.of L') ⟶ Spec (CommRingCat.of L))
    (hz : Spec.map (CommRingCat.ofHom (algebraMap L' Ω)) ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (hf : q ≫ algebraBaseMap k L = algebraBaseMap k L')
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H)
    (y : G.affinePoints (CommAlgCat.of k Ω)) :
    levelPoints Ω (Descent.pullHom q hf hf f) y = levelPoints Ω f y := by
  apply Over.OverMorphism.ext
  rw [levelPoints_left, Descent.pullHom_eval, levelPoints_left' Ω f y _ hz]

theorem spec_inclusion_comp {E K : IntermediateField k Ω} (h : E ≤ K) :
    Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap E Ω)) := by
  rw [← Spec.map_comp]
  congr 1

theorem spec_inclusion_over {E K : IntermediateField k Ω} (h : E ≤ K) :
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) ≫
        algebraBaseMap k E = algebraBaseMap k K := by
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  rw [← Spec.map_comp]
  congr 1

set_option maxHeartbeats 20000 in
/-- An isomorphism over an intermediate field extends to any larger intermediate field
without changing its action on points. -/
theorem exists_levelPoints_of_le {G H : GroupScheme (Spec (CommRingCat.of k))}
    {E K : IntermediateField k Ω} (h : E ≤ K)
    (f : (GroupScheme.baseChange (algebraBaseMap k E)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj H) :
    ∃ g : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
        (GroupScheme.baseChange (algebraBaseMap k K)).obj H,
      ∀ y, levelPoints Ω g.hom y = levelPoints Ω f.hom y :=
  ⟨Descent.pullIso _ (spec_inclusion_over h) (spec_inclusion_over h) f,
    fun y => by
      rw [Descent.pullIso_hom]
      exact levelPoints_pullHom_of_comp _ (spec_inclusion_comp h) (spec_inclusion_over h) f.hom y⟩

theorem spec_self_comp (L : Type u) [Field L] [Algebra L Ω] :
    Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
  rw [← Spec.map_comp]
  congr 1

set_option maxHeartbeats 50000 in
/-- An isomorphism over a field `L` between `k` and `Ω` extends to `Ω` without changing its
action on points. -/
theorem exists_levelPoints_extend {G H : GroupScheme (Spec (CommRingCat.of k))}
    (L : Type u) [Field L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω]
    (f : (GroupScheme.baseChange (algebraBaseMap k L)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k L)).obj H) :
    ∃ g : (GroupScheme.baseChange (algebraBaseMap k Ω)).obj G ≅
        (GroupScheme.baseChange (algebraBaseMap k Ω)).obj H,
      ∀ y, levelPoints Ω g.hom y = levelPoints Ω f.hom y := by
  refine ⟨Descent.pullIso _ (spec_algebraMap_comp_algebraBaseMap k Ω L)
      (spec_algebraMap_comp_algebraBaseMap k Ω L) f, fun y => ?_⟩
  rw [Descent.pullIso_hom]
  apply Over.OverMorphism.ext
  rw [levelPoints_left, Descent.pullHom_eval, levelPoints_left' Ω f.hom y _ (spec_self_comp L)]

end IsoModel

end Langlands.GroupScheme
