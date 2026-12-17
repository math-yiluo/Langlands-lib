import Langlands.Ngo.Counting.CompactTranslation
import Langlands.Ngo.Counting.ConnectedFamilyProof
import Langlands.Ngo.Counting.GeometricCompactProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FieldSeparatedProof

/-! # Translation pullbacks through geometric components -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- A parameter scheme mapping to the acting group gives a family of translations
on the base change. Its fibres are the relative translations on all scheme tests. -/
private theorem translationFamily {S B : Scheme.{u}} {G : GroupScheme S} {X P : Over S}
    (a : SchemeAction G X) (f : B ⟶ S) (j : P ⟶ G.X) :
    let T := (Over.pullback f).obj P
    let Y := (Over.pullback f).obj X
    ∃ h : T ⊗ Y ≅ T ⊗ Y, h.hom ≫ fst T Y = fst T Y ∧
      ∀ p : Over.mk f ⟶ P, ∃ t : Over.mk (𝟙 B) ⟶ T,
        familyInclusion Y t ≫ h.hom = a.relativeTranslation f (p ≫ j) ≫ familyInclusion Y t := by
  intro T Y
  let adj := Over.mapPullbackAdj f
  let m (b : (Over.map f).obj T ⟶ G.X) : T ⊗ Y ⟶ T ⊗ Y :=
    lift (fst T Y) (adj.homEquiv _ X (a.act ((Over.map f).map (fst T Y) ≫ b)
      ((adj.homEquiv _ X).symm (snd T Y))))
  have first (b) : m b ≫ fst T Y = fst T Y := lift_fst _ _
  have second (b) {Z : Over B} (d : Z ⟶ T ⊗ Y) :
      (adj.homEquiv Z X).symm (d ≫ m b ≫ snd T Y) =
        a.act ((Over.map f).map (d ≫ fst T Y) ≫ b) ((adj.homEquiv Z X).symm (d ≫ snd T Y)) := by
    dsimp only [m]
    rw [lift_snd, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      a.naturality, Functor.map_comp, Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  have cancel (b) : m b ≫ m b⁻¹ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, first, first, Category.id_comp]
    · apply (adj.homEquiv _ X).symm.injective
      rw [Category.assoc, second, first, Category.id_comp]
      have e := second b (𝟙 (T ⊗ Y))
      simp only [Category.id_comp] at e
      rw [e, ← a.act_mul, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, a.act_one]
  let b := (adj.homEquiv T P).symm (𝟙 T) ≫ j
  refine ⟨⟨m b, m b⁻¹, cancel b, by simpa only [inv_inv] using cancel b⁻¹⟩, first b, ?_⟩
  intro p
  let t := adj.homEquiv (Over.mk (𝟙 B)) P (SchemeAction.parameter f _ ≫ p)
  have ht : (Over.map f).map t ≫ b = SchemeAction.parameter f _ ≫ p ≫ j := by
    dsimp only [b]
    rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left_symm, Category.comp_id]
    dsimp only [t]
    rw [Equiv.symm_apply_apply, Category.assoc]
  have hu : (Over.map f).map (toUnit Y) ≫ SchemeAction.parameter f (Over.mk (𝟙 B)) =
      SchemeAction.parameter f Y := Over.OverMorphism.ext (Over.w (toUnit Y))
  refine ⟨t, ?_⟩
  change familyInclusion Y t ≫ m b = _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, first, familyInclusion, lift_fst]
    rw [← Category.assoc, comp_toUnit]
  · apply (adj.homEquiv _ X).symm.injective
    rw [Category.assoc, second, Category.assoc, familyInclusion, lift_fst, lift_snd,
      Category.comp_id, Functor.map_comp, Category.assoc, ht, ← Category.assoc, hu]
    simpa only [Category.id_comp] using (a.relativeTranslation_apply f (p ≫ j) (𝟙 Y)).symm

section Frobenius

variable {k : Type u} [Field k] [Finite k]

/-- The model Frobenius of the test scheme cancels the geometric action on points. -/
private theorem frobenius_point (G : CommGroupScheme (Spec (.of k))) (p : geometricPoints k G) :
    overFrobenius _ ≫ geometricFrobeniusOnPoints k G.toGrp p = p := by
  rw [← comp_overFrobenius]
  apply Over.OverMorphism.ext
  let σ := geometricFrobeniusField k
  change (σ.hom ≫ p.left) ≫ (overFrobenius G.X).left = p.left
  have hσ : σ.inv = Spec.map (powCardPowRingHom k (AlgebraicClosure k) 1) := by
    simpa only [Nat.zero_add, Iso.pow_one] using geometricFrobeniusField_pow_inv (k := k) 0
  have h := isFrobenius_overFrobenius_left G.X (σ.hom ≫ p.left)
    (powCardPowRingHom k (AlgebraicClosure k) 1) (fun y => by rw [powCardPowRingHom_apply, pow_one])
  rw [h, ← hσ]
  exact σ.inv_hom_id_assoc (show Spec (.of (AlgebraicClosure k)) ⟶ G.X.left from p.left)

/-- On the adjoint test over the ground field, the Frobenius acts by
precomposition. It cancels the twist of the translation parameter. -/
private theorem frobenius_translation {G : GroupScheme (Spec (.of k))} {X : Over (Spec (.of k))}
    (a : SchemeAction G X) {B : Scheme.{u}} (f : B ⟶ Spec (.of k))
    (p q : Over.mk f ⟶ G.X) (hp : overFrobenius _ ≫ q = p) :
    (Over.pullback f).map (overFrobenius X) ≫ a.relativeTranslation f p =
      a.relativeTranslation f q ≫ (Over.pullback f).map (overFrobenius X) := by
  let Y := (Over.pullback f).obj X
  apply ((Over.mapPullbackAdj f).homEquiv Y X).symm.injective
  have h := a.relativeTranslation_apply f q (𝟙 Y)
  rw [Category.id_comp] at h
  rw [a.relativeTranslation_apply, Adjunction.homEquiv_naturality_right_symm, h,
    comp_overFrobenius, a.naturality, ← Category.assoc, ← comp_overFrobenius, Category.assoc, hp]
  have e := (Over.mapPullbackAdj f).homEquiv_naturality_right_symm (𝟙 Y) (overFrobenius X)
  rw [Category.id_comp, comp_overFrobenius] at e
  rw [e]

private theorem geometricTranslation_frobenius (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (p : geometricPoints k G) :
    let Φ := baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom
    Φ ≫ (geometricTranslation k G a p).hom =
      (geometricTranslation k G a (geometricFrobeniusOnPoints k G.toGrp p)).hom ≫ Φ := by
  dsimp only [baseChangeModelFrobenius, Iso.refl_hom]
  rw [Category.id_comp, AlgebraicGeometry.ProEtale.CondensedRing.frobeniusIterate_one]
  exact frobenius_translation a (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    p _ (frobenius_point G p)

end Frobenius

/-- Equal proper endomorphisms give equal pullbacks, independently of the proofs
of properness used to form the two maps. -/
private theorem compactMap_congr (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] {Y : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] (i : ℤ)
    {g h : Y ⟶ Y} [IsProper g.left] [IsProper h.left] (e : g = h) :
    compactMap ℓ i g = compactMap ℓ i h := by
  subst h
  rfl

/-- Restrict the family to the geometric identity component and compare its
fibre at a given point to its fibre at the unit. -/
private theorem neutral_translation
    (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X) (i : ℤ)
    (p : affinePoints (finiteTypeIdentityComponent G.toGrp) (CommAlgCat.of k (AlgebraicClosure k))) :
    compactTranslation ℓ k G a i (neutralInclusion k G p) = compactTranslation ℓ k G a i 1 := by
  let H := finiteTypeIdentityComponent G.toGrp
  let f := IdentityComponent.FiniteType.specMap (algebraMap k (AlgebraicClosure k))
  let T := (geometricBaseChange k (AlgebraicClosure k)).obj H.X
  let Y := (geometricBaseChange k (AlgebraicClosure k)).obj X
  have : QuasiCompact H.X.hom := quasiCompact_of_locallyOfFiniteType_connected H
  have : IsSeparated H.X.hom := fieldSeparated k H
  have : ConnectedSpace T.left :=
    inferInstanceAs (ConnectedSpace ((GroupScheme.baseChange
      (IdentityComponent.FiniteType.specMap (algebraMap k (AlgebraicClosure k)))).obj
        (finiteTypeIdentityComponent G.toGrp)).X.left)
  obtain ⟨h, hh, ht⟩ := translationFamily a f (finiteTypeIdentityComponentι G.toGrp).hom.hom
  obtain ⟨s, hs⟩ := ht p
  obtain ⟨t, hu⟩ := ht 1
  rw [← map_one (neutralInclusion k G)]
  exact connectedFamily ℓ (AlgebraicClosure k) Y T h hh s t
    (geometricTranslation k G a (neutralInclusion k G p))
    (geometricTranslation k G a (neutralInclusion k G 1)) hs hu i

/-- Connected-family invariance gives the representation of the geometric component
group and the conjugation law for model Frobenius pullback. -/
theorem compactTranslationAction : CompactTranslationStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ G _ X _ _ _ a i F c σ
  let Y := (geometricBaseChange k (AlgebraicClosure k)).obj X
  let Φ := baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom
  let T := geometricTranslation k G a
  let f := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  obtain ⟨-, -, hId, hComp⟩ := geometricCompact ℓ (AlgebraicClosure k) Y
  refine ⟨(hComp Y Φ).1 inferInstance inferInstance i, ?_⟩
  let r : geometricPoints k G →* Module.End (PadicAlgCl ℓ) (compactGroup ℓ Y i) :=
    { toFun := compactTranslation ℓ k G a i
      map_one' := by
        apply Eq.trans _ (hId i)
        exact compactMap_congr ℓ i (g := (T 1).hom) (a.relativeTranslation_one f)
      map_mul' := by
        intro p q
        rw [Module.End.mul_eq_comp]
        apply Eq.trans _ ((hComp Y (T q).hom).2 Y (T p).hom i)
        apply compactMap_congr
        rw [mul_comm]
        exact (a.relativeTranslation_comp f p q).symm }
  have hk : (neutralInclusion k G).range ≤ r.ker := by
    rintro _ ⟨p, rfl⟩
    exact (neutral_translation ℓ k G a i p).trans (map_one r)
  refine ⟨QuotientGroup.lift _ r hk, fun p => ⟨rfl, ?_⟩⟩
  change F * compactTranslation ℓ k G a i p = compactTranslation ℓ k G a i (σ p) * F
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact ((hComp Y (T p).hom).2 Y Φ i).symm.trans
    ((compactMap_congr ℓ i (geometricTranslation_frobenius G a p)).trans
      ((hComp Y Φ).2 Y (T (σ p)).hom i))

end Langlands.Ngo.Counting
