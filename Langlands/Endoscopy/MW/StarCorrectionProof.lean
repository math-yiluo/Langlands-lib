import Langlands.Endoscopy.MW.StarCorrection
import Langlands.GroupScheme.Reductive.PinnedInnerWeylCriterion
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Rational.ConjugateSection

/-! # Identifying the pinned lift of the star action with corrected descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine
set_option backward.isDefEq.respectTransparency false

namespace StarCorrection

private theorem inner {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : SplitPinning G) (E : G ≅ G) (T : P.torus ≅ P.torus)
    (hs : P.inclusion ≫ E.hom = CommGroupScheme.groupHom T.hom ≫ P.inclusion)
    (w : P.rootDatum.weylGroup) (hw : ∀ χ, w.val.weightMap χ = T.inv ≫ χ) :
    ∃ v : rationalPoints G, G.innerIso v = E := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence k G P.isConnectedReductive
  obtain ⟨x, hx⟩ := (P.exists_adjointPoint_iff_mem_weylGroup hq E T hs w.val hw).mpr w.property
  exact (IsFppfLocallyInner.of_adjointPoint q hq.isFppfQuotient hq.innerAction
    hq.innerAction_restrict x hx).exists_innerIso_of_isAlgClosed

private theorem point_square {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : SplitPinning G) (σ : k ≃+* k) (s : (P.baseChangeAlong σ).Iso P)
    (t : rationalPoints P.torus.toGrp) :
    rationalPoints.map P.inclusion (rationalPoints.map (CommGroupScheme.groupHom s.torusIso.hom)
      (baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) P.torus.toGrp t)) =
    rationalPoints.mapEquiv s.groupIso (baseChangeBasePoint
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) G (rationalPoints.map P.inclusion t)) := by
  let a := Spec.map (CommRingCat.ofHom σ.toRingHom)
  change (baseChangeBasePoint a P.torus.toGrp t ≫ (CommGroupScheme.groupHom s.torusIso.hom).hom.hom) ≫
    P.inclusion.hom.hom = baseChangeBasePoint a G (t ≫ P.inclusion.hom.hom) ≫ s.groupIso.hom.hom.hom
  rw [← baseChangeSectionHom_eq_baseChangeBasePoint, ← baseChangeSectionHom_eq_baseChangeBasePoint,
    baseChangeSectionHom_comp_map, Category.assoc, ← Grp.comp_hom_hom, ← s.square]
  rfl

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F k G) (σ : k ≃ₐ[F] k)

local notation "P" => d.toSplitPinning
local notation "S" => d.toSplitPinning.semilinearPinnedIso σ.toRingEquiv (d.starAction σ)
local notation "b" => algebraBaseMap F k
local notation "a" => galoisBaseMap F k σ
local notation "D" => descentBaseChangeIso (b) (a) (galoisBaseMap_over F k σ) G
local notation "T" => CommGroupScheme.descentBaseChangeIso (b) (a) (galoisBaseMap_over F k σ) d.torus

private theorem square :
    (P).inclusion ≫ ((D).symm ≪≫ (S).groupIso).hom =
      CommGroupScheme.groupHom ((T).symm ≪≫ (S).torusIso).hom ≫ (P).inclusion := by
  have hi : (P).inclusion ≫ (D).inv = CommGroupScheme.groupHom (T).inv ≫
      ((P).baseChangeAlong σ.toRingEquiv).inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have hn := descentBaseChangeIso_naturality (b) (a) (galoisBaseMap_over F k σ) d.inclusion
    change _ = (descentBaseChangeIso (b) (a) (galoisBaseMap_over F k σ) d.torus.toGrp).inv ≫
      (baseChange (a)).map ((baseChange (b)).map d.inclusion) ≫ (D).hom
    rw [hn, Iso.inv_hom_id_assoc]
    rfl
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hi, Category.assoc, (S).square,
    ← Category.assoc]
  rfl

private theorem character (w : (P).rootDatum.weylGroup)
    (hw : w.val * d.galoisAction σ = (d.starAction σ).val) (χ : characterLattice (P).torus) :
    w.val.weightMap χ = ((T).symm ≪≫ (S).torusIso).inv ≫ χ := by
  obtain ⟨ψ, rfl⟩ := (d.galoisAction σ).weightEquiv.surjective χ
  have h : w.val.weightMap ((d.galoisAction σ).weightEquiv ψ) =
      (d.starAction σ).val.weightMap ψ := by rw [← hw]; rfl
  rw [h, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have hg : (d.galoisAction σ).weightEquiv ψ = (T).inv ≫
      (CommGroupScheme.baseChange (a)).map ψ ≫ (Gm.commBaseChangeIso (a)).hom :=
    StarActionIndependence.galoisAction_weightMap_apply d σ ψ
  rw [hg, Iso.hom_inv_id_assoc]
  exact ((P).semilinearPinnedIso_character σ.toRingEquiv (d.starAction σ) ψ).symm

private theorem correction [IsAlgClosed k] :
    ∃ v : rationalPoints (baseChanged F k G),
      (S).groupIso = (D) ≪≫ (baseChanged F k G).innerIso v := by
  obtain ⟨w, hw⟩ := d.exists_weyl_mul_galoisAction_eq_starAction σ
  obtain ⟨v, hv⟩ := inner (P) _ _ (square d σ) w (character d σ w hw)
  refine ⟨v, ?_⟩
  rw [hv]
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

private theorem point_of_correction {K : Type u} [Field K]
    {A B : GroupScheme (Spec (CommRingCat.of K))}
    (E R : A ≅ B) (v : rationalPoints B) (h : E = R ≪≫ B.innerIso v)
    (x : rationalPoints A) (y : rationalPoints B) (hy : y = x ≫ R.hom.hom.hom) :
    rationalPoints.mapEquiv E x = v * y * v⁻¹ := by
  change x ≫ E.hom.hom.hom = _
  rw [h, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self, hy]

private def Lifts {K : Type u} [Field K] (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    (B : GroupScheme (Spec (CommRingCat.of K))) (f : MulAut (rationalPoints B))
    (R : (Over.pullback c).mapGrp.obj B ≅ B) : Prop :=
  ∀ x : rationalPoints B, f x = baseChangeBasePoint c B x ≫ R.hom.hom.hom

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Algebra F k] in
private theorem lifts_descent (c : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (b₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)) (hc : c ≫ b₀ = b₀)
    (G : GroupScheme (Spec (CommRingCat.of F)))
    (f : MulAut (rationalPoints ((baseChange b₀).obj G)))
    (hf : ∀ x : rationalPoints ((baseChange b₀).obj G), f x =
      baseChangeBasePoint c ((baseChange b₀).obj G) x ≫ (descentBaseChangeIso b₀ c hc G).hom.hom.hom) :
    Lifts c ((baseChange b₀).obj G) f (descentBaseChangeIso b₀ c hc G) := hf

private theorem corrected_points {K : Type u} [Field K] {F₀ : Type u} [Field F₀] [Algebra F₀ K]
    {B : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom B.X.hom]
    (p : SplitPinning B) (τ : K ≃ₐ[F₀] K) (s : (p.baseChangeAlong τ.toRingEquiv).Iso p)
    (v : rationalPoints B) (f : MulAut (rationalPoints B))
    (R : (Over.pullback (galoisBaseMap F₀ K τ)).mapGrp.obj B ≅ B)
    (hv : s.groupIso = R ≪≫ B.innerIso v)
    (hf : Lifts (galoisBaseMap F₀ K τ) B f R) :
    SemiPin p p τ.toRingEquiv (f.trans (MulAut.conj v)) ∧
    ∀ t, rationalPoints.map p.inclusion (rationalPoints.map (CommGroupScheme.groupHom s.torusIso.hom)
        (baseChangeBasePoint (galoisBaseMap F₀ K τ) p.torus.toGrp t)) =
      v * f (rationalPoints.map p.inclusion t) * v⁻¹ := by
  have h (x : rationalPoints B) :
      rationalPoints.mapEquiv s.groupIso
        (baseChangeBasePoint (galoisBaseMap F₀ K τ) B x) =
        v * f x * v⁻¹ := point_of_correction s.groupIso R v hv _ _ (hf x)
  refine ⟨⟨s, h⟩, fun t => ?_⟩
  exact (point_square p τ.toRingEquiv s t).trans (h _)

private theorem geometric (v : rationalPoints (baseChanged F k G))
    (hv : (S).groupIso = (D) ≪≫ (baseChanged F k G).innerIso v) :
    IsCorrection (P) σ v ∧ ∀ t, rationalPoints.map (P).inclusion (starTorusPoint d σ t) =
      v * rationalConjugate F k G σ (rationalPoints.map (P).inclusion t) * v⁻¹ :=
  corrected_points (B := (baseChange (b)).obj G) (P) σ (S) v (rationalConjugate F k G σ) (D) hv
    (lifts_descent (a) (b) (galoisBaseMap_over F k σ) G (rationalConjugate F k G σ)
      (rationalConjugate_eq_baseChange_descent (G := G) F k σ))

end StarCorrection

/-- The star action is realized by ordinary descent and an inner correction. -/
theorem starCorrection : StarCorrectionStatement.{u} := by
  intro F k _ _ _ _ G _ _ d σ
  obtain ⟨v, hv⟩ := StarCorrection.correction d σ
  exact ⟨v, hv, StarCorrection.geometric d σ v hv⟩

end Langlands.Endoscopy.MW
