import Langlands.Endoscopy.MW.SemiPin
import Langlands.Endoscopy.MW.CentralTransportProof
import Langlands.GroupScheme.Rational.ConjugateSection

/-! # Composition and cancellation for semilinear pinned maps -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

attribute [local instance] SplitPinning.towerAffine
open private CentralFibre.Pinned CentralFibre.Pinned.inverse CentralFibre.points_trans
  from Langlands.Endoscopy.MW.CentralTransportProof

namespace SemiPin

private theorem tower {S T U : Scheme.{u}} (a : T ⟶ S) (b : U ⟶ T) (c : U ⟶ S)
    (h : b ≫ a = c) (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    baseChangeBasePoint b ((baseChange a).obj G) (baseChangeBasePoint a G x) ≫
      (Descent.pullbackComparison a b c h G).hom.hom.hom = baseChangeBasePoint c G x := by
  let y := baseChangeBasePoint a G x
  let z := baseChangeBasePoint b ((baseChange a).obj G) y
  let D := Descent.pullbackComparison a b c h G
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · calc
      _ = z.left ≫ D.hom.hom.hom.left ≫ pullback.fst G.X.hom c := Category.assoc _ _ _
      _ = z.left ≫ pullback.fst ((baseChange a).obj G).X.hom b ≫ pullback.fst G.X.hom a :=
          congrArg (z.left ≫ ·) (Descent.pullbackComparison_hom_fst a b c h G)
      _ = (z.left ≫ pullback.fst ((baseChange a).obj G).X.hom b) ≫ pullback.fst G.X.hom a :=
          (Category.assoc _ _ _).symm
      _ = b ≫ y.left ≫ pullback.fst G.X.hom a :=
          (congrArg (· ≫ pullback.fst G.X.hom a)
            (baseChangeBasePoint_fst b ((baseChange a).obj G) y)).trans (Category.assoc _ _ _)
      _ = b ≫ a ≫ x.left := congrArg (b ≫ ·) (baseChangeBasePoint_fst a G x)
      _ = c ≫ x.left := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.left) h)
      _ = _ := (baseChangeBasePoint_fst c G x).symm
  · exact (Over.w (z ≫ D.hom.hom.hom)).trans (Over.w (baseChangeBasePoint c G x)).symm

variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  {σ τ : k ≃+* k}

private theorem natural (σ : k ≃+* k) (a : G ≅ H) (x : rationalPoints G) :
    rationalPoints.mapEquiv ((baseChange (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapIso a) (baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) G x) =
      baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) H (rationalPoints.mapEquiv a x) := by
  change baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) G x ≫ ((baseChange (Spec.map (CommRingCat.ofHom σ.toRingHom))).map a.hom).hom.hom =
    baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) H (x ≫ a.hom.hom.hom)
  rw [← GaloisPointComparison.baseChangeSectionHom_eq_baseChangeBasePoint,
    ← GaloisPointComparison.baseChangeSectionHom_eq_baseChangeBasePoint,
    baseChangeSectionHom_naturality]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {r : SplitPinning J}
  {f : rationalPoints G ≃* rationalPoints H} {g : rationalPoints H ≃* rationalPoints J}

private theorem towerInv {S T U : Scheme.{u}} (a : T ⟶ S) (b : U ⟶ T) (c : U ⟶ S)
    (h : b ≫ a = c) (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    ∀ E : (baseChange b).obj ((baseChange a).obj G) ≅ (baseChange c).obj G,
    E = Descent.pullbackComparison a b c h G →
    baseChangeBasePoint c G x ≫ E.inv.hom.hom =
      baseChangeBasePoint b ((baseChange a).obj G) (baseChangeBasePoint a G x) := by
  rintro _ rfl
  rw [← tower a b c h G x, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id]
  exact Category.comp_id _

omit [IsAffineHom G.X.hom] in
private theorem invAux {a b c : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)}
    {E : (baseChange b).obj ((baseChange a).obj G) ≅ (baseChange c).obj G}
    {h : b ≫ a = c} (e : E = Descent.pullbackComparison a b c h G) (x : rationalPoints G) :
    rationalPoints.mapEquiv E.symm (baseChangeBasePoint c G x) =
      baseChangeBasePoint b ((baseChange a).obj G) (baseChangeBasePoint a G x) :=
  towerInv a b c h G x E e

private theorem inv (σ τ : k ≃+* k) (p : SplitPinning G) (x : rationalPoints G) :
    rationalPoints.mapEquiv (p.baseChangeAlongTowerIso σ τ).groupIso.symm
        (baseChangeBasePoint (Spec.map (CommRingCat.ofHom (σ.trans τ).toRingHom)) G x) =
      baseChangeBasePoint (Spec.map (CommRingCat.ofHom τ.toRingHom))
        ((baseChange (Spec.map (CommRingCat.ofHom σ.toRingHom))).obj G)
        (baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) G x) :=
  invAux (p.baseChangeAlongTowerIso_groupIso σ τ) x

theorem pre (hf : SemiPin p q σ f) (a : r.Iso p) :
    SemiPin r q σ ((rationalPoints.mapEquiv a.groupIso).trans f) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨(a.baseChangeAlong σ).trans b, fun x => ?_⟩
  change rationalPoints.mapEquiv (((baseChange (Spec.map (CommRingCat.ofHom σ.toRingHom))).mapIso a.groupIso) ≪≫ b.groupIso)
    (baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) J x) = _
  rw [CentralFibre.points_trans, natural, hb]
  rfl

theorem post (hf : SemiPin p q σ f) (a : q.Iso r) :
    SemiPin p r σ (f.trans (rationalPoints.mapEquiv a.groupIso)) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b.trans a, fun x => ?_⟩
  change rationalPoints.mapEquiv (b.groupIso ≪≫ a.groupIso) _ = _
  rw [CentralFibre.points_trans, hb]
  rfl

variable [IsAlgClosed k]

set_option maxHeartbeats 600000 in
theorem comp (hf : SemiPin p q σ f) (hg : SemiPin q r τ g) :
    SemiPin p r (σ.trans τ) (f.trans g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := CentralFibre.Pinned.inverse
    (show CentralFibre.Pinned _ _ (p.baseChangeAlongTowerIso σ τ).groupIso from
      ⟨p.baseChangeAlongTowerIso σ τ, rfl⟩)
  refine ⟨(c.trans (a.baseChangeAlong τ)).trans b, fun x => ?_⟩
  change rationalPoints.mapEquiv ((c.groupIso ≪≫ (baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).mapIso a.groupIso) ≪≫
    b.groupIso) (baseChangeBasePoint (Spec.map (CommRingCat.ofHom (σ.trans τ).toRingHom)) G x) = _
  rw [hc, CentralFibre.points_trans, CentralFibre.points_trans, inv, natural, ha, hb]
  rfl

variable [LocallyOfFiniteType H.X.hom]

theorem cancel (hf : SemiPin p q σ f) (E : H ≅ J) :
    SemiPin p r σ (f.trans (rationalPoints.mapEquiv E)) ↔ ∃ a : q.Iso r, a.groupIso = E := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hf
    obtain ⟨c, hc⟩ := CentralFibre.Pinned.inverse
      (show CentralFibre.Pinned _ _ a.groupIso from ⟨a, rfl⟩)
    refine ⟨c.trans b, ?_⟩
    have : Smooth H.X.hom := q.isConnectedReductive.smooth
    have : IsReduced H.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ H.X.hom
    apply Iso.ext
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    change rationalPoints.mapEquiv (c.groupIso ≪≫ b.groupIso) (f x) =
      rationalPoints.mapEquiv E (f x)
    rw [hc, CentralFibre.points_trans, ← ha x,
      ← CentralFibre.points_trans a.groupIso a.groupIso.symm, Iso.self_symm_id]
    change rationalPoints.mapEquiv b.groupIso (_ ≫ 𝟙 _) = _
    rw [Category.comp_id, ha, hb]
    rfl
  · rintro ⟨a, rfl⟩
    exact hf.post a

end SemiPin

theorem semiPin : SemiPinStatement.{u} := by
  intro k _ _ G H J _ _ _ _ p q r σ f hf
  exact ⟨fun _ _ hg => hf.comp hg, hf.pre, hf.cancel⟩

end Langlands.Endoscopy.MW
