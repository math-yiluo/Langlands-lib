import Langlands.Ngo.Local.GeometricArcCentre
import Langlands.Ngo.KostantCentralizerComponentsProof
import Langlands.GroupScheme.Reductive.CenterExistenceProof
import Langlands.Ngo.Local.GeometricCentrePoints
import Langlands.Ngo.Local.GeometricCentralReduction

/-! # Central representatives of a geometric specialization -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

private theorem ambient_map {S C : Scheme.{u}} (p : C ⟶ S) {Z G : GroupScheme S}
    (z : Z ⟶ G) : ((baseChange p).map z).hom.hom.left ≫ pullback.fst G.X.hom p =
      pullback.fst Z.X.hom p ≫ z.hom.hom.left := pullback.lift_fst _ _ _

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

private theorem sections_with_projection {k : Type u} [Field k]
    {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    (D : BasedDatum.{w,u,u}) (e : RootPairing.Equiv p.rootDatum D.datum)
    {K R : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [CommRing R] [Algebra R K]
    {C : Over (Spec (.of k))} (a : Spec (.of R) ⟶ C.left) (u : Spec (.of R) ⟶ Spec (.of K))
    (ha : a ≫ C.hom = u ≫ Spec.algebraMap k K) (hu : Spec.algebraMap R K ≫ u = 𝟙 _)
    {Z : GroupScheme (Spec (.of k))} [LocallyOfFiniteType Z.X.hom] (z : Z ⟶ G)
    (hz : IsSchemeTheoreticCenter z) {J : GroupScheme C.left}
    [Smooth ((baseChange a).obj J).X.hom] [IsAffineHom ((baseChange a).obj J).X.hom]
    (i : J ⟶ (baseChange C.hom).obj G) (f : (baseChange C.hom).obj Z ⟶ J)
    (hf : f ≫ i = (baseChange C.hom).map z) (hcomp : Function.Surjective
      ((baseChange (Spec.algebraMap R K ≫ a)).map f).hom.hom.left.continuous.connectedComponentsMap) :
    ∃ sec : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints ((baseChange a).obj J),
      Function.Surjective (reductionComponent K _ ∘ sec) ∧
      ∀ ψ, ∃ t : Lie.AffinePoints p.torus.toGrp K,
        t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ ∧
        (baseChangeBasePointsEquiv a J (sec ψ) ≫ i.hom.hom).left ≫ pullback.fst G.X.hom C.hom =
          u ≫ (t ≫ p.inclusion.hom.hom).left ∧
        ∀ m, SplitCharacterPoint.value m t = ψ (.ofAdd ((Q D).mkQ (e.weightEquiv m))) := by
  obtain ⟨sec, hsurj, hsec⟩ :=
    geometric_reduction C.hom (Spec.algebraMap k K) a u ha hu f hcomp
  obtain ⟨s, hs, hs'⟩ := exists_geometric_centre p D e K z hz
  refine ⟨sec ∘ s, hsurj.comp hs, fun ψ => ?_⟩
  obtain ⟨t, ht, hv⟩ := hs' ψ
  refine ⟨t, ?_, ?_, hv⟩
  · rw [ht, ← hz.2]
    exact ⟨s ψ, rfl⟩
  · obtain ⟨x, hx, hx'⟩ := hsec (s ψ)
    have hxf : baseChangeBasePointsEquiv a J (sec (s ψ)) ≫
        i.hom.hom = x ≫ ((baseChange C.hom).map z).hom.hom := by
      rw [hx, ← hf]
      exact Category.assoc _ _ _
    rw [Function.comp_apply, hxf, Over.comp_left, Category.assoc, ambient_map,
      ← Category.assoc, hx', ht, Over.comp_left, Category.assoc]

set_option maxHeartbeats 180000 in
/-- The centre supplies sections meeting every reduction component over a
geometric extension, with character values transported by the root datum equivalence. -/
theorem geometricArcCentre : GeometricArcCentreStatement.{u,w} := by
  intro k _ G _ p hg b hb χ hχ ε hε D e K R _ _ _ _ _ a u ha hu J H _ _
  obtain ⟨Z, z, hz⟩ := schemeTheoreticCenterExistence k G p.isConnectedReductive
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsClosedImmersion z.hom.hom.left := hz.1
  have : LocallyOfFiniteType Z.X.hom := by
    rw [← Over.w z.hom.hom]
    infer_instance
  obtain ⟨hk, hc⟩ := kostantCentralizerComponents p hg b hb χ hχ ε hε
  let C := toralBase k p.rootDatum
  let f := centerToRegularCentralizer b ε z hz hk
  have hf : f ≫ regularCentralizerInclusion b ε = (baseChange C.hom).map z := (hc z hz).1
  let w : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ C :=
    Over.homMk (Spec.algebraMap R K ≫ a) (by
      rw [Category.assoc, ha, ← Category.assoc, hu]
      exact Category.id_comp _)
  exact sections_with_projection (C := C) (J := J) p D e a u ha hu z hz
    (regularCentralizerInclusion b ε) f hf ((hc z hz).2.2 K w).2.1

end Langlands.Ngo.Local
