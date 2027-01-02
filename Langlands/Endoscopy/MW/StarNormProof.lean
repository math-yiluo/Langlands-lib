import Langlands.Endoscopy.MW.StarNorm
import Langlands.Endoscopy.MW.LatticeNormProof
import Langlands.Endoscopy.MW.StarCorrectionProof

/-! # Passing from the corrected star actions to conjugate norm points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer
open private PinnedWeyl.fixesOrigin from Langlands.Endoscopy.MW.PinnedWeylProof
universe u

attribute [local instance] SplitPinning.towerAffine
set_option backward.isDefEq.respectTransparency false

namespace StarNorm
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (P : SplitPinning G) (Q : SplitPinning H) (τ : k ≃+* k)
  (a : P.basedRootDatumAut) (b : Q.basedRootDatumAut)

private local instance {p : SplitPinning G} : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

local notation "c" => Spec.map (CommRingCat.ofHom τ.toRingHom)

private theorem character (χ : characterLattice P.torus) :
    (P.semilinearPinnedIso τ a).torusIso.hom ≫ a.val.weightEquiv χ =
      (CommGroupScheme.baseChange (c)).map χ ≫ (Gm.commBaseChangeIso (c)).hom := by
  have he : a.val.weightEquiv χ = (P.semilinearPinnedIso τ a).torusIso.inv ≫
      (CommGroupScheme.baseChange (c)).map χ ≫ (Gm.commBaseChangeIso (c)).hom :=
    (P.semilinearPinnedIso_character τ a χ).symm
  rw [he, Iso.hom_inv_id_assoc]

private theorem square (r : P.torus ≅ P.torus) (ξ : P.torus ⟶ Q.torus)
    (h : ∀ χ : characterLattice Q.torus,
      r.inv ≫ a.val.weightEquiv (ξ ≫ χ) = ξ ≫ b.val.weightEquiv χ) :
    (P.semilinearPinnedIso τ a).torusIso.hom ≫ r.hom ≫ ξ =
      (CommGroupScheme.baseChange (c)).map ξ ≫ (Q.semilinearPinnedIso τ b).torusIso.hom := by
  apply Q.isSplitTorus.hom_ext_of_characters
  intro ψ
  obtain ⟨χ, rfl⟩ := b.val.weightEquiv.surjective ψ
  rw [Category.assoc, Category.assoc, Category.assoc, ← h, Iso.hom_inv_id_assoc,
    character P τ a, character Q τ b, Functor.map_comp, Category.assoc]

private def starPoint (t : rationalPoints P.torus.toGrp) : rationalPoints P.torus.toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom (P.semilinearPinnedIso τ a).torusIso.hom)
    (baseChangeBasePoint (c) P.torus.toGrp t)

private theorem sections (r : P.torus ≅ P.torus) (ξ : P.torus ⟶ Q.torus)
    (h : ∀ χ : characterLattice Q.torus,
      r.inv ≫ a.val.weightEquiv (ξ ≫ χ) = ξ ≫ b.val.weightEquiv χ)
    (t : rationalPoints P.torus.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom ξ)
      (rationalPoints.map (CommGroupScheme.groupHom r.hom) (starPoint P τ a t)) =
    starPoint Q τ b (rationalPoints.map (CommGroupScheme.groupHom ξ) t) := by
  have he := congrArg CommGroupScheme.groupHom (square P Q τ a b r ξ h)
  change CommGroupScheme.groupHom (P.semilinearPinnedIso τ a).torusIso.hom ≫
      CommGroupScheme.groupHom r.hom ≫ CommGroupScheme.groupHom ξ =
    (baseChange (c)).map (CommGroupScheme.groupHom ξ) ≫
      CommGroupScheme.groupHom (Q.semilinearPinnedIso τ b).torusIso.hom at he
  simp only [starPoint, rationalPoints.map_apply, ← baseChangeSectionHom_eq_baseChangeBasePoint,
    baseChangeSectionHom_comp_map, Category.assoc, ← Grp.comp_hom_hom, he]

private theorem normalizes (n : normalizerPoints P.inclusion) (t : rationalPoints P.torus.toGrp) :
    rationalPoints.map P.inclusion (rationalPoints.map (CommGroupScheme.groupHom
      (normalizingAut P.inclusion n).hom) t) =
      n.val * rationalPoints.map P.inclusion t * n.val⁻¹ := by
  have hn := isNormalizingPoint_normalizingAut P.inclusion n
  rw [IsNormalizingPoint] at hn
  rw [rationalPoints.map_apply P.inclusion (rationalPoints.map _ _), rationalPoints.map_apply,
    rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ← hn,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_rationalPoint]

private theorem undo {A : Type*} [Group A] (x n v : A) :
    x = (n * v)⁻¹ * (n * (v * x * v⁻¹) * n⁻¹) * (n * v) := by group

private theorem realize [CharZero k] [IsAlgClosed k] {α : G ≅ G} (L : LatticeNorm P Q α)
    (w : P.rootDatum.weylGroup) (hw : Commute L.a.indexEquiv w.val.indexEquiv)
    (h : ∀ χ, w.val.weightEquiv (a.val.weightEquiv (L.f χ)) = L.f (b.val.weightEquiv χ))
    (v : rationalPoints G) (y : rationalPoints H)
    (g : MulAut (rationalPoints G)) (j : MulAut (rationalPoints H))
    (hg : ∀ t, rationalPoints.map P.inclusion (starPoint P τ a t) =
      v * g (rationalPoints.map P.inclusion t) * v⁻¹)
    (hj : ∀ t, rationalPoints.map Q.inclusion (starPoint Q τ b t) =
      y * j (rationalPoints.map Q.inclusion t) * y⁻¹) :
    ∃ n : rationalPoints G, (rationalTwist α).conj n L.e = L.e ∧ ∀ t, ∃ s,
      g (L.chart.sourceT t) = (n * v)⁻¹ * L.chart.sourceT s * (n * v) ∧
      j (L.chart.targetT (L.chart.ξPoints t)) = y⁻¹ * L.chart.targetT (L.chart.ξPoints s) * y := by
  obtain ⟨n, hn, he⟩ := (pinnedWeyl (G := G) (H := H)).1 P L.a w hw
  have hf := (((latticeNorm (G := G) (H := H) (α := α)).1 L).1 L.chart.ξ).mp rfl
  rw [← hf, ← he] at h
  have hs := sections P Q τ a b (normalizingAut P.inclusion n) L.chart.ξ h
  rw [L.pinned] at hn
  refine ⟨n.val, PinnedWeyl.fixesOrigin hn, fun t => ?_⟩
  let s := rationalPoints.map (CommGroupScheme.groupHom (normalizingAut P.inclusion n).hom)
    (starPoint P τ a t)
  refine ⟨s, ?_, ?_⟩
  · have ht : L.chart.sourceT s = n.val * (v * g (L.chart.sourceT t) * v⁻¹) * n.val⁻¹ :=
      (normalizes P n _).trans (by rw [hg]; rfl)
    rw [ht]
    exact undo _ _ _
  · have ht : L.chart.ξPoints s = starPoint Q τ b (L.chart.ξPoints t) := hs t
    have ht' : L.chart.targetT (L.chart.ξPoints s) =
        y * j (L.chart.targetT (L.chart.ξPoints t)) * y⁻¹ := by
      rw [ht]
      exact hj _
    rw [ht']
    group

end StarNorm

/-- The Weyl correction of the star actions supplies inner corrections of the norm chart. -/
theorem starNorm : StarNormStatement.{u} := by
  intro F k _ _ _ _ _ G H _ _ _ _ d d' α L σ h
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨v, _, hv, hg⟩ := starCorrection d σ
  obtain ⟨y, _, _, hj⟩ := starCorrection d' σ
  obtain ⟨n, hn, hs⟩ := StarNorm.realize d.toSplitPinning d'.toSplitPinning σ.toRingEquiv
    (d.starAction σ) (d'.starAction σ) L w hw he v y
    (rationalConjugate F k G σ) (rationalConjugate F k H σ) hg hj
  exact ⟨v, n, y, hv, hn, hs⟩

end Langlands.Endoscopy.MW
