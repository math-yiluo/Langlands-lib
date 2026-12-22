import Langlands.Endoscopy.Weighted.CoverInnerAction
import Langlands.Endoscopy.Weighted.CoverWeightedMotion
import Langlands.Endoscopy.Weighted.CentralizerWall
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy

/-! # Restricting an action fixing the torus of the Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily RationalLie CentralizerArrangement

universe u v w w'

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

namespace LeviTorus

variable {F : Type u} [Field F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {i : A.toGrp ⟶ G}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : Finset E}
  {Rr : RootRealization i R} {m : M ⟶ G}
  (V : LeviTorus Rr m (𝟙 G) (MulEquiv.refl _)) (e : G ≅ G)
  (he : (CommGroupScheme.groupHom V.f ≫ i) ≫ e.hom = CommGroupScheme.groupHom V.f ≫ i)

include he in
theorem restricts :
    ∃ l : M ⟶ M, l ≫ m = m ≫ e.hom ∧ V.fM ≫ l = V.fM := by
  have hc := V.centralizer.torusCentralizer_of_iso_square (b := CommGroupScheme.groupHom V.f ≫ i)
    (Iso.refl _) e (by rw [he, Iso.refl_hom, Category.id_comp])
  let l := V.centralizer.liftOfLE (m ≫ e.hom) hc.2.le
  have hl : l ≫ m = m ≫ e.hom := V.centralizer.liftOfLE_comp _ _
  refine ⟨l, hl, V.centralizer.hom_ext ?_⟩
  rw [Category.assoc, hl, ← Category.assoc, V.inLevi, he]

theorem invariant (l : M ⟶ M) (hl : V.fM ≫ l = V.fM) (χ : rationalCharacters M)
    (x : rationalPoints M) :
    rationalCharacterEval χ (rationalPoints.map l x) = rationalCharacterEval χ x := by
  have h : characterRestrict l χ = χ := by
    apply congrArg Subtype.val (V.injective ⟨characterRestrict l χ, fun _ => rfl⟩
      ⟨χ, fun _ => rfl⟩ _)
    change Additive.ofMul (V.fM ≫ l ≫ χ.toMul) = Additive.ofMul (V.fM ≫ χ.toMul)
    rw [← Category.assoc, hl]
  rw [← rationalCharacterEval_characterRestrict, h]

variable [FiniteDimensional ℝ E]

include he in
theorem radical (N : Finset E → Subgroup (rationalPoints G)) (hN : Rr.RealizesUnipotent V.f N)
    (p : Finset E) (hp : p ∈ parabolics R (Rr.subtorusSpace V.f))
    (x : rationalPoints G) (hx : x ∈ N p) : rationalPoints.map e.hom x ∈ N p := by
  obtain ⟨ν, hν, rfl⟩ := Rr.exists_regular_cocharacter V.f hp
  rw [hN ν hν] at hx ⊢
  let ν₀ := CommGroupScheme.groupHom (ν ≫ V.f) ≫ i
  have hf : ν₀ ≫ e.hom = ν₀ := by
    change ((CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f) ≫ i) ≫ e.hom =
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f) ≫ i
    rw [Category.assoc (CommGroupScheme.groupHom ν), Category.assoc (CommGroupScheme.groupHom ν), he]
  have hle := Dynamic.unipotent_le_comap ν₀ e.hom
  rw [hf] at hle
  exact hle _ hx

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom M.X.hom] {B : LocalFieldIntegralModel F G}

include he in
/-- Pointwise fixation of the defining torus suffices for all character
    and radical conditions in the Iwasawa decomposition. -/
def fixedIwasawa
    (D : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints G)))
      (unitOfModel B) M R (Rr.subtorusSpace V.f)) (hm : D.embedM = rationalPoints.map m)
    (hN : Rr.RealizesUnipotent V.f D.N)
    (hK : ∀ x ∈ B.integralPoints, rationalPoints.map e.hom x ∈ B.integralPoints) :
    D.IwasawaMap where
  map := rationalPoints.map e.hom
  levi := rationalPoints.map (V.restricts e he).choose
  embeds x := by
    rw [hm]
    have h := congrArg (fun f : M ⟶ G => rationalPoints.map f x) (V.restricts e he).choose_spec.1
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] at h ⊢
    exact h.symm
  chars χ x := V.invariant _ (V.restricts e he).choose_spec.2 χ.val x
  radical := V.radical e he D.N hN
  level := hK

end LeviTorus

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}

attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {H₀ : GroupScheme (Spec (CommRingCat.of F))} {J : LocalFieldIntegralModel F H₀}
  (E₁ : CoverLieMotion.CommonAdjoint D.hom J) (z : J.integralSections)

/-- The covering motion with its Iwasawa data obtained from the
    centralizer of the fixed split torus. -/
def weightedMotion (Z : A.CoverCells D)
    (he : (CommGroupScheme.groupHom A.V.f ≫ A.i₀) ≫ (E₁.originalIso z).hom =
      CommGroupScheme.groupHom A.V.f ≫ A.i₀) : WeightedMotion Z where
  motion := E₁.motion z
  iwasawa := A.V.fixedIwasawa (E₁.originalIso z) he Z.CH.centralizer Z.actual.2.2.2.2.2.2.2.1
    Z.actual.2.2.2.2.2.2.2.2.2.2.1 (fun x hx => ((E₁.motion z).level x).mpr hx)
  eq_map _ := rfl

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
