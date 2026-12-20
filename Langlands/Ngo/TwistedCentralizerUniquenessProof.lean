import Langlands.Ngo.TwistedCentralizerUniqueness
import Langlands.Ngo.TwistedRegularComparisonProof
import Langlands.Ngo.LieOrbitDominance
import Langlands.Ngo.FramedDominance

/-! # Detecting comparisons on the regular open -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

private theorem factor_dense {X Y Z : Scheme.{u}} (p : X ⟶ Y) (i : Y ⟶ Z) [Surjective p]
    (h : QuasiCompact (p ≫ i)) (hd : IsSchemeTheoreticallyDominant (p ≫ i)) :
    QuasiCompact i ∧ IsSchemeTheoreticallyDominant i := by
  refine ⟨⟨fun U ho hc => ?_⟩, ⟨bot_unique ((p.le_ker_comp i).trans hd.ker_eq_bot.le)⟩⟩
  have h' : IsCompact (p ⁻¹' (i ⁻¹' U)) := h.isCompact_preimage U ho hc
  rw [← Set.image_preimage_eq (i ⁻¹' U) (inferInstance : Surjective p).surj]
  exact h'.image p.continuous

section

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} [IsAffineHom G.X.hom]
  [IsAffineHom Z.hom] [IsAffineHom C.hom] (b : SchemeAction G Z) (χ : Z ⟶ C)
  (ε : C ⟶ Z) (W : Z.left.Opens)

/-- Schematic density gives uniqueness of extension once the comparison on
the section orbit is fixed by transport. -/
theorem extension_unique_of_dense_orbit
    (hχ : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z), b.act g x ≫ χ = x ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) (ho : SmoothSectionOrbit b ε W)
    (hd : IsSchemeTheoreticallyDominant (sectionOrbit b ε).left)
    [Smooth (fibreGroup b ε).X.hom] [IsCommMonObj (fibreGroup b ε).X] :
    QuasiCompact W.ι ∧ IsSchemeTheoreticallyDominant W.ι ∧
    ∀ r r', IsSectionExtension b χ ε W r → IsSectionExtension b χ ε W r' → r = r' := by
  obtain ⟨ht, hs, hu⟩ := ho
  let t := liftToOpen W (sectionOrbit b ε) ht
  have hp : t ≫ openSubschemeι W = sectionOrbit b ε := liftToOpen_comp _ _ _
  have he : t.left ≫ W.ι = (sectionOrbit b ε).left := congrArg Over.Hom.left hp
  have : IsOpenImmersion (openSubschemeι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  have : IsSeparated (openSubscheme W).hom := by
    rw [← Over.w (openSubschemeι W)]
    infer_instance
  have : QuasiCompact t.left := sectionOrbit_quasiCompact_of_affine (H := G) t
  obtain ⟨hq, hdom⟩ := factor_dense t.left W.ι
    (by rw [he]; exact sectionOrbit_quasiCompact_of_affine (H := G) _) (he.symm ▸ hd)
  refine ⟨hq, hdom, ?_⟩
  rintro r r' ⟨e, he₁, hr⟩ ⟨e', he₂, hr'⟩
  have hb : b.hom ≫ χ = snd G.X Z ≫ χ := by
    simpa only [act, lift_fst_snd, Category.id_comp] using hχ (fst _ _) (snd _ _)
  have heq := (existsUnique_sectionTransport b χ ε (openSubschemeι W) t hb hε hp).unique he₁ he₂
  have eq : (baseChange W.ι).map r = (baseChange W.ι).map r' := by rw [hr, hr', heq]
  have : IsAffineHom (stabilizerGroup b).X.hom := isAffineHom_stabilizerGroup b
  have : Flat ((baseChange χ.left).obj (fibreGroup b ε)).X.hom :=
    inferInstanceAs (Flat (Limits.pullback.snd (fibreGroup b ε).X.hom χ.left))
  apply Grp.hom_ext
  apply SchematicHomEquality.pullback_injective W.ι
  exact congrArg (fun u => u.hom.hom) eq

omit [IsAffineHom G.X.hom] [IsAffineHom Z.hom] [IsAffineHom C.hom] in
private theorem extension_of_descent
    (hd : QuasiCompact W.ι ∧ IsSchemeTheoreticallyDominant W.ι ∧
      ∀ r r', IsSectionExtension b χ ε W r → IsSectionExtension b χ ε W r' → r = r')
    {R : Type v} (M : R → Prop)
    (N : R → ((baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) → Prop)
    (hc : ∃ q, M q ∧ (∃! r, N q r) ∧ ∀ r, N q r → IsEquivariantExtension b χ ε r)
    (hr : ∀ q, M q → ∀ r, N q r → IsSectionExtension b χ ε W r ∧ IsIso ((baseChange W.ι).map r)) :
    QuasiCompact W.ι ∧ IsSchemeTheoreticallyDominant W.ι ∧
    (∃! r, IsSectionExtension b χ ε W r) ∧
    ∀ r, IsSectionExtension b χ ε W r → IsEquivariantExtension b χ ε r := by
  obtain ⟨q, hq, ⟨r, h, _⟩, he⟩ := hc
  have hx := (hr q hq r h).1
  obtain ⟨hi, hj, hu⟩ := hd
  refine ⟨hi, hj, ⟨r, hx, fun r' hr' => hu r' r hr' hx⟩, ?_⟩
  intro r' hr'
  rw [hu r' r hr' hx]
  exact he r h

end

namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

theorem dominant_orbit (hc : GoodCharacteristic k p.base) :
    IsSchemeTheoreticallyDominant (sectionOrbit U.adjointAction K.pair.sectionMap).left := by
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := hB.isAffineHom
  have := U.affine
  have := A.affineBase
  have ho := (regularOrbit k G p hc (adjointAction G) (vectorActions G).adjoint_spec
    χ K.isCharacteristic ε K.isKostant).2
  obtain ⟨hp, hd⟩ := lieSectionOrbit_properties p (adjointAction G) χ ε ho.smooth
  have : QuasiCompact (sectionOrbit U.adjointAction K.pair.sectionMap).left :=
    sectionOrbit_quasiCompact_of_affine (H := B.bundle) _
  exact K.orbitFrame.dominant

end ToralTwist.KostantPair

theorem twistedCentralizerUniqueness : TwistedCentralizerUniquenessStatement.{u,v,w,z} :=
  fun {_k} [_] {G} [_] {p} hc {_X} [_] {_I} [_] {_Y} [_] {_P _e S f _D} [_]
      {_ρ _a A _β B _V _W U χ ε} K =>
    @extension_of_descent S B.bundle U.X A.base.bundle U.adjointAction
      K.pair.characteristic K.pair.sectionMap K.regular
      (@extension_unique_of_dense_orbit S B.bundle U.X A.base.bundle
        (B.isReductive (p.isConnectedReductive.isReductive.baseChange f)).isAffineHom
        U.affine A.affineBase U.adjointAction K.pair.characteristic K.pair.sectionMap
        K.regular K.adjoint K.section_comp (twistedRegularOrbit hc K).2.1 (K.dominant_orbit hc)
        (twistedCentralizerStructure hc K).2.1 (twistedCentralizerStructure hc K).2.2.1)
      ((baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
        universalCentralizer (adjointAction G))
      (IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)))
      K.IsCentralizerComparison (twistedCentralizerComparison hc K)
      (twistedRegularComparison hc K).2.2

end Langlands.Ngo
