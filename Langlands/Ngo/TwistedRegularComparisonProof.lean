import Langlands.Ngo.TwistedRegularComparison
import Langlands.Ngo.TwistedCentralizerComparisonProof
import Langlands.Ngo.TwistedCentralizerStructureProof
import Langlands.Ngo.TwistedRegularOrbitProof
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.GroupScheme.SectionTransportCriterion

/-! # Transport by conjugation on the twisted regular locus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.SchemeAction
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair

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
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G))

variable {K q} {r : (baseChange K.pair.characteristic.left).obj
  (fibreGroup U.adjointAction K.pair.sectionMap) ⟶ stabilizerGroup U.adjointAction}

theorem IsCentralizerComparison.conjugate (hr : K.IsCentralizerComparison q r)
    (hc : GoodCharacteristic k p.base)
    (hq : IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q)
    (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap)
    (t : T ⟶ B.bundle.X)
    (ht : U.adjointAction.act t (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) = x) :
    sectionAt U.adjointAction K.pair.characteristic K.pair.sectionMap r x g hg = t * g * t⁻¹ := by
  obtain ⟨_, _, _, _, _, he⟩ := regularCentralizerComparison k G p hc (adjointAction G)
    (vectorActions G).adjoint_spec χ K.isCharacteristic ε K.isKostant
  have hu := (regularOrbit k G p hc (adjointAction G) (vectorActions G).adjoint_spec
    χ K.isCharacteristic ε K.isKostant).2.range_eq.le
  apply ρ.hom_ext
  intro R i s
  have u := K.fixed_restrict i x g hg
  have v : U.adjointAction.act (i ≫ t)
      ((i ≫ x) ≫ K.pair.characteristic ≫ K.pair.sectionMap) = i ≫ x := by
    rw [Category.assoc, ← SchemeAction.naturality, ht]
  rw [sectionAt_naturality i x g hg _ _ u rfl rfl,
    MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  generalize i ≫ x = y, i ≫ t = a', i ≫ g = h at u v ⊢
  obtain ⟨y, rfl⟩ := (B.splitLieFrame V W U s).surjective y
  obtain ⟨h, rfl⟩ := (B.splitGroupFrame s).surjective h
  obtain ⟨a', rfl⟩ := (B.splitGroupFrame s).surjective a'
  have w := (K.fixed_frame_iff s y h).mp u
  rw [K.retraction_frame, ← B.splitLieFrame_adjoint, Equiv.apply_eq_iff_eq] at v
  rw [hr s y h w, sectionAt_conjugate hq (he q hq) hu K.isKostant.1 y h w a' v,
    map_mul, map_mul, map_inv]

end Langlands.Ngo.ToralTwist.KostantPair

namespace Langlands.Ngo

private theorem structure_on_orbit {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [IsSeparated Z.hom] [IsSeparated G.X.hom] (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    {W : Z.left.Opens} (t : G.X ⊗ C ⟶ openSubscheme W)
    [Smooth t.left] [Surjective t.left] [QuasiCompact t.left]
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (ht : t ≫ openSubschemeι W = sectionOrbit b ε) [IsCommMonObj (fibreGroup b ε).X] :
    Smooth (fibreGroup b (openSubschemeι W)).X.hom ∧
      IsCommMonObj (fibreGroup b (openSubschemeι W)).X := by
  have : IsOpenImmersion (openSubschemeι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  obtain ⟨_, _, hm, ha, _⟩ := sectionStabilizerComparison b χ ε (openSubschemeι W) t
    hχ hε ht (𝟙 _) (by infer_instance)
  exact ⟨hm, ha⟩

private theorem comparison_on_orbit {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    [IsAffineHom G.X.hom] [IsAffineHom Z.hom] [IsAffineHom C.hom]
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (W : Z.left.Opens)
    (hχ : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z), b.act g x ≫ χ = x ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) (ho : SmoothSectionOrbit b ε W) (hcomm : IsCommMonObj (fibreGroup b ε).X) :
    (Smooth (fibreGroup b (openSubschemeι W)).X.hom ∧
      IsCommMonObj (fibreGroup b (openSubschemeι W)).X) ∧
    ∀ r : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b,
      (∀ {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X)
        (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (t : T ⟶ G.X),
        b.act t (x ≫ χ ≫ ε) = x → sectionAt b χ ε r x g hg = t * g * t⁻¹) →
      IsSectionExtension b χ ε W r ∧ IsIso ((baseChange W.ι).map r) := by
  have : IsOpenImmersion (openSubschemeι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  have : IsSeparated (openSubscheme W).hom := by
    rw [← Over.w (openSubschemeι W)]
    infer_instance
  obtain ⟨ht, hs, hu⟩ := ho
  have hb : b.hom ≫ χ = snd G.X Z ≫ χ := by
    simpa only [act, lift_fst_snd, Category.id_comp] using hχ (fst _ _) (snd _ _)
  let t := liftToOpen W (sectionOrbit b ε) ht
  have : QuasiCompact t.left := sectionOrbit_quasiCompact_of_affine (H := G) t
  refine ⟨structure_on_orbit b χ ε t hb hε (liftToOpen_comp _ _ _), ?_⟩
  intro r hr
  have h := SectionPoint.extension_of_conjugate (f := r) t hb hε (liftToOpen_comp _ _ _) hr
  exact ⟨h, h.isIso⟩

theorem twistedRegularComparison : TwistedRegularComparisonStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := hB.isAffineHom
  have := U.affine
  have := A.affineBase
  obtain ⟨_, _, hcomm, _⟩ := twistedCentralizerStructure hc K
  obtain ⟨⟨hm, ha⟩, he⟩ := comparison_on_orbit (Z := U.X) (C := A.base.bundle) U.adjointAction
    K.pair.characteristic K.pair.sectionMap K.regular K.adjoint K.section_comp
    (twistedRegularOrbit hc K).2.1 hcomm
  exact ⟨hm, ha, fun _ hq r hr => he r (hr.conjugate hc hq)⟩

end Langlands.Ngo
