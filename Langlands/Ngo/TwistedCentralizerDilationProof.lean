import Langlands.Ngo.TwistedCentralizerDilation
import Langlands.Ngo.TwistedCentralizerUniquenessProof
import Langlands.Ngo.KostantBaseChangeLaws
import Langlands.Ngo.LieLocusDilationReduction
import Langlands.GroupScheme.SectionScalingProof
import Langlands.GroupScheme.SmoothProducts

/-! # Computing the lift of dilation to the twisted section group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.ActionStabilizer.Scaling
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z C T : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z} {U : Z.left.Opens}
    {r : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    {a : SchemeAction H Z} {d : SchemeAction H C} {σ : SchemeAction H (total b ε)}

/-- If a group element returns the translated section point to the section,
then the lifted action on that fibre is conjugation by this element. -/
theorem IsSectionScaling.conjugate (hσ : IsSectionScaling b χ ε r a d σ)
    (hr : IsSectionExtension b χ ε U r) (he : IsEquivariantExtension b χ ε r)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U) (hs : ε ≫ χ = 𝟙 C)
    (ha : ∀ {R : Over S} (t : R ⟶ H.X) (x : R ⟶ Z), a.act t x ≫ χ = d.act t (x ≫ χ))
    (t : T ⟶ H.X) (g : T ⟶ G.X) (j : T ⟶ total b ε)
    (hg : d.act t (param j) ≫ ε = b.act g (a.act t (param j ≫ ε))) :
    incl (σ.act t j) = g * incl j * g⁻¹ := by
  have hp : param j = (param j ≫ ε) ≫ χ := by rw [Category.assoc, hs, Category.comp_id]
  have hq : param (σ.act t j) = d.act t (param j) := hσ.1 t j
  have h₁ : param (σ.act t j) = a.act t (param j ≫ ε) ≫ χ := by rw [ha, ← hp, hq]
  have h₂ : param (σ.act t j) = (d.act t (param j) ≫ ε) ≫ χ := by
    rw [Category.assoc, hs, Category.comp_id, hq]
  have h₃ : eval r (σ.act t j) (a.act t (param j ≫ ε)) h₁ = eval r j (param j ≫ ε) hp :=
    hσ.2.2 t _ j (congrArg Over.Hom.left hp) (congrArg Over.Hom.left h₁)
  have h₄ (x y : T ⟶ Z) (hx : param (σ.act t j) = x ≫ χ)
      (hy : param (σ.act t j) = y ≫ χ) (h : y = b.act g x) :
      eval r (σ.act t j) y hy = g * eval r (σ.act t j) x hx * g⁻¹ := by
    subst y
    exact he g x _ (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy)
  exact (eval_section hr hu hs _ _ h₂).symm.trans ((h₄ _ _ h₁ h₂ hg).trans
    (congrArg (fun v => g * v * g⁻¹) (h₃.trans (eval_section hr hu hs _ _ hp))))

end Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

private theorem invariant_of_framed {S : Scheme.{u}} {D : Type v} [Group D]
    (ρ : EtaleRightTorsor S D) {H : GroupScheme S} {Z : Over S}
    (a : SchemeAction H Z) (U : Z.left.Opens)
    (h : ∀ {T : Over S}, ρ.F.obj (op T) → ∀ (t : T ⟶ H.X) (x : T ⟶ Z),
      (a.act t x).left ⁻¹ᵁ U = x.left ⁻¹ᵁ U) : a.IsInvariantOpen U := by
  apply ρ.opens_ext (T := H.X ⊗ Z)
  intro R i s
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Over.comp_left]
  simpa only [SchemeAction.act, lift_comp_fst_snd] using h s (i ≫ fst _ _) (i ≫ snd _ _)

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
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (L : B.LieDilation V W U)

theorem dilation_opens (hc : GoodCharacteristic k p.base) :
    L.action.IsInvariantOpen K.regular ∧ L.action.IsInvariantOpen K.regularSemisimple := by
  obtain ⟨_, _, hr, hs⟩ := lieLocusDilation k G p hc (adjointAction G) (vectorActions G).adjoint_spec
  constructor
  · apply invariant_of_framed ρ
    intro T s t x
    obtain ⟨y, rfl⟩ := (B.splitLieFrame V W U s).surjective x
    rw [L.frame, (twistedRegularOrbit hc K).2.2, (twistedRegularOrbit hc K).2.2]
    exact SetLike.ext fun z => hr.mem_act_iff (splitScalar f T t) y z
  · apply invariant_of_framed ρ
    intro T s t x
    obtain ⟨y, rfl⟩ := (B.splitLieFrame V W U s).surjective x
    rw [L.frame, K.regularSemisimple_frame, K.regularSemisimple_frame]
    exact SetLike.ext fun z => (hs χ K.isCharacteristic).mem_act_iff (splitScalar f T t) y z

end ToralTwist.KostantPair

theorem twistedCentralizerDilation : TwistedCentralizerDilationStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K δ E L C
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := hB.isAffineHom
  have := hB.smooth
  have := U.affine
  have := A.affineBase
  have hs := stabilizerScaling U.adjointAction L.action (fun t g x => (L.adjoint g t x).symm)
  obtain ⟨o, ho⟩ := hs.exists
  obtain ⟨hreg, hrs⟩ := K.dilation_opens L hc
  obtain ⟨_, _, ⟨r, hr, ur⟩, he⟩ := twistedCentralizerUniqueness hc K
  refine ⟨hs, fun t x z => ho.dimension t x z, hreg, hrs, r, ⟨hr, ?_, ?_⟩,
    fun r' hr' => ur r' hr'.1⟩
  · have : Smooth (Gm S).toGrp.X.hom := smooth_gm _
    have : Smooth (fibreGroup U.adjointAction K.pair.sectionMap).X.hom :=
      (twistedCentralizerStructure hc K).2.1
    have := K.dominant_orbit hc
    have : QuasiCompact (sectionOrbit U.adjointAction K.pair.sectionMap).left :=
      sectionOrbit_quasiCompact_of_affine (H := B.bundle) _
    have hb : U.adjointAction.hom ≫ K.pair.characteristic = snd B.bundle.X U.X ≫ K.pair.characteristic := by
      simpa only [SchemeAction.act, lift_fst_snd, Category.id_comp] using K.adjoint (fst _ _) (snd _ _)
    exact sectionScaling U.adjointAction K.pair.characteristic K.pair.sectionMap K.regular hb
      K.section_comp (twistedRegularOrbit hc K).2.1.1 r hr (he r hr) L.action E.baseAction
      (fun t g x => (L.adjoint g t x).symm) (K.dilation E L hc)
  · intro σ hσ T t j
    exact hσ.conjugate hr (he r hr) (twistedRegularOrbit hc K).2.1.1 K.section_comp
      (K.dilation E L hc) (t ^ 2) (t ≫ C.cocharacter.hom.hom) j (K.square E L C hc t _)

end Langlands.Ngo
