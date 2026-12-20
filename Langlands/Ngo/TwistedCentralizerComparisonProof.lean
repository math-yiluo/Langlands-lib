import Langlands.Ngo.TwistedCentralizerComparison
import Langlands.Ngo.TwistedCentralizerValue
import Langlands.GroupScheme.SectionPointDescent

/-! # Descent of the regular centralizer comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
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

private theorem local_fixed (s : ρ.F.obj (op T)) (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    U.adjointAction.act (K.valueInFrame q s x g hg) x = x := by
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U s).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame s).surjective g
  rw [K.valueInFrame_frame q s x g ((K.fixed_frame_iff s x g).mp hg),
    ← B.splitLieFrame_adjoint, sectionAt_fixed]

private theorem local_mul (s : ρ.F.obj (op T)) (x : T ⟶ U.X) (g h : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap)
    (hh : U.adjointAction.act h (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap)
    (hgh : U.adjointAction.act (g * h) (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    K.valueInFrame q s x (g * h) hgh = K.valueInFrame q s x g hg * K.valueInFrame q s x h hh := by
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U s).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame s).surjective g
  obtain ⟨h, rfl⟩ := (B.splitGroupFrame s).surjective h
  have u := (K.fixed_frame_iff s x g).mp hg
  have v := (K.fixed_frame_iff s x h).mp hh
  have w : (adjointAction G).act (g * h) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε := by
    rw [SchemeAction.act_mul, v, u]
  have he := K.valueInFrame_frame q s x (g * h) w
  rw [sectionAt_mul x g h u v w] at he
  simp only [map_mul] at he
  rw [K.valueInFrame_frame q s x g u, K.valueInFrame_frame q s x h v]
  exact he

variable (hc : GoodCharacteristic k p.base)
  (hq : IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q)

private def globalValue (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) : T ⟶ B.bundle.X :=
  (K.existsUnique_value q hc hq x g hg).exists.choose

private theorem globalValue_spec (i : R ⟶ T) (s : ρ.F.obj (op R))
    (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    i ≫ K.globalValue q hc hq x g hg =
      K.valueInFrame q s (i ≫ x) (i ≫ g) (K.fixed_restrict i x g hg) :=
  (K.existsUnique_value q hc hq x g hg).exists.choose_spec i s

private def comparisonFormula :
    SectionPoint.Formula U.adjointAction K.pair.characteristic K.pair.sectionMap where
  value := K.globalValue q hc hq
  natural i x g hg y h hh hx he := by
    apply ρ.hom_ext
    intro L j s
    rw [← Category.assoc, K.globalValue_spec q hc hq (j ≫ i) s, K.globalValue_spec q hc hq j s]
    simp only [Category.assoc, hx, he]
  fixed x g hg := by
    apply ρ.hom_ext
    intro L i s
    rw [SchemeAction.naturality, K.globalValue_spec q hc hq i s, K.local_fixed]
  mul x g h hg hh hgh := by
    apply ρ.hom_ext
    intro L i s
    have hu := K.fixed_restrict i x g hg
    have hv := K.fixed_restrict i x h hh
    have hw := K.fixed_restrict i x (g * h) hgh
    rw [MonObj.comp_mul] at hw
    rw [MonObj.comp_mul, K.globalValue_spec q hc hq i s, K.globalValue_spec q hc hq i s,
      K.globalValue_spec q hc hq i s]
    simp only [MonObj.comp_mul]
    exact K.local_mul q s _ _ _ hu hv hw

private theorem comparisonFormula_spec :
    K.IsCentralizerComparison q (K.comparisonFormula q hc hq).hom := by
  intro T s x g hg
  rw [SectionPoint.Formula.sectionAt_hom]
  have h := K.globalValue_spec q hc hq (𝟙 T) s _ _ ((K.fixed_frame_iff s x g).mpr hg)
  simp only [Category.id_comp] at h
  exact h.trans (K.valueInFrame_frame q s x g hg)

variable {K q} {r : (baseChange K.pair.characteristic.left).obj
  (fibreGroup U.adjointAction K.pair.sectionMap) ⟶ stabilizerGroup U.adjointAction}

theorem IsCentralizerComparison.in_frame (hr : K.IsCentralizerComparison q r)
    (s : ρ.F.obj (op T)) (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    sectionAt U.adjointAction K.pair.characteristic K.pair.sectionMap r x g hg =
      K.valueInFrame q s x g hg := by
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U s).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame s).surjective g
  have u := (K.fixed_frame_iff s x g).mp hg
  exact (hr s x g u).trans (K.valueInFrame_frame q s x g u).symm

theorem IsCentralizerComparison.unique (hr : K.IsCentralizerComparison q r)
    {r'} (hr' : K.IsCentralizerComparison q r') : r = r' := by
  apply SectionPoint.ext
  intro T x g hg
  apply ρ.hom_ext
  intro R i s
  have h := K.fixed_restrict i x g hg
  rw [sectionAt_naturality i x g hg _ _ h rfl rfl,
    sectionAt_naturality i x g hg _ _ h rfl rfl, hr.in_frame s, hr'.in_frame s]

theorem IsCentralizerComparison.equivariant (hr : K.IsCentralizerComparison q r)
    (he : IsEquivariantExtension (adjointAction G) χ ε q) :
    IsEquivariantExtension U.adjointAction K.pair.characteristic K.pair.sectionMap r := by
  apply equivariant_of_sectionAt
  intro T x t g hg hg'
  apply ρ.hom_ext
  intro R i s
  have u := K.fixed_restrict i x g hg
  have v := K.fixed_restrict i _ g hg'
  rw [SchemeAction.naturality] at v
  rw [sectionAt_naturality i _ g hg' _ _ v (U.adjointAction.naturality i t x) rfl,
    MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, sectionAt_naturality i x g hg _ _ u rfl rfl]
  generalize i ≫ x = y, i ≫ t = a', i ≫ g = h at u v ⊢
  obtain ⟨y, rfl⟩ := (B.splitLieFrame V W U s).surjective y
  obtain ⟨h, rfl⟩ := (B.splitGroupFrame s).surjective h
  obtain ⟨a', rfl⟩ := (B.splitGroupFrame s).surjective a'
  have w := (K.fixed_frame_iff s y h).mp u
  rw [← B.splitLieFrame_adjoint] at v
  have w' := (K.fixed_frame_iff s _ h).mp v
  have ha := K.isCharacteristic.adjoint_hom (adjointAction G) (vectorActions G).adjoint_spec
  have ht : (adjointAction G).act a' y ≫ χ = y ≫ χ := by
    rw [SchemeAction.act, Category.assoc, ha, ← Category.assoc,
      CategoryTheory.CartesianMonoidalCategory.lift_snd]
  have e' := hr s _ h w'
  rw [sectionAt_equivariant he y a' h ht w w'] at e'
  simp only [B.splitLieFrame_adjoint, map_mul, map_inv] at e'
  rw [hr s y h w]
  exact e'

end Langlands.Ngo.ToralTwist.KostantPair

namespace Langlands.Ngo

theorem twistedCentralizerComparison : TwistedCentralizerComparisonStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K
  obtain ⟨_, _, _, _, ⟨q, hq, _⟩, he⟩ := regularCentralizerComparison k G p hc (adjointAction G)
    (vectorActions G).adjoint_spec χ K.isCharacteristic ε K.isKostant
  refine ⟨q, hq, ⟨_, K.comparisonFormula_spec q hc hq, ?_⟩, ?_⟩
  · intro r h
    exact h.unique (K.comparisonFormula_spec q hc hq)
  · intro r h
    exact h.equivariant (he q hq)

end Langlands.Ngo

