import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.CameralRegularEvaluationProof
import Langlands.Ngo.CameralTorusProof
import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.TwistedRegularComparison
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.GroupScheme.SectionStabilizerExtensionProof

/-! # The cameral torus as the centralizer of a regular semisimple section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

private theorem isIso_at_open {S T : Scheme.{u}} {M N : GroupScheme S} (m : M ⟶ N)
    (O : S.Opens) (hm : IsIso ((baseChange O.ι).map m))
    (i : T ⟶ S) (hi : i ⁻¹ᵁ O = ⊤) : IsIso ((baseChange i).map m) := by
  have h : Set.range i ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ i ⁻¹ᵁ O
    rw [hi]
    trivial
  let j := IsOpenImmersion.lift O.ι i h
  have hj : j ≫ O.ι = i := IsOpenImmersion.lift_fac _ _ _
  rw [← isIso_comp_left_iff (Descent.pullbackComparison O.ι j i hj M).hom,
    ← Descent.pullbackComparison_naturality]
  infer_instance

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
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

/-- The inclusion of the regular semisimple open into the regular open can be
checked in split frames, without a global trivialization. -/
theorem regularSemisimple_le_regular (hg : GoodCharacteristic k p.base)
    (ho : TwistedRegularOrbitStatement.{u,v,w,z}) : K.regularSemisimple ≤ K.regular := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback U.X.hom).locally_nonempty
  intro z hz
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq z
  let j : Over.mk (𝒰.f i ≫ U.X.hom) ⟶ U.X := Over.homMk (𝒰.f i) rfl
  let s : ρ.F.obj (op (Over.mk (𝒰.f i ≫ U.X.hom))) := (h𝒰 i).some
  change y ∈ j.left ⁻¹ᵁ K.regularSemisimple at hz
  change y ∈ j.left ⁻¹ᵁ K.regular
  obtain ⟨x, hx⟩ := (B.splitLieFrame V W U s).surjective j
  rw [← hx, K.regularSemisimple_frame] at hz
  rw [← hx, (ho hg K).2.2 s]
  exact (lieRegularSemisimpleProof k G p hg χ K.isCharacteristic).1
    (adjointAction G) (vectorActions G).adjoint_spec hz

/-- A comparison on the regular locus and cameral evaluation on the same
Kostant centralizer. The two normalizations concern different morphisms. -/
structure CameralData where
  comparison : (baseChange K.pair.characteristic.left).obj K.centralizer ⟶
    stabilizerGroup U.adjointAction
  extension : IsSectionExtension U.adjointAction K.pair.characteristic K.pair.sectionMap
    K.regular comparison
  regular : K.regularSemisimple ≤ K.regular
  evaluation : Cameral.Evaluation A K.centralizer
  normalized : K.IsCameralEvaluation evaluation
  root : evaluation.IsRoot
  charts : evaluation.Regular

section Construction

variable [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  [P.IsReduced] (hg : GoodCharacteristic k p.base)
    (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x))
    (ho : TwistedRegularOrbitStatement.{u,v,w,z})
    (hf : CameralTwistedFixedStatement.{u,v,w,z})
    (hr : CameralTwistedRootStatement.{u,v,w,z})
    (hc : CameralTwistedComparisonStatement.{u,v,w,z})
    (m : (baseChange K.pair.characteristic.left).obj K.centralizer ⟶
      stabilizerGroup U.adjointAction)
    (hm : IsSectionExtension U.adjointAction K.pair.characteristic K.pair.sectionMap K.regular m)

/-- Retain a specified comparison with the universal stabilizer when
choosing the cameral realization. -/
def cameralDataOfComparison : K.CameralData := by
  have hg' : GoodCharacteristic k (p.base.map e) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  let F := (hf k P _ hg' f ρ a A).some
  let R := (hr k P _ hg' f ρ a A F).some
  let d := (hc hg ha K F R).exists.choose
  refine ⟨m, hm, K.regularSemisimple_le_regular hg ho,
    R.evaluation d, (hc hg ha K F R).exists.choose_spec, R.evaluation_isRoot d, ?_⟩
  exact cameralRegularEvaluation k P _ hg' f ρ a A _ _ (.inr (R.evaluation_isRoot d))

theorem cameralDataOfComparison_comparison :
    (K.cameralDataOfComparison hg ha ho hf hr hc m hm).comparison = m := rfl

include hg ha ho hf hr hc in
theorem cameralData_nonempty (hj : TwistedCentralizerComparisonStatement.{u,v,w,z})
    (hi : TwistedRegularComparisonStatement.{u,v,w,z}) : Nonempty K.CameralData := by
  obtain ⟨q, hq, ⟨m, hm, _⟩, _⟩ := hj hg K
  exact ⟨K.cameralDataOfComparison hg ha ho hf hr hc m ((hi hg K).2.2 q hq m hm).1⟩

end Construction

namespace CameralData

variable {K} (H : K.CameralData) {Z : Scheme.{u}} {r : Z ⟶ S}
  {c : Over.mk r ⟶ A.base.bundle} {x : Over.mk r ⟶ U.X}
  (hx : x ≫ K.pair.characteristic = c) (hreg : c.left ⁻¹ᵁ A.regular = ⊤)

/-- Transport from the Kostant centralizer at the parameter to the
stabilizer of the chosen Lie algebra section. -/
def transport : (baseChange c.left).obj K.centralizer ≅ fibreGroup U.adjointAction x := by
  have h : x.left ⁻¹ᵁ K.regularSemisimple = ⊤ := by
    rw [regularSemisimple, ← Scheme.Hom.comp_preimage, ← Over.comp_left, hx, hreg]
  have hx' : x.left ⁻¹ᵁ K.regular = ⊤ := by
    apply top_unique
    rw [← h]
    exact fun _ hz => H.regular hz
  have := isIso_at_open H.comparison K.regular H.extension.isIso x.left hx'
  exact (Descent.pullbackComparison K.pair.characteristic.left x.left c.left
    (congrArg Over.Hom.left hx) K.centralizer).symm ≪≫ asIso ((baseChange x.left).map H.comparison)

theorem transport_hom :
    (H.transport hx hreg).hom =
      (Descent.pullbackComparison K.pair.characteristic.left x.left c.left
        (congrArg Over.Hom.left hx) K.centralizer).inv ≫
          (baseChange x.left).map H.comparison := rfl

variable {Weyl : A.Weyl} (L : CameralTorus Weyl c)

/-- The isomorphism from the stabilizer of `x` to the cameral torus at `c`. -/
def cameralIso : fibreGroup U.adjointAction x ≅ L.group.toGrp :=
  (H.transport hx hreg).symm ≪≫ (H.charts.2 Weyl r c hreg L).exists.choose

theorem cameralIso_matches :
    H.evaluation.MatchesTorus c L (H.transport hx hreg ≪≫ H.cameralIso hx hreg L) := by
  rw [cameralIso, Iso.self_symm_id_assoc]
  exact (H.charts.2 Weyl r c hreg L).exists.choose_spec

theorem cameralIso_unique (i : fibreGroup U.adjointAction x ≅ L.group.toGrp)
    (hi : H.evaluation.MatchesTorus c L (H.transport hx hreg ≪≫ i)) :
    i = H.cameralIso hx hreg L := by
  have h := (H.charts.2 Weyl r c hreg L).unique hi (H.cameralIso_matches hx hreg L)
  apply Iso.ext
  apply (cancel_epi (H.transport hx hreg).hom).mp
  exact congrArg Iso.hom h

/-- For two sections of the same characteristic, the induced identification
through the cameral torus agrees with that through the Kostant section. -/
theorem cameralIso_trans_symm {y : Over.mk r ⟶ U.X} (hy : y ≫ K.pair.characteristic = c) :
    H.cameralIso hx hreg L ≪≫ (H.cameralIso hy hreg L).symm =
      (H.transport hx hreg).symm ≪≫ H.transport hy hreg := by
  simp only [cameralIso, Iso.trans_symm, Iso.trans_assoc, Iso.self_symm_id_assoc]
  rfl

include H hx hreg in
theorem isTorus [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [P.IsReduced] (hg : GoodCharacteristic k p.base) :
    RelativeTorus.IsTorus (fibreGroup U.adjointAction x) := by
  have hg' : GoodCharacteristic k (p.base.map e) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  obtain ⟨W'⟩ := toralTwistWeyl f ρ a A
  obtain ⟨L'⟩ := cameralTorus k P _ hg' f ρ a A W' r c hreg
  exact RelativeTorus.IsTorus.of_iso (H.cameralIso hx hreg L') L'.torus

end CameralData
end ToralTwist.KostantPair
end Langlands.Ngo
