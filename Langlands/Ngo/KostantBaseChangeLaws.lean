import Langlands.Ngo.KostantBaseChangeCharts
import Langlands.Ngo.TwistedRegularOrbitProof

/-! # Base change of the adjoint action, Kostant section and regular opens -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

/-- Equality of opens can be tested on schemes carrying a torsor frame. -/
theorem EtaleRightTorsor.opens_ext {S : Scheme.{u}} {D : Type v} [Group D]
    (ρ : EtaleRightTorsor S D) {T : Over S} {V W : T.left.Opens}
    (h : ∀ {R : Over S} (i : R ⟶ T), ρ.F.obj (op R) → i.left ⁻¹ᵁ V = i.left ⁻¹ᵁ W) :
    V = W := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
  ext t
  obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq t
  let g : (Over.map T.hom).obj (Over.mk (𝒰.f i)) ⟶ T := Over.homMk (𝒰.f i) rfl
  change x ∈ g.left ⁻¹ᵁ V ↔ x ∈ g.left ⁻¹ᵁ W
  rw [h g (h𝒰 i).some]

namespace ToralTwist.KostantPair.BaseChangeCharts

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
  {S' : Scheme.{u}} (j : S' ⟶ S)
  {A' : ToralTwist (j ≫ f) (ρ.pullback j) a}
  {B' : TwistedGroup (ρ.pullback j) (((GroupScheme.baseChange (j ≫ f)).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {W' : RelativeVector ((GroupScheme.baseChange (j ≫ f)).obj G)}
  {U' : RelativeVector B'.bundle} (K' : KostantPair p e A' B' V W' U' χ ε)
variable {K j K'} (L : BaseChangeCharts j K K') {T : Over S'}

theorem mul (g h : (Over.map j).obj T ⟶ B.bundle.X) :
    overPoints j L.groupIso (g * h) = overPoints j L.groupIso g * overPoints j L.groupIso h := by
  apply (ρ.pullback j).hom_ext
  intro R i s
  rw [MonObj.comp_mul, overPoints_natural, overPoints_natural, overPoints_natural, MonObj.comp_mul]
  generalize (Over.map j).map i ≫ g = g', (Over.map j).map i ≫ h = h'
  obtain ⟨g', rfl⟩ := (B.splitGroupFrame (T := (Over.map j).obj R) s).surjective g'
  obtain ⟨h', rfl⟩ := (B.splitGroupFrame (T := (Over.map j).obj R) s).surjective h'
  rw [← map_mul, L.group_frame s, L.group_frame s, L.group_frame s, MonObj.comp_mul, map_mul]

theorem act (g : (Over.map j).obj T ⟶ B.bundle.X) (x : (Over.map j).obj T ⟶ U.X) :
    overPoints j L.lieIso (U.adjointAction.act g x) =
      U'.adjointAction.act (overPoints j L.groupIso g) (overPoints j L.lieIso x) := by
  apply (ρ.pullback j).hom_ext
  intro R i s
  rw [SchemeAction.naturality, overPoints_natural, overPoints_natural, overPoints_natural,
    SchemeAction.naturality]
  generalize (Over.map j).map i ≫ g = g', (Over.map j).map i ≫ x = x'
  obtain ⟨g', rfl⟩ := (B.splitGroupFrame (T := (Over.map j).obj R) s).surjective g'
  obtain ⟨x', rfl⟩ := (B.splitLieFrame V W U (T := (Over.map j).obj R) s).surjective x'
  rw [← B.splitLieFrame_adjoint, L.lie_frame s, L.group_frame s, L.lie_frame s,
    SchemeAction.naturality, B'.splitLieFrame_adjoint]

theorem characteristic (x : (Over.map j).obj T ⟶ U.X) :
    overPoints j L.lieIso x ≫ K'.pair.characteristic =
      overPoints j L.baseIso (x ≫ K.pair.characteristic) := by
  apply (ρ.pullback j).hom_ext
  intro R i s
  rw [← Category.assoc, overPoints_natural, overPoints_natural, ← Category.assoc]
  generalize (Over.map j).map i ≫ x = x'
  obtain ⟨x', rfl⟩ := (B.splitLieFrame V W U (T := (Over.map j).obj R) s).surjective x'
  rw [L.lie_frame s, K'.characteristic_frame, K.characteristic_frame, L.base_frame s,
    Category.assoc]

theorem sectionMap (c : (Over.map j).obj T ⟶ A.base.bundle) :
    overPoints j L.baseIso c ≫ K'.pair.sectionMap = overPoints j L.lieIso (c ≫ K.pair.sectionMap) := by
  apply (ρ.pullback j).hom_ext
  intro R i s
  erw [← Category.assoc, overPoints_natural, overPoints_natural, ← Category.assoc]
  generalize (Over.map j).map i ≫ c = c'
  obtain ⟨c', rfl⟩ := (A.splitBaseFrame p e (T := (Over.map j).obj R) s).surjective c'
  erw [L.base_frame s, K'.section_frame, K.section_frame, L.lie_frame s, Category.assoc]

theorem opens (hc : GoodCharacteristic k p.base) (x : (Over.map j).obj T ⟶ U.X) :
    (overPoints j L.lieIso x).left ⁻¹ᵁ K'.regular = x.left ⁻¹ᵁ K.regular ∧
    (overPoints j L.lieIso x).left ⁻¹ᵁ K'.regularSemisimple = x.left ⁻¹ᵁ K.regularSemisimple := by
  have h {R : Over S'} (i : R ⟶ T) (s : (ρ.pullback j).F.obj (op R)) :
      (i ≫ overPoints j L.lieIso x).left ⁻¹ᵁ K'.regular =
        ((Over.map j).map i ≫ x).left ⁻¹ᵁ K.regular ∧
      (i ≫ overPoints j L.lieIso x).left ⁻¹ᵁ K'.regularSemisimple =
        ((Over.map j).map i ≫ x).left ⁻¹ᵁ K.regularSemisimple := by
    rw [overPoints_natural]
    generalize (Over.map j).map i ≫ x = x'
    obtain ⟨x', rfl⟩ := (B.splitLieFrame V W U (T := (Over.map j).obj R) s).surjective x'
    rw [L.lie_frame s, (twistedRegularOrbit hc K').2.2, (twistedRegularOrbit hc K).2.2,
      K'.regularSemisimple_frame, K.regularSemisimple_frame]
    have he : ((Over.mapComp j f).hom.app R ≫ x').left = x'.left := by
      change 𝟙 _ ≫ x'.left = _
      rw [Category.id_comp]
    rw [he]
    exact ⟨rfl,rfl⟩
  constructor
  · apply (ρ.pullback j).opens_ext (T := T)
    intro R i s
    simpa only [Over.comp_left, Scheme.Hom.comp_preimage] using! (h i s).1
  · apply (ρ.pullback j).opens_ext (T := T)
    intro R i s
    simpa only [Over.comp_left, Scheme.Hom.comp_preimage] using! (h i s).2

end ToralTwist.KostantPair.BaseChangeCharts
end Langlands.Ngo
