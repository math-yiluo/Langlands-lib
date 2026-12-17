import Langlands.Ngo.TwistedSection
import Langlands.Ngo.RelativeCharacteristic
import Langlands.Ngo.ToralEquivarianceProof
import Langlands.Ngo.LieRegularSemisimple

/-! # The characteristic map and section in outer frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} (A : ToralTwist f ρ a)
  {τ : D →* Aut G} (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle) {T : Over S}

/-- Lie points in a frame, with coordinates over the ground field. -/
def TwistedGroup.splitLieFrame (s : ρ.F.obj (op T)) :
    ((Over.map f).obj T ⟶ vectorScheme G) ≃ (T ⟶ U.X) :=
  ((Over.mapPullbackAdj f).homEquiv T _).trans <|
    (Iso.homCongr (Iso.refl T) (splitLieChart V f W).symm).trans (B.lieChart W U s)

namespace ToralTwist

/-- Coordinates on the twisted quotient in the datum of the pinning. -/
def splitBaseFrame (s : ρ.F.obj (op T)) :
    ((Over.map f).obj T ⟶ toralBase k p.rootDatum) ≃ (T ⟶ A.base.bundle) :=
  (Iso.homCongr (Iso.refl _) (toralBaseIso k e).symm).trans <|
    ((Over.mapPullbackAdj f).homEquiv T _).trans (A.base.chart s)

theorem splitBaseFrame_regular (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ toralBase k p.rootDatum) :
    (A.splitBaseFrame p e s x).left ⁻¹ᵁ A.regular = x.left ⁻¹ᵁ toralRegular k p.rootDatum := by
  let y := x ≫ (toralBaseIso k e).inv
  change (A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _ (𝟙 _ ≫ y))).left ⁻¹ᵁ _ = _
  rw [Category.id_comp, regular_chart]
  have h := ((Over.mapPullbackAdj f).homEquiv T _).symm_apply_apply y
  have h' := congrArg CommaMorphism.left h
  change (((Over.mapPullbackAdj f).homEquiv T _ y).left ≫ Limits.pullback.fst _ _) = _ at h'
  rw [h', ← (toralEquivariance k _ _ _ _ _ _ _ _ e).2.2.2.1,
    ← Scheme.Hom.comp_preimage, ← Over.comp_left]
  simp [y]

variable (χ : vectorScheme G ⟶ toralBase k p.rootDatum)
  (ε : toralBase k p.rootDatum ⟶ vectorScheme G)

/-- Descent of the split characteristic map and its Kostant section, using
one identification of the root datum for both directions. -/
structure KostantPair where
  isCharacteristic : IsCharacteristicMap p χ
  isKostant : IsKostantSection p χ ε
  pair : TwistedSpace.SectionPair (B.lieTwist W U) A.base
    (relativeCharacteristic V f W (χ ≫ (toralBaseIso k e).inv))
    (relativeSection V f W ((toralBaseIso k e).hom ≫ ε))

/-- Apply descent to equivariances stated over the ground field. -/
def descendKostant (hc : IsCharacteristicMap p χ) (hs : IsKostantSection p χ ε)
    (hχ : ∀ d, vectorMap (τ d).asIso.hom ≫ χ ≫ (toralBaseIso k e).inv =
      (χ ≫ (toralBaseIso k e).inv) ≫ (toralBaseTransport k P (a d)).asIso.hom)
    (hε : ∀ d, (toralBaseTransport k P (a d)).asIso.hom ≫ (toralBaseIso k e).hom ≫ ε =
      ((toralBaseIso k e).hom ≫ ε) ≫ vectorMap (τ d).asIso.hom) :
    KostantPair p e A B V W U χ ε where
  isCharacteristic := hc
  isKostant := hs
  pair := TwistedSpace.SectionPair.descend _ _ _ _
    (fun d => relativeCharacteristic_natural V f W _ (τ d) _ (hχ d))
    (fun d => relativeSection_natural V f W _ (τ d) _ (hε d))

namespace KostantPair

variable {p e A B V W U χ ε} (K : KostantPair p e A B V W U χ ε)

instance : Subsingleton (KostantPair p e A B V W U χ ε) where
  allEq K L := by
    have h := Subsingleton.elim K.pair L.pair
    cases K
    cases L
    congr

theorem section_comp : K.pair.sectionMap ≫ K.pair.characteristic = 𝟙 _ := by
  apply K.pair.section_comp
  apply relativeSection_comp
  rw [Category.assoc, ← Category.assoc ε, K.isKostant.1, Category.id_comp, Iso.hom_inv_id]

theorem adjoint (g : T ⟶ B.bundle.X) (x : T ⟶ U.X) :
    U.adjointAction.act g x ≫ K.pair.characteristic = x ≫ K.pair.characteristic := by
  refine B.adjoint_invariant W U K.pair.characteristic_chart ?_ g x
  intro Z h y
  rw [relativeCharacteristic, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (K.isCharacteristic.relative_adjoint V f W h y)

theorem characteristic_frame (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G) :
    B.splitLieFrame V W U s x ≫ K.pair.characteristic = A.splitBaseFrame p e s (x ≫ χ) := by
  let E := (Over.mapPullbackAdj f).homEquiv T (vectorScheme G)
  change (B.lieTwist W U).chart s (𝟙 _ ≫ E x ≫ (splitLieChart V f W).inv) ≫ _ =
    A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
      (𝟙 _ ≫ (x ≫ χ) ≫ (toralBaseIso k e).inv))
  rw [K.pair.characteristic_chart, Category.id_comp, Category.id_comp,
    relativeCharacteristic, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc x,
    Adjunction.homEquiv_naturality_right]

theorem section_frame (s : ρ.F.obj (op T))
    (y : (Over.map f).obj T ⟶ toralBase k p.rootDatum) :
    A.splitBaseFrame p e s y ≫ K.pair.sectionMap = B.splitLieFrame V W U s (y ≫ ε) := by
  change A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
      (𝟙 _ ≫ y ≫ (toralBaseIso k e).inv)) ≫ _ =
    (B.lieTwist W U).chart s
      (𝟙 _ ≫ (Over.mapPullbackAdj f).homEquiv T _ (y ≫ ε) ≫ (splitLieChart V f W).inv)
  rw [K.pair.section_chart, Category.id_comp, Category.id_comp, relativeSection,
    ← Category.assoc, ← Adjunction.homEquiv_naturality_right, Category.assoc, Iso.inv_hom_id_assoc]

/-- The regular semisimple open in the Lie scheme of the twisted group. -/
def regularSemisimple : U.X.left.Opens := K.pair.characteristic.left ⁻¹ᵁ A.regular

theorem regularSemisimple_frame (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    (B.splitLieFrame V W U s x).left ⁻¹ᵁ K.regularSemisimple =
      x.left ⁻¹ᵁ lieRegularSemisimple p χ := by
  rw [regularSemisimple, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
    K.characteristic_frame, splitBaseFrame_regular, Over.comp_left, Scheme.Hom.comp_preimage]
  rfl

theorem regularSemisimple_adjoint (g : T ⟶ B.bundle.X) (x : T ⟶ U.X) :
    (U.adjointAction.act g x).left ⁻¹ᵁ K.regularSemisimple = x.left ⁻¹ᵁ K.regularSemisimple := by
  rw [regularSemisimple, ← Scheme.Hom.comp_preimage, ← Over.comp_left, K.adjoint,
    Over.comp_left, Scheme.Hom.comp_preimage]

theorem image_frame (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G) :
    (∃ y : T ⟶ A.base.bundle, y ≫ K.pair.sectionMap = B.splitLieFrame V W U s x) ↔
      (x ≫ χ) ≫ ε = x := by
  rw [← (B.splitLieFrame V W U s).injective.eq_iff (a := (x ≫ χ) ≫ ε),
    ← K.section_frame, ← K.characteristic_frame]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, Category.assoc y K.pair.sectionMap, K.section_comp, Category.comp_id]
  · exact fun h => ⟨_, h⟩

/-- On framed affine tests the image is exactly the translated principal centralizer. -/
theorem image_affine (s : ρ.F.obj (op T)) {C : Type u} [CommRing C] [Algebra k C]
    (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
    (ξ : Additive (lieKernel G C)) :
    (∃ y : T ⟶ A.base.bundle, y ≫ K.pair.sectionMap =
      B.splitLieFrame V W U s (i.hom ≫ vectorPoints G C ξ)) ↔ InKostantSlice p ξ := by
  rw [K.image_frame, Category.assoc, Category.assoc i.hom, cancel_epi i.hom,
    ← Category.assoc, K.isKostant.2]

end KostantPair
end ToralTwist
end Langlands.Ngo
