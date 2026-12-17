import Langlands.Ngo.KostantSquare
import Langlands.Ngo.PrincipalIsoProof
import Langlands.Ngo.PinnedTwist
import Langlands.Ngo.CentralizerFrames
import Langlands.Ngo.ToralDilationIso
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.CharacteristicDilationReduction

/-! # Principal cocharacters and the square action in outer frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

variable {S : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

/-- A fixed group homomorphism descends from the unchanged source. -/
theorem TwistedGroup.exists_fixedHom {H L : GroupScheme S} {b : D →* Aut L}
    (B : TwistedGroup ρ b) (c : H ⟶ L) (hc : ∀ d, c ≫ (b d).asIso.hom = c) :
    ∃ q : H ⟶ B.bundle, ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ H.X),
      x ≫ q.hom.hom = B.chart s (x ≫ c.hom.hom) := by
  obtain ⟨q, hq, _⟩ := twistMap (TwistedSpace.unchanged ρ H.X) B.space c.hom.hom (by
    intro d
    change 𝟙 _ ≫ c.hom.hom = c.hom.hom ≫ (b d).asIso.hom.hom.hom
    rw [Category.id_comp]
    exact congrArg (fun r : H ⟶ L => r.hom.hom) (hc d).symm)
  change H.X ⟶ B.bundle.X at q
  change ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ H.X),
    x ≫ q = B.chart s (x ≫ c.hom.hom) at hq
  have : IsMonHom q := Semidirect.isMonHom_of_mul_comp q (by
    intro T x y
    apply ρ.hom_ext
    intro R i s
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc,
      ← Category.assoc i y, hq s, hq s, hq s, MonObj.mul_comp, map_mul])
  exact ⟨Grp.homMk q, hq⟩

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {f : S ⟶ Spec (CommRingCat.of k)} {τ : D →* Aut G}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  {T : Over S}

/-- Every pinned lift fixes the principal cocharacter. -/
theorem principalGm_pinned (d : p.basedRootDatumAut) :
    principalGm p ≫ (p.basedRootDatumAutLift d).asIso.hom = principalGm p := by
  let i := p.isoOfBasedRootDatumAut d
  have h := i.cocharacter_comp (principalCocharacter p)
  rw [map_principalCocharacter i] at h
  exact h

/-- Regard a scalar on an `S`-test as a scalar on the underlying `k`-test. -/
def splitScalar (f : S ⟶ Spec (CommRingCat.of k)) (T : Over S) :
    (T ⟶ (Gm S).X) ≃* ((Over.map f).obj T ⟶ (Gm (Spec (CommRingCat.of k))).X) :=
  (Gm.pointsEquiv _ T).trans (Gm.pointsEquiv _ ((Over.map f).obj T)).symm

/-- The principal cocharacter of an outer form in all its split trivializations. -/
structure TwistedGroup.Principal where
  cocharacter : (Gm S).toGrp ⟶ B.bundle
  frame {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X) :
    t ≫ cocharacter.hom.hom = B.splitGroupFrame s (splitScalar f T t ≫ (principalGm p).hom.hom)

/-- Construct the cocharacter for any action fixing the sum of positive coroots. -/
def TwistedGroup.principal (hτ : ∀ d, principalGm p ≫ (τ d).asIso.hom = principalGm p) :
    B.Principal p := by
  let c := (Gm.baseChangeIso f).inv ≫ (GroupScheme.baseChange f).map (principalGm p)
  have hc : ∀ d, c ≫ (GroupScheme.baseChange f).map (τ d).asIso.hom = c := by
    intro d
    unfold c
    rw [Category.assoc, ← Functor.map_comp, hτ]
  refine ⟨(B.exists_fixedHom c hc).choose, ?_⟩
  intro T s t
  rw [(B.exists_fixedHom c hc).choose_spec s]
  change B.chart s _ = B.chart s ((baseChangePointsEquiv f G T).symm _)
  apply congrArg (B.chart s)
  apply (baseChangePointsEquiv f G T).injective
  rw [MulEquiv.apply_symm_apply]
  change ((Over.mapPullbackAdj f).homEquiv T G.X).symm
    (t ≫ (Gm.baseChangeIso f).inv.hom.hom ≫ (Over.pullback f).map (principalGm p).hom.hom) = _
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
  congr 1
  apply (Gm.pointsEquiv _ ((Over.map f).obj T)).injective
  exact (Gm.baseChangeUnitsEquiv_baseChangeIso_inv f T t).trans
    ((Gm.pointsEquiv _ ((Over.map f).obj T)).apply_symm_apply _).symm

/-- For a twist through pinned lifts the fixedness condition is automatic. -/
def TwistedGroup.pinnedPrincipal (β : D →* p.basedRootDatumAut)
    (F : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))) : F.Principal p :=
  F.principal p (fun d => principalGm_pinned p (β d))

namespace TwistedGroup

variable (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle)

/-- The scalar action with its normalization in every outer frame. -/
structure LieDilation where
  action : SchemeAction (Gm S).toGrp U.X
  frame {T : Over S} (s : ρ.F.obj (op T)) (t : T ⟶ (Gm S).X)
      (x : (Over.map f).obj T ⟶ vectorScheme G) :
    action.act t (B.splitLieFrame V W U s x) =
      B.splitLieFrame V W U s ((dilationAction G).act (splitScalar f T t) x)

private theorem dilation_vectorMap (g : Aut G) {Z : Over (Spec (CommRingCat.of k))}
    (t : Z ⟶ (Gm (Spec (CommRingCat.of k))).X) (x : Z ⟶ vectorScheme G) :
    (dilationAction G).act t (x ≫ vectorMap g.asIso.hom) =
      (dilationAction G).act t x ≫ vectorMap g.asIso.hom := by
  apply Langlands.AlgebraicGeometry.AffinePoints.over_hom_ext (R := k)
  intro A _ _ i
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
  obtain ⟨v, hv⟩ := (vectorPoints G A).surjective (i ≫ x)
  rw [← hv, vectorPoints_vectorMap, dilationAction_act_vectorPoints,
    dilationAction_act_vectorPoints, vectorPoints_vectorMap, map_smul (targetMapLinear g.asIso.hom A)]

@[instance_reducible] private def scalarOnPullback : SchemeAction (Gm S).toGrp W.X :=
  ToralDilation.pullAlong (splitLieChart V f W)
    ((pullAction f (dilationAction G)).restrict (Gm.baseChangeIso f).inv)

private def coordinates (T : Over S) :
    (T ⟶ W.X) ≃ ((Over.map f).obj T ⟶ vectorScheme G) :=
  (Iso.homCongr (Iso.refl T) (splitLieChart V f W)).trans
    ((Over.mapPullbackAdj f).homEquiv T _).symm

private lemma coordinates_act (t : T ⟶ (Gm S).X) (x : T ⟶ W.X) :
    coordinates V W T ((scalarOnPullback V W).act t x) =
      (dilationAction G).act (splitScalar f T t) (coordinates V W T x) := by
  change ((Over.mapPullbackAdj f).homEquiv T _).symm
    (𝟙 _ ≫ (scalarOnPullback V W).act _ _ ≫ (splitLieChart V f W).hom) = _
  rw [Category.id_comp, scalarOnPullback, ToralDilation.pullAlong_act, SchemeAction.restrict_act,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, pullAction_apply]
  congr 1
  · apply (Gm.pointsEquiv _ ((Over.map f).obj T)).injective
    exact (Gm.baseChangeUnitsEquiv_baseChangeIso_inv f T t).trans
      ((Gm.pointsEquiv _ ((Over.map f).obj T)).apply_symm_apply _).symm

private lemma coordinates_map (g : Aut G) (x : T ⟶ W.X) :
    coordinates V W T (x ≫ (lieIso W ((GroupScheme.baseChange f).mapAut G g)).hom) =
      coordinates V W T x ≫ vectorMap g.asIso.hom := by
  change ((Over.mapPullbackAdj f).homEquiv T _).symm
    (𝟙 _ ≫ (x ≫ _) ≫ (splitLieChart V f W).hom) =
    ((Over.mapPullbackAdj f).homEquiv T _).symm (𝟙 _ ≫ x ≫ _) ≫ _
  rw [Category.id_comp, Category.id_comp, Category.assoc, splitLieChart_natural,
    ← Category.assoc, Adjunction.homEquiv_naturality_right_symm]

/-- The action descends since differentials of automorphisms are linear. -/
theorem exists_lieDilation : Nonempty (B.LieDilation V W U) := by
  let : GrpObj (TwistedSpace.unchanged ρ (Gm S).X).bundle := (Gm S).grp
  obtain ⟨a, ha⟩ := TwistedSpace.descendAction twistMap
    (TwistedSpace.unchanged ρ (Gm S).X) (fun _ _ _ => rfl)
    (B.lieTwist W U) (scalarOnPullback V W) (by
      intro d
      let j := (lieIso W ((GroupScheme.baseChange f).mapAut G (τ d))).hom
      let α := scalarOnPullback V W
      change (𝟙 (Gm S).X ⊗ₘ j) ≫ α.hom = α.hom ≫ j
      have key {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ W.X) :
          α.act t (x ≫ j) = α.act t x ≫ j := by
        apply (coordinates V W T).injective
        rw [coordinates_act, coordinates_map, coordinates_map, coordinates_act, dilation_vectorMap]
      have h := key (fst (Gm S).X W.X) (snd _ _)
      simpa only [SchemeAction.act, lift_fst_snd, Category.id_comp, ← lift_whiskerLeft_assoc,
        id_tensorHom, Category.assoc] using h)
  refine ⟨⟨a, ?_⟩⟩
  intro T s t x
  let E := coordinates V W T
  change a.act t (B.lieChart W U s (E.symm x)) = B.lieChart W U s (E.symm _)
  have h : a.act t (B.lieChart W U s (E.symm x)) =
      B.lieChart W U s ((scalarOnPullback V W).act t (E.symm x)) := ha s t (E.symm x)
  rw [h]
  apply congrArg (B.lieChart W U s)
  apply E.injective
  rw [E.apply_symm_apply, coordinates_act, E.apply_symm_apply]

variable {B V W U}

theorem LieDilation.adjoint (L : B.LieDilation V W U) (g : T ⟶ B.bundle.X)
    (t : T ⟶ (Gm S).X) (x : T ⟶ U.X) :
    U.adjointAction.act g (L.action.act t x) = L.action.act t (U.adjointAction.act g x) := by
  apply ρ.hom_ext
  intro R i s
  simp only [SchemeAction.naturality]
  obtain ⟨y, hy⟩ := (B.splitLieFrame V W U s).surjective (i ≫ x)
  obtain ⟨h, hh⟩ := (B.splitGroupFrame s).surjective (i ≫ g)
  rw [← hy, ← hh, L.frame, ← splitLieFrame_adjoint, ← splitLieFrame_adjoint,
    L.frame, adjointAction_dilationAction_commute]

end TwistedGroup

namespace ToralTwist

variable {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P) {a : D →* P.Aut}
  {A : ToralTwist f ρ a} {δ : ToralDilation k P} (E : A.Dilation δ)

theorem Dilation.splitBaseFrame_act (d : ToralDilation k p.rootDatum) (s : ρ.F.obj (op T))
    (t : T ⟶ (Gm S).X) (x : (Over.map f).obj T ⟶ toralBase k p.rootDatum) :
    E.baseAction.act t (A.splitBaseFrame p e s x) =
      A.splitBaseFrame p e s (d.baseAction.act (splitScalar f T t) x) := by
  change E.baseAction.act t (A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
    (𝟙 _ ≫ x ≫ (toralBaseIso k e).inv))) = A.base.chart s
      ((Over.mapPullbackAdj f).homEquiv T _ (𝟙 _ ≫ _ ≫ (toralBaseIso k e).inv))
  rw [E.base_chart, relativeAct, Equiv.symm_apply_apply, Category.id_comp, Category.id_comp,
    ToralDilation.baseIso_inv e d δ]
  rfl

namespace KostantPair

variable {p e B} {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε) (L : B.LieDilation V W U)

theorem dilation (hg : GoodCharacteristic k p.base) (t : T ⟶ (Gm S).X) (x : T ⟶ U.X) :
    L.action.act t x ≫ K.pair.characteristic = E.baseAction.act t (x ≫ K.pair.characteristic) := by
  obtain ⟨d⟩ := (toralDilation k _ _ _ p.rootDatum).1
  apply ρ.hom_ext
  intro R i s
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
  obtain ⟨y, hy⟩ := (B.splitLieFrame V W U s).surjective (i ≫ x)
  rw [← hy, L.frame, K.characteristic_frame, K.characteristic_frame,
    E.splitBaseFrame_act p e d, characteristicDilation k G p hg χ K.isCharacteristic
      (dilationAction G) (vectorActions G).dilation_spec d]

/-- Equivariance of the descended section for the graph of the principal
cocharacter and the squaring homomorphism, on arbitrary tests. -/
theorem square (C : B.Principal p) (hg : GoodCharacteristic k p.base)
    (t : T ⟶ (Gm S).X) (x : T ⟶ A.base.bundle) :
    E.baseAction.act (t ^ 2) x ≫ K.pair.sectionMap =
      U.adjointAction.act (t ≫ C.cocharacter.hom.hom) (L.action.act (t ^ 2) (x ≫ K.pair.sectionMap)) := by
  obtain ⟨d⟩ := (toralDilation k _ _ _ p.rootDatum).1
  apply ρ.hom_ext
  intro R i s
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality,
    SchemeAction.naturality, ← Category.assoc, ← Category.assoc, MonObj.comp_pow]
  obtain ⟨y, hy⟩ := (A.splitBaseFrame p e s).surjective (i ≫ x)
  rw [← hy, E.splitBaseFrame_act p e d, K.section_frame, K.section_frame, C.frame s,
    L.frame, map_pow, K.isKostant.square hg K.isCharacteristic d, B.splitLieFrame_adjoint]

end KostantPair
end ToralTwist

end Langlands.Ngo
