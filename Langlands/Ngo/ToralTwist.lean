import Langlands.Ngo.EtaleTwistMap
import Langlands.Ngo.ToralTransport
import Langlands.Ngo.GoodCharacteristic

/-! # The toral Weyl cover with outer twist -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}}

/-- For a trivial action use the original scheme and identity charts. -/
def TwistedSpace.unchanged (ρ : EtaleRightTorsor S D) (V : Over S) :
    TwistedSpace ρ (1 : D →* Aut V) where
  bundle := V
  chart _ := Equiv.refl _
  naturality _ _ _ := rfl
  changeFrame _ _ x := (Category.comp_id x).symm

section Split

variable (R : Type u) [CommRing R] {X : Type u} [AddCommGroup X] {ι : Type w} {Y : Type z}
  [AddCommGroup Y] (P : RootDatum ι X Y) [Finite ι]

/-- The affine line in which the full discriminant takes values. -/
def discriminantLine : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (Polynomial R)))

/-- The open complement of zero in the discriminant line. -/
def discriminantUnits : (discriminantLine R).left.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R)

/-- The full root product as a morphism. -/
def discriminantMap : toralBase R P ⟶ discriminantLine R :=
  (algSpec (CommRingCat.of R)).map
    (CommAlgCat.ofHom (Polynomial.aeval (R := R) (rootDiscriminant R P))).op

@[simp] theorem discriminantMap_units :
    (discriminantMap R P).left ⁻¹ᵁ discriminantUnits R = toralRegular R P := by
  change PrimeSpectrum.basicOpen (Polynomial.aeval (rootDiscriminant R P)
    (Polynomial.X : Polynomial R)) = PrimeSpectrum.basicOpen (rootDiscriminant R P)
  rw [Polynomial.aeval_X]

@[reassoc (attr := simp)] theorem toralBaseTransport_discriminantMap (d : P.Aut) :
    (toralBaseTransport R P d).asIso.hom ≫ discriminantMap R P = discriminantMap R P := by
  have h : (invariantTransport R P d⁻¹).comp (Polynomial.aeval (R := R) (rootDiscriminant R P)) =
      Polynomial.aeval (R := R) (rootDiscriminant R P) := by
    ext
    simp
  refine Eq.trans ((algSpec (CommRingCat.of R)).map_comp
    (CommAlgCat.ofHom (invariantTransport R P d⁻¹)).op
    (CommAlgCat.ofHom (Polynomial.aeval (R := R) (rootDiscriminant R P))).op).symm ?_
  exact congrArg (fun φ : Polynomial R →ₐ[R] toralInvariants R P =>
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom φ).op) h

end Split

variable {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {ι : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum ι X Y} (f : S ⟶ Spec (CommRingCat.of R))
  (ρ : EtaleRightTorsor S D) (a : D →* P.Aut)

/-- Action on the split Cartan after passage to `S`. -/
def relativeSpaceAction : D →* Aut ((Over.pullback f).obj (toralSpace R X)) :=
  ((Over.pullback f).mapAut _).comp ((toralSpaceTransport R P).comp a)

/-- Action on the split quotient after passage to `S`. -/
def relativeBaseAction : D →* Aut ((Over.pullback f).obj (toralBase R P)) :=
  ((Over.pullback f).mapAut _).comp ((toralBaseTransport R P).comp a)

@[reassoc] theorem relativeSpaceAction_cover (d : D) :
    (relativeSpaceAction f a d).asIso.hom ≫ (Over.pullback f).map (toralCover R P) =
      (Over.pullback f).map (toralCover R P) ≫ (relativeBaseAction f a d).asIso.hom := by
  exact ((Over.pullback f).map_comp _ _).symm.trans
    ((congrArg (Over.pullback f).map (toralSpaceTransport_cover R P (a d))).trans
      ((Over.pullback f).map_comp _ _))

variable [Finite ι]

/-- A twisted Cartan, its quotient, the cover and the full discriminant over `S`. -/
structure ToralTwist where
  space : TwistedSpace ρ (relativeSpaceAction f a)
  base : TwistedSpace ρ (relativeBaseAction f a)
  affineSpace : IsAffineHom space.bundle.hom
  affineBase : IsAffineHom base.bundle.hom
  cover : space.bundle ⟶ base.bundle
  cover_chart : space.IsTwistOf base ((Over.pullback f).map (toralCover R P)) cover
  discriminant : base.bundle ⟶ (Over.pullback f).obj (discriminantLine R)
  discriminant_chart : base.IsTwistOf (TwistedSpace.unchanged ρ _)
    ((Over.pullback f).map (discriminantMap R P)) discriminant

namespace ToralTwist

set_option backward.isDefEq.respectTransparency false in
/-- Twisting these affine schemes reduces to affine descent and descent of maps. -/
theorem exists_of_descent (H : AffineTwistStatement.{u,v}) (M : TwistMapStatement.{u,v}) :
    Nonempty (ToralTwist f ρ a) := by
  let : IsAffineHom ((Over.pullback f).obj (toralSpace R X)).hom := by
    change IsAffineHom (Limits.pullback.snd (toralSpace R X).hom f)
    let : IsAffine (toralSpace R X).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (toralAlgebra R X))))
    exact MorphismProperty.pullback_snd _ _ inferInstance
  let : IsAffineHom ((Over.pullback f).obj (toralBase R P)).hom := by
    change IsAffineHom (Limits.pullback.snd (toralBase R P).hom f)
    let : IsAffine (toralBase R P).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (toralInvariants R P))))
    exact MorphismProperty.pullback_snd _ _ inferInstance
  obtain ⟨B, hB⟩ := H ρ (relativeSpaceAction f a)
  obtain ⟨C, hC⟩ := H ρ (relativeBaseAction f a)
  obtain ⟨π, hπ, _⟩ := M B C _ (relativeSpaceAction_cover f a)
  obtain ⟨Δ, hΔ, _⟩ := M C (TwistedSpace.unchanged ρ _)
    ((Over.pullback f).map (discriminantMap R P)) (by
      intro d
      change (Over.pullback f).map (toralBaseTransport R P (a d)).asIso.hom ≫ _ = _ ≫ 𝟙 _
      rw [← Functor.map_comp, toralBaseTransport_discriminantMap, Category.comp_id])
  exact ⟨⟨B, C, hB, hC, π, hπ, Δ, hΔ⟩⟩

variable {f ρ a} (A : ToralTwist f ρ a)

/-- The locus of unit discriminant in the twisted base. -/
def regular : A.base.bundle.left.Opens :=
  (A.discriminant.left ≫ Limits.pullback.fst _ _) ⁻¹ᵁ discriminantUnits R

/-- The pullback of the twisted regular open in every frame. -/
theorem regular_chart {T : Over S} (s : ρ.F.obj (op T))
    (x : T ⟶ (Over.pullback f).obj (toralBase R P)) :
    (A.base.chart s x).left ⁻¹ᵁ A.regular =
      (x.left ≫ Limits.pullback.fst _ _) ⁻¹ᵁ toralRegular R P := by
  have h : (A.base.chart s x).left ≫ A.discriminant.left =
      x.left ≫ ((Over.pullback f).map (discriminantMap R P)).left :=
    congrArg CommaMorphism.left (A.discriminant_chart s x)
  unfold regular
  rw [← Scheme.Hom.comp_preimage, ← Category.assoc, h, Category.assoc]
  change (x.left ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ⁻¹ᵁ _ = _
  rw [Limits.pullback.lift_fst, ← Category.assoc, Scheme.Hom.comp_preimage, discriminantMap_units]

end ToralTwist

/-- Geometry of the twisted cover in the good characteristic range. -/
def ToralTwistCoverStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {ι : Type w} [Finite ι] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a),
      IsFinite A.cover.left ∧ Flat A.cover.left ∧ Surjective A.cover.left ∧
        Etale (A.cover.left ∣_ A.regular)

end Langlands.Ngo
