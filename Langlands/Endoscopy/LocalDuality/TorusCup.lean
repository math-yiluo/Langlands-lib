import Langlands.Endoscopy.LocalDuality.Splitting
import Langlands.Endoscopy.LocalDuality.ExponentialCup
import Langlands.GaloisCohomology.Local.FiniteInvariant
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Computing the torus pairing over a splitting field -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Local GaloisCohomology.Local groupCohomology Multiplicative
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory

universe u

section Maps

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The pointed cohomology set in geometric points. -/
abbrev SchemeH1 (G : GroupScheme (Spec (CommRingCat.of F))) :=
  StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints G (CommAlgCat.of F K))

/-- Change of group by postcomposition on geometric points. -/
def schemeH1Map {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) :
    SchemeH1 F K G → SchemeH1 F K H :=
  mapContinuousH1 (affinePointsTarget G f (CommAlgCat.of F K)) (fun σ x => by
    change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
    rw [Category.assoc])

variable {T U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The map on commutative first cohomology induced by a morphism of tori. -/
def torusH1Map (f : T ⟶ U) : TorusH1 F K T →* TorusH1 F K U :=
  mapContinuousH1Hom (affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K))
    (fun σ x => by
      change (_ ≫ x) ≫ (CommGroupScheme.groupHom f).hom.hom =
        _ ≫ x ≫ (CommGroupScheme.groupHom f).hom.hom
      rw [Category.assoc])

/-- The full Galois action on geometric cocharacters. -/
abbrev torusAction (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  cocharacterLattice.galoisRepresentation F K T

/-- The two fixed dual points agree by pullback through `f`. -/
def IsDualPullback (f : T ⟶ U) (κ : fixedDual (torusAction F K T))
    (κU : fixedDual (torusAction F K U)) : Prop :=
  ∀ x : cocharacterLattice (baseChanged F K T), κ.val (ofAdd x) =
    κU.val (ofAdd (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f))

end Maps

/-- The value computed using a finite splitting field, including the comparison
of its cocharacters with geometric ones and inflation on point cocycles. -/
def HasTorusValueOver (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ) : Prop :=
  let D := latticeRepresentation F E T
  ∃ (s : TensorH1 F E T ≃* TorusH1 F K T), IsSplittingMap F E K T s ∧
  ∃ (χ : fixedDual (integralAction D)),
    (∀ x : D, χ.val (ofAdd x) = κ.val (ofAdd (cocharacterLattice.towerExtension F E K T x))) ∧
  ∃ b, IsExponentialBoundary D χ b ∧
  ∃ z : cocycles₁ (unitsRepresentation F E ⊗ D),
    s (ofAdd (H1π _ z)) = y ∧ HasCupValue (unitsRepresentation F E) D (finiteInvariant F E K) b z v

/-- Evaluation over some finite Galois splitting field in the separable closure. -/
def HasTorusValue (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) (v : ℂˣ) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : Algebra E K) (_ : IsScalarTower F E K)
    (_ : FiniteDimensional F E) (_ : IsGalois F E), IsSplitTorus (baseChanged F E T).toGrp ∧
    HasTorusValueOver F E K T κ y v

/-- Compatibility with morphisms, allowing different splitting fields, lifts
and cocycles on the two sides. The identity case gives independence of choices. -/
def TorusCupDescentStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (f : T ⟶ U) (κ : fixedDual (torusAction F K T)) (κU : fixedDual (torusAction F K U)),
      IsDualPullback F K f κ κU → ∀ (y : TorusH1 F K T) (v w : ℂˣ),
        HasTorusValue F K T κ y v → HasTorusValue F K U κU (torusH1Map F K f y) w → v = w

end Langlands.Endoscopy.LocalDuality
