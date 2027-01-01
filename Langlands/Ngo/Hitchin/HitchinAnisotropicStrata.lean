import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.MarkedPicardModels
import Langlands.Ngo.Hitchin.NeutralTorusChart
import Langlands.Ngo.Hitchin.SectionRepresentation

/-!
# Anisotropy and the two geometric component quotients

Ngô §§5.4.7, 5.5.1–4 and 6.1. The calculation uses single-curve
formulas and does not require a relative scheme of rigidified torsors.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient renaming projection → quotientProjection

universe u v w d e f

namespace Langlands.Ngo.Hitchin

/-- Global torsors for all cocharacters and the quotient presentation of
geometric components. Locally given cocharacter labels realize the quotient
sheaf. For arbitrary torsor families the comparison also requires openness
of equality of their component assignments. -/
def GeometricPicardQuotient {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) [Smooth J.X.hom] (a : Parameter X C A)
    {N : Type u} [AddCommGroup N] {G : Type d} [Group G] (ρ : Representation ℤ G N)
    (p : A.left → Subgroup G × Subgroup G) (L : Subgroup G × Subgroup G → AddSubgroup N) : Prop :=
  ComponentQuotientOnStrata ρ p L ∧
  ∃ (h : GeometricCentralizersAffine X J a) (q : GeometricComponentMaps (geometricPicardGroup X J a h) N),
    PresentsGeometricComponents q (L ∘ p) ∧
    (∀ ν : N, ∃ F : Picard X J a, ∀ U : A.left.Etale,
      picardValues X J a h U
        ((FppfTorsor.reindex J.toGrp (testCurveMap X a ((Scheme.Etale.forget A.left).obj U))).obj F)
          = label q U ν) ∧
    Realizes (fun U => Set.range (label q U)) q (L ∘ p) ∧
    (OpenEquality (picardFamilies X J a h) → Realizes (picardFamilies X J a h) q (L ∘ p))

/-- The two presentations together with the unique epimorphism taking
the neutral projection to the full projection. -/
def GeometricPicardQuotients {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom] (a : Parameter X C A)
    {N : Type u} [AddCommGroup N] {G : Type d} [Group G] (ρ : Representation ℤ G N)
    {K : Type e} [Field K] (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
    (p : A.left → Subgroup G × Subgroup G) : Prop :=
  GeometricPicardQuotient X J' a ρ p (neutralRelations ρ) ∧
  GeometricPicardQuotient X J a ρ p (componentRelations ρ W₀) ∧
  ∃! g : neutralComponentSheaf ρ p ⟶ componentSheaf ρ W₀ p,
    Epi g ∧ quotientProjection (neutralRelations ρ ∘ p) ≫ g =
      quotientProjection (componentRelations ρ W₀ ∘ p)

/-- The anisotropic open on the represented regular base, detected by
invariants on the pointed strata. The cocharacter quotients compute the
two geometric component groups and their labels lift to global torsors. -/
def HitchinAnisotropicStrataStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (CommRingCat.of k₀)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    (C₀ : Over X₀.left) (rs₀ : C₀.left.Opens) (A₀ : Over (Spec (CommRingCat.of k₀)))
    [LocallyOfFiniteType A₀.hom] [QuasiCompact A₀.hom]
    (e₀ : (schemeYoneda _).obj A₀ ≅ base X₀ C₀)
    (J₀ J₀' : CommGroupScheme C₀.left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
    [GeometricallyConnected (J₀.X.hom ∣_ rs₀)] [Smooth J₀'.X.hom] (i₀ : J₀' ⟶ J₀),
    IsRelativeIdentityComponent J₀.toGrp (CommGroupScheme.groupHom i₀) →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k₀))
      [IsIntegralHom b] [Surjective b] (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom], StacksIsProjective X.hom →
    ∀ (q : X.left ⟶ X₀.left) (h : IsPullback q X.hom X₀.hom b),
    letI : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let A := (Over.pullback b).obj A₀
    let C := (Over.pullback q).obj C₀
    let p : C.left ⟶ C₀.left := Limits.pullback.fst C₀.hom q
    let rs := p ⁻¹ᵁ rs₀
    let a := evaluation X (changeRepresentation h e₀)
    let J := (CommGroupScheme.baseChange p).obj J₀
    let J' := (CommGroupScheme.baseChange p).obj J₀'
    let i := (CommGroupScheme.baseChange p).map i₀
    letI : Smooth J.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd J₀.X.hom p))
    letI : Smooth J'.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd J₀'.X.hom p))
    ∀ (T : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      [Etale (π.left ∣_ rs)] (L : GroupScheme X.left) [IsFinite L.X.hom] [Etale L.X.hom]
      (σ : SchemeAction L T) (hπ : σ.IsInvariant π), SimplyTransitiveOver X rs π σ →
    ∀ (W : Type d) [Group W] [Finite W] (D : Type f) [Group D] [Finite D]
      (φ : D →* MulAut W) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
      (Z : DeckSections P L φ), Z.IsSplitting → IsUnit (Nat.card W : k) →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      [Module.Free ℤ N] [Module.Finite ℤ N] (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)
      (ρ : Representation ℤ (SemidirectProduct W D φ) N)
      (K : Type e) [Field K] [IsAlgClosed K] [CharZero K]
      (W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct W D φ)),
    (∀ H', CompatibleTorusCharts i H' H → SplitPicardFormulas X R H Z σ hπ H' ρ W₀) →
    let a₀ := evaluation X₀ e₀
    let c₀ := regularParameter X₀ rs₀ a₀
    let c := regularParameter X rs a
    letI := latticeAction ρ
    (∃! U, IsAnisotropicOpen X₀ J₀ c₀ U) ∧
    ∃ (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      IsPullback l (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left
        (Limits.pullback.fst A₀.hom b) ∧ IsIntegralHom l ∧ Surjective l ∧
      ∃ (Y : Scheme.{u}) (m : Y ⟶ (regularBase X rs a).left)
        (V : CameralNormalization X c σ π hπ m), V.IsUniversal ∧
        ∀ x : Over.mk (𝟙 _) ⟶ X,
          ∃ (r : Spec (CommRingCat.of k) ⟶ P.left)
            (S : RadicialStratification (pointedNormalization X rs a π (fixedMark X x A) m).hom)
            (F : S.strata.Index → Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)),
            r ≫ P.hom = x.left ∧ IsPointedMonodromy X rs a π x Z σ hπ r S.strata F ∧
            let t := F ∘ S.strata.label
            let d := pointedParameter X rs a π x
            GeometricPicardQuotients X J J' d ρ W₀ t ∧
            NeutralStalkComparison X₀ J₀' c₀ (forgetToRegular X rs a π (fixedMark X x A) ≫ l) ρ t ∧
            ∀ U, IsAnisotropicOpen X₀ J₀ c₀ U →
              RestrictsToIndices S.strata {j | VanishingInvariants N (F j)}
                (pointedAnisotropicOpen X rs a π (fixedMark X x A) (l ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin
