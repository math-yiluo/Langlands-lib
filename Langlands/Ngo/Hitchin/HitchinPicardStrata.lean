import Langlands.Ngo.Hitchin.AnisotropicDescent
import Langlands.Ngo.Hitchin.MarkedPicardModels
import Langlands.Ngo.Hitchin.NeutralTorusChart
import Langlands.Ngo.Hitchin.RegularPicardExtension

/-!
# Picard components and the anisotropic open for the universal characteristic

Ngô §§5.4.7, 5.5 and 6.1. The pointed descriptions are on the
geometric base. The open is on the original scheme of sections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.Geometry.EtalePullback (restriction)
open Langlands.AlgebraicGeometry.EtaleRelationQuotient (sheaf)

universe u v w d e f

namespace Langlands.Ngo.Hitchin

/-- Description of the two sheaves and the extension morphism on a
pointed chart using the given labels. The projection equality compares
morphisms out of the same constant cocharacter sheaf. -/
def PicardComponentSheaf.OnPointedChart {B : Scheme.{u}} {X : Over B} [Smooth X.hom]
    {A : Over B} {T C : Over X.left} {π : T ⟶ C} {rs : C.left.Opens} {a : Parameter X C A}
    {P : Over X.left} {J J' : CommGroupScheme C.left} [Smooth J.X.hom] [Smooth J'.X.hom]
    {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
    {R : RootDatum I M N} {G : Type d} [Group G] {ρ : Representation ℤ G N}
    {K : Type e} [Field K] {W₀ : (Multiplicative N →* Kˣ) → Subgroup G}
    {x : Over.mk (𝟙 _) ⟶ X}
    (E : MarkedPicardModels X rs a π P J J' R ρ W₀ x)
    (F' : PicardComponentSheaf X J' (regularParameter X rs a))
    (F : PicardComponentSheaf X J (regularParameter X rs a)) (g : F'.obj ⟶ F.obj) : Prop :=
  let p := E.label ∘ E.strata.label
  let c := pointedParameter X rs a π x
  let l := pointedToRegular X rs a π x
  let L' := neutralRelations ρ ∘ p
  let L := componentRelations ρ W₀ ∘ p
  E.neutral.DescribedBy ρ p (neutralRelations ρ) ∧
  E.full.DescribedBy ρ p (componentRelations ρ W₀) ∧
  ∃ (_ : Etale l.left) (j' : (restriction l.left _).obj F'.obj ≅ sheaf L')
    (j : (restriction l.left _).obj F.obj ≅ sheaf L),
    F'.IsChartIso c l E.neutral.affine E.neutral.q L' j' ∧
    F.IsChartIso c l E.full.affine E.full.q L j ∧
    Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection L' ≫ j'.inv ≫
      (restriction l.left _).map g ≫ j.hom =
      Langlands.AlgebraicGeometry.EtaleRelationQuotient.projection L

/-- For the universal parameter of the represented Hitchin base, the
geometric component sheaves are given on the normalization strata by the
two cocharacter quotients. Anisotropy cuts out the unique open downstairs
whose pointed restrictions select the vanishing-invariant labels. -/
def HitchinPicardStrataStatement : Prop :=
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
    (∀ x : Over.mk (𝟙 _) ⟶ X,
      let c := pointedParameter X rs a π x
      let z := fixedMark X x (pointedSpace X rs a π x)
      Nonempty (RigidifiedRepresentation X J c z) ∧ Nonempty (RigidifiedRepresentation X J' c z)) →
    let a₀ := evaluation X₀ e₀
    let c₀ := regularParameter X₀ rs₀ a₀
    let c := regularParameter X rs a
    letI := latticeAction ρ
    (∃! U, IsAnisotropicOpen X₀ J₀ c₀ U) ∧
    ∃ (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      IsPullback l (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left
        (Limits.pullback.fst A₀.hom b) ∧ IsIntegralHom l ∧ Surjective l ∧
      ∃ (F' : PicardComponentSheaf X J' c) (F : PicardComponentSheaf X J c) (g : F'.obj ⟶ F.obj),
        PicardComponentSheaf.IsExtension i F' F g ∧ Epi g ∧
        ∃ (Y : Scheme.{u}) (m : Y ⟶ (regularBase X rs a).left)
          (V : CameralNormalization X c σ π hπ m), V.IsUniversal ∧
          ∀ x : Over.mk (𝟙 _) ⟶ X,
            ∃ (S : RadicialStratification (pointedNormalization X rs a π (fixedMark X x A) m).hom)
              (E : MarkedPicardModels X rs a π P J J' R ρ W₀ x),
              E.strata = S.strata ∧ E.full.chart = H ∧ CompatibleTorusCharts i E.neutral.chart H ∧
              IsPointedMonodromy X rs a π x Z σ hπ E.r E.strata E.label ∧
              PicardComponentSheaf.OnPointedChart E F' F g ∧
              ∀ U, IsAnisotropicOpen X₀ J₀ c₀ U →
                RestrictsToIndices E.strata {j | VanishingInvariants N (E.label j)}
                  (pointedAnisotropicOpen X rs a π (fixedMark X x A) (l ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin
