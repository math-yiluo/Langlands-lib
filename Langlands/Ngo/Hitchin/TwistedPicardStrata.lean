import Langlands.Ngo.Hitchin.HitchinPicardStrata
import Langlands.Ngo.Hitchin.TorusChartBaseChange
import Langlands.Ngo.Hitchin.TwistedWeylTorsor
import Langlands.Ngo.Hitchin.CameralRepresentation

/-! # Picard strata for the line bundle twist of the Chevalley base -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w e

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

/-- Ngô §§5.5 and 6.1 for the universal characteristic in the twisted
Chevalley bundle. The individual component formulas are tested with the
projected chart, the actual Weyl action and the given outer torsor. -/
def TwistedPicardStrataStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (CommRingCat.of k₀)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    (D : LineBundle X₀.left) {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {I : Type w} [Finite I] {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced] (Δ : R.Base), GoodCharacteristic k₀ Δ →
    ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ} {α : Θ →* R.Aut}
      {U : ToralTwist X₀.hom τ α} {d : ToralDilation k₀ R} (E : U.Dilation d) (W : U.Weyl)
      (P₀ : Over X₀.left) [IsFinite P₀.hom] [Etale P₀.hom] [Surjective P₀.hom]
      (s : τ.F.obj (op P₀)) (hs : ∀ V : Over X₀.left, Function.Bijective fun t : V ⟶ P₀ =>
        τ.F.map t.op s),
    let C₀ := E.twistedBase D
    let rs₀ := E.twistedRegular D
    let π₀ := E.twistedCover D
    let Z₀ := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    ∀ (A₀ : Over (Spec (CommRingCat.of k₀))) [LocallyOfFiniteType A₀.hom] [QuasiCompact A₀.hom]
      (e₀ : (schemeYoneda _).obj A₀ ≅ base X₀ C₀)
      (J₀ J₀' : CommGroupScheme C₀.left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      [Smooth J₀'.X.hom] (i₀ : J₀' ⟶ J₀) (H₀ : RegularTorusChart rs₀ π₀ P₀ J₀ M),
    H₀.RespectsDeck α Z₀ σ₀ (W.twistedAction_invariant E D) →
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
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    let P := (Over.pullback q).obj P₀
    let Z := Z₀.pullback q
    let H := H₀.pullback q
    ∀ (K : Type e) [Field K] [IsAlgClosed K] [CharZero K],
    let ρ := cameralRepresentation α
    let W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) :=
      cameralReflectionSubgroup α
    (∀ hπ : σ.IsInvariant π, H.RespectsDeck α Z σ hπ →
      ∀ H', CompatibleTorusCharts i H' H → SplitPicardFormulas X R H Z σ hπ H' ρ W₀) →
    (∀ x : Over.mk (𝟙 _) ⟶ X,
      let c := pointedParameter X rs a π x
      let z := fixedMark X x (pointedSpace X rs a π x)
      Nonempty (RigidifiedRepresentation X J c z) ∧ Nonempty (RigidifiedRepresentation X J' c z)) →
    let a₀ := evaluation X₀ e₀
    let c₀ := regularParameter X₀ rs₀ a₀
    let c := regularParameter X rs a
    letI := latticeAction ρ
    ∃ hπ : σ.IsInvariant π, H.RespectsDeck α Z σ hπ ∧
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
