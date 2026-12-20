import Langlands.Ngo.Hitchin.LinearSpectralStrata
import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.Ngo.Hitchin.GmComponents
import Langlands.Ngo.Hitchin.GmFrameProof
import Langlands.Ngo.Hitchin.SpectralRank
import Langlands.AlgebraicGeometry.NormalizationUnitsProof
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # Normalization strata of the linear spectral curves from the general statements -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

attribute [local instance] isAffineHom_gm smooth_gm

/-- On a reduced projective pure curve over an algebraically closed field,
a curve normalization gives the Picard formula whose kernel dimension is
Serre's delta of that normalization. -/
theorem spectralPicardFormula_of_normalization (hK : NormalizationKernelStatement.{u})
    (hM : NormalizationMultidegreeStatement.{u}) {K : Type u} [Field K] [IsAlgClosed K]
    (E : GmFrameEquivalence.{u}) (Y : Over (Spec (CommRingCat.of K))) [IsReduced Y.left]
    (hY : StacksIsProjective Y.hom) (hd : HasPureDimension Y.left 1)
    {Z : Scheme.{u}} (ξ : Z ⟶ Y.left) (hξ : IsCurveNormalization ξ) (d : ℕ)
    (hδ : d = serreDelta Y.hom ξ) : SpectralPicardFormula E Y d := by
  have : IsProper Y.hom := hY.isProper
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsFinite ξ := hξ.1
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian ξ
  obtain ⟨-, hsurj, -⟩ := normalizationUnits K Y.left Z Y.hom hY hd ξ hξ
  obtain ⟨-, R, hR⟩ := hK K Y.left Z Y.hom hY hd ξ hξ
  obtain ⟨e, he⟩ := hM K Y hY hd Z ξ hξ
  refine ⟨Z, inferInstance, ξ, hξ, hsurj, ⟨R, hδ ▸ hR⟩, (E.componentsEquiv Y).trans e, ?_⟩
  intro P
  rw [AddEquiv.trans_apply, GmFrameEquivalence.componentsEquiv_class]
  exact he _

/-- The spectral normalization space, the framed kernel and the multidegree
statements of Ngô §5.1 together give §5.1 for the universal linear spectral
family on its generically regular open. -/
def LinearSpectralStrataReductionStatement : Prop :=
  SpectralNormalizationStatement.{u} → NormalizationKernelStatement.{u} →
    NormalizationMultidegreeStatement.{u} → LinearSpectralStrataStatement.{u}

/-- Apply the spectral normalization statement to the generically étale
spectral cover, then the kernel and multidegree statements to a
normalization of each geometric fibre. -/
theorem linearSpectralStrata_of_normalization : LinearSpectralStrataReductionStatement.{u} := by
  intro hN hK hM k _ X _ _ hX D n A _ _ e rs U a Y
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hc : IsGenericallyEtaleCurveCover (Spectral.π X a) (projection X U) :=
    cameralCover_isGenericallyEtaleCurveCover X hX (Spectral.incidenceMap D n) rs a
      (genericallyRegular_regularParameter X rs (evaluation X e))
  have : IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  have : IsNoetherian U.left := by
    change IsNoetherian (genericallyRegular X rs (evaluation X e)).toScheme
    exact
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp
          (TopologicalSpace.NoetherianSpace.isCompact
            (genericallyRegular X rs (evaluation X e) : Set A.left)) }
  have : LocallyOfFiniteType U.hom :=
    inferInstanceAs (LocallyOfFiniteType ((genericallyRegular X rs (evaluation X e)).ι ≫ A.hom))
  have : QuasiCompact U.hom := inferInstance
  obtain ⟨hfib, B, p, M, δ, hM', -, hproj, hsep, -, -, hft, hqc, hbij, hcc, hδ, hδc, hfin, hlev⟩ :=
    hN k X U Y (Spectral.π X a) (Spectral.π_projection X a) hc
  obtain ⟨E⟩ := gmFrameStatement.{u}
  refine ⟨hc, B, p, M, δ, E, hM', hproj, hsep, hft, hqc, hbij, hcc, hδ, hδc, hfin, hlev, ?_⟩
  intro K _ _ s
  obtain ⟨hred, hproj', hdim, ⟨M₀⟩, hnorm⟩ := hfib K s
  have : IsReduced (Over.mk (pullback.snd Y.hom s)).left := hred
  exact spectralPicardFormula_of_normalization hK hM E (Over.mk (pullback.snd Y.hom s))
    hproj' hdim M₀.ξ (hnorm M₀) _ (hδ K s M₀.Z M₀.ξ (hnorm M₀))

end Langlands.Ngo.Hitchin
