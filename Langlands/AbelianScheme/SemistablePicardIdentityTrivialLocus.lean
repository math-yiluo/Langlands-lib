import Langlands.AbelianScheme.SemistablePicardIdentityFibreTriviality
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Langlands.AlgebraicGeometry.Picard.NoetherianLineBundleSeesawProof
import Langlands.AlgebraicGeometry.Picard.PicardTrivialClass

/-! # The closed triviality locus of a semistable Picard identity class -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard
open Langlands.SchemeModule
open P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper.P2mSeesawPairs
  (dualIso dualUnitIso)

/-- The locus where a bundle in the relative Picard identity component has
neutral relative class is closed over a locally noetherian test scheme. -/
theorem semistablePicardIdentityTrivialLocus {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} (hf : IsSemistableCurve f)
    {A : Subfunctor (picardFunctor f).obj} (hA : IsPicardFibreIdentity f A)
    (hField : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of R)),
      ∃ (Q : Over (Spec (.of K))), Smooth Q.hom ∧
        Nonempty (((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q))
    (T : Over (Spec (.of R))) [IsLocallyNoetherian T.left]
    (L : LineBundle (pullback f T.hom)) (hL : picardLineBundleClass f T L ∈ A.obj (op T)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ T.left), _root_.AlgebraicGeometry.IsClosedImmersion i ∧
      ∀ ⦃W : Scheme.{u}⦄ (ψ : W ⟶ T.left),
        let b : Over.mk (ψ ≫ T.hom) ⟶ T := Over.homMk ψ
        (∃ z : W ⟶ Z, z ≫ i = ψ) ↔
          (picardFunctorGrp f).map b.op (picardLineBundleClass f T L) = 1 := by
  have : IsProper f := hf.1
  have : Flat f := hf.2.1
  have : LocallyOfFinitePresentation f :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing f
  obtain ⟨hRed, hConn⟩ := semistableCurve_geometricallyReducedConnected hf
  let := hRed
  let := hConn
  have hH0 (B : Type u) [CommRing B] [Algebra R B] :
      Function.Bijective
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop :=
    bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected _ ⊤
  let hN := isInvertible_of_isLocallyFreeRankOne L.property
  let Ninv := Scheme.Modules.dualFLT L.obj
  have hInv : Scheme.Modules.IsInvertibleFLT Ninv :=
    (Scheme.Modules.IsInvertible.dual_monoidalV2 hN).1
  obtain ⟨Z, i, hi, hLoc⟩ :=
    Scheme.Modules.IsInvertible.exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
      f hH0 T.hom L.obj Ninv hN hInv
      (by
        intro K _ k ⟨s, hs⟩ _
        obtain ⟨Q, hQ, ⟨r⟩⟩ := hField K (k ≫ T.hom)
        exact semistablePicardIdentityFibreTriviality hf hA L hL K k r hQ s hs)
      (by
        intro Y g ⟨e⟩
        obtain ⟨d⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 g hN
        exact ⟨d ≪≫ dualIso e ≪≫ dualUnitIso⟩)
  refine ⟨Z, i, hi, fun {W} ψ => (hLoc ψ).trans ?_⟩
  exact (picardLineBundleClass_map_eq_one_iff_locallyIsoOver f T L ψ
    (isIso_picardPushforwardUnit (pullback.snd f T.hom))).symm

end Langlands.AbelianScheme
