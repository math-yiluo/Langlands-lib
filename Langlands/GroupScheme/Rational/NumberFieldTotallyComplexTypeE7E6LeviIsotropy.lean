import Langlands.GroupScheme.Rational.NumberFieldTypeE6CubicSplitIsotropy
import Langlands.GroupScheme.Lie.SmoothFibreRanks
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.PinningBaseChange
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof

/-! # Isotropy of a full-dimensional descent of the E₆ derived Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

/-- A semisimple group which embeds after cubic extension into a split simply
connected E₆ of the same dimension is isotropic over a totally complex number
field, given trialitarian D₄ isotropy. -/
theorem not_isAnisotropic_of_cubicBaseChange_closed_typeE6
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F K : Type u} [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (hF : IsTotallyComplex F) (hK : Module.finrank F K = 3)
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
    [LocallyOfFiniteType A.X.hom] (hA : IsSemisimple A) (hAdim : 78 ≤ Lie.dimension A)
    {D : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom D.X.hom]
    (l : (GroupScheme.baseChange (algebraBaseMap F K)).obj A ⟶ D) (hl : IsClosedSubgroup l)
    (hscD : IsSimplyConnected D) (hDdim : Lie.dimension D = 78)
    (q : SplitPinning D) (e : q.base.support ≃ Fin 6)
    (hE : ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (e a) (e b)) :
    ¬ IsAnisotropic A := by
  let A_K := (GroupScheme.baseChange (algebraBaseMap F K)).obj A
  have hA_K := connectedReductiveFieldExtensionStatement F K A hA.isConnectedReductive
  let : Smooth A.X.hom := hA.isConnectedReductive.smooth
  let : ConnectedSpace A.X.left := hA.isConnectedReductive.connectedSpace
  let : Smooth A_K.X.hom := hA_K.smooth
  let : ConnectedSpace A_K.X.left := hA_K.connectedSpace
  let : Smooth D.X.hom := q.isConnectedReductive.smooth
  let : ConnectedSpace D.X.left := q.isConnectedReductive.connectedSpace
  let : Mono l.hom.hom := hl.mono_overHom
  have hdim₁ : Lie.dimension A_K ≤ Lie.dimension D :=
    (Lie.targetMapLinear l K).finrank_le_finrank_of_injective (Lie.targetMapLinear_injective l K)
  have hdim₂ : Lie.dimension D ≤ Lie.dimension A_K := by
    rw [hDdim, SubgroupProductOrbit.lie_dimension_baseChange A (algebraBaseMap F K)]
    exact hAdim
  let : IsIso l := Lie.isIso_of_mono_of_dimension_eq l (le_antisymm hdim₁ hdim₂)
  let τ := (asIso l).symm
  have hscA := (isSimplyConnected_fieldExtension_iff (K := K) A).mp
    (IsSimplyConnected.of_iso (asIso l) hscD)
  have hi := q.isMaximalTorus.comp_iso τ
  have hQ := q.isRootDatum.comp_iso τ
  obtain ⟨d⟩ := titsIndexExistence F A hA
  let E := SeparableClosure F
  let ι : K →ₐ[F] E := IsSepClosed.lift
  let : Algebra K E := ι.toRingHom.toAlgebra
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := F) K
  let qE := q.baseChange (F := E)
  let r₀ := d.splitMaximalTorusRootDatumEquiv q.isSplitTorus hi hQ
  let rE : RootPairing.Equiv qE.rootDatum d.pinning.rootDatum :=
    r₀.comp (q.baseChangeRootDatumEquiv (F := E)).symm
  obtain ⟨w, _, hw⟩ := StarActionIndependence.exists_weyl_comp_preserves_base
    qE d.pinning.toSplitPinning rE
  let r := RootPairing.Equiv.comp w rE
  let v : q.base.support ≃ d.Vertex :=
    (q.baseChangeSimpleEquiv (F := E)).trans (r.indexEquiv.subtypeEquiv hw)
  apply numberFieldTotallyComplexTypeE6CubicSplitIsotropy_of_trialitarian hTri F K hF hK A d
    (v.symm.trans e) hscA ?_ ⟨q.torus, q.inclusion ≫ τ.hom, q.isSplitTorus, hi⟩
  intro a b
  obtain ⟨a, rfl⟩ := v.surjective a
  obtain ⟨b, rfl⟩ := v.surjective b
  change d.cartan (v a) (v b) = CartanMatrix.E 6 (e (v.symm (v a))) (e (v.symm (v b)))
  rw [v.symm_apply_apply, v.symm_apply_apply]
  exact ((r.comp (q.baseChangeRootDatumEquiv (F := E))).toHom.pairing).trans (hE a b)

/-- Trialitarian D₄ isotropy implies isotropy for the full-dimensional E₆
case in the cubic splitting argument for E₇. -/
def NumberFieldTotallyComplexTypeE7E6LeviIsotropyStatement : Prop :=
  NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} →
    ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra F K]
      [FiniteDimensional F K] [IsGalois F K], IsTotallyComplex F → Module.finrank F K = 3 →
    ∀ (A : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom A.X.hom]
      [LocallyOfFiniteType A.X.hom], IsSemisimple A → 78 ≤ Lie.dimension A →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom D.X.hom]
      (l : (GroupScheme.baseChange (algebraBaseMap F K)).obj A ⟶ D),
      IsClosedSubgroup l → IsSimplyConnected D → Lie.dimension D = 78 →
      ∀ (q : SplitPinning D) (e : q.base.support ≃ Fin 6),
        (∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 6 (e a) (e b)) →
        ¬ IsAnisotropic A

theorem numberFieldTotallyComplexTypeE7E6LeviIsotropy :
    NumberFieldTotallyComplexTypeE7E6LeviIsotropyStatement.{u} := by
  intro hTri F K _ _ _ _ _ _ hF hK A _ _ hA hAdim D _ l hl hscD hDdim q e hE
  exact not_isAnisotropic_of_cubicBaseChange_closed_typeE6 hTri hF hK hA hAdim l hl hscD hDdim q e hE

end Langlands.GroupScheme
