import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexAnisotropicRankSix
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7E6LeviIsotropy
import Langlands.GroupScheme.Rational.TypeE7CubicSplitFactorDichotomy

/-! # Isotropy of a full-dimensional descent of the E₇ derived Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

/-- A simply connected group over a totally complex number field whose scalar extension to a
cubic Galois field has a split pinning numbered by the `E₇` Cartan matrix is isotropic, given
trialitarian D₄ isotropy. -/
theorem not_isAnisotropic_of_cubicSplitPinning_typeE7
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F K : Type u} [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (hF : IsTotallyComplex F) (hK : Module.finrank F K = 3)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hsc : IsSimplyConnected H)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (e : p.base.support ≃ Fin 7)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) :
    ¬ IsAnisotropic H := by
  intro hAni
  rcases typeE7CubicSplitFactorDichotomy F K hK H hAni hsc p e hE with
    ⟨L, _, _, _, _, Q, _, _, d, hscQ, habsQ, hAniQ, hRank, hA, hNotE6⟩ |
    ⟨A, _, hi, hA, hAniA, hdimA, D, hDaff, l, hl, hscD, hdimD, q, f, hCartan⟩
  · let : IsTotallyComplex F := hF
    let : NumberField L := NumberField.of_module_finite F L
    exact hNotE6 (d.hasCartanMatrix_E6_of_small_anisotropic_nonTypeA hTri
      (isTotallyComplex_of_algebra F L) hscQ habsQ hAniQ hRank hA)
  · let : IsAffineHom A.X.hom := hi.isAffineHom
    let : LocallyOfFiniteType A.X.hom := hi.locallyOfFiniteType
    let : IsAffineHom D.X.hom := hDaff
    exact not_isAnisotropic_of_cubicBaseChange_closed_typeE6 hTri hF hK hA hdimA l hl hscD hdimD
      q f hCartan hAniA

/-- A semisimple group which embeds after cubic extension into a split simply
connected E₇ of the same dimension is isotropic over a totally complex number
field, given trialitarian D₄ isotropy. -/
theorem not_isAnisotropic_of_cubicBaseChange_closed_typeE7
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F K : Type u} [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (hF : IsTotallyComplex F) (hK : Module.finrank F K = 3)
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
    [LocallyOfFiniteType A.X.hom] (hA : IsSemisimple A) (hAdim : 133 ≤ Lie.dimension A)
    {D : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom D.X.hom]
    (l : (GroupScheme.baseChange (algebraBaseMap F K)).obj A ⟶ D) (hl : IsClosedSubgroup l)
    (hscD : IsSimplyConnected D) (hDdim : Lie.dimension D = 133)
    (q : SplitPinning D) (e : q.base.support ≃ Fin 7)
    (hE : ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) :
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
  have hcart (a b : d.Vertex) :
      d.cartan a b = CartanMatrix.E 7 ((v.symm.trans e) a) ((v.symm.trans e) b) := by
    obtain ⟨a, rfl⟩ := v.surjective a
    obtain ⟨b, rfl⟩ := v.surjective b
    change d.cartan (v a) (v b) = CartanMatrix.E 7 (e (v.symm (v a))) (e (v.symm (v b)))
    rw [v.symm_apply_apply, v.symm_apply_apply]
    exact ((r.comp (q.baseChangeRootDatumEquiv (F := E))).toHom.pairing).trans (hE a b)
  obtain ⟨p, eK, hEK⟩ := d.exists_numbered_splitPinning (v.symm.trans e) (CartanMatrix.E 7) hcart
    ⟨q.torus, q.inclusion ≫ τ.hom, q.isSplitTorus, hi⟩
  exact not_isAnisotropic_of_cubicSplitPinning_typeE7 hTri hF hK A hscA p eK hEK

/-- Trialitarian D₄ isotropy implies isotropy for the full-dimensional E₇ case in the
cubic splitting argument for E₈. -/
def NumberFieldTotallyComplexTypeE8E7LeviIsotropyStatement : Prop :=
  NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} →
    ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra F K]
      [FiniteDimensional F K] [IsGalois F K], IsTotallyComplex F → Module.finrank F K = 3 →
    ∀ (A : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom A.X.hom]
      [LocallyOfFiniteType A.X.hom], IsSemisimple A → 133 ≤ Lie.dimension A →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom D.X.hom]
      (l : (GroupScheme.baseChange (algebraBaseMap F K)).obj A ⟶ D),
      IsClosedSubgroup l → IsSimplyConnected D → Lie.dimension D = 133 →
      ∀ (q : SplitPinning D) (e : q.base.support ≃ Fin 7),
        (∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (e a) (e b)) →
        ¬ IsAnisotropic A

theorem numberFieldTotallyComplexTypeE8E7LeviIsotropy :
    NumberFieldTotallyComplexTypeE8E7LeviIsotropyStatement.{u} := by
  intro hTri F K _ _ _ _ _ _ hF hK A _ _ hA hAdim D _ l hl hscD hDdim q e hE
  exact not_isAnisotropic_of_cubicBaseChange_closed_typeE7 hTri hF hK hA hAdim l hl hscD hDdim q e hE

end Langlands.GroupScheme
