import Langlands.BaseChange.Unitary.SimilitudeCutFamily
import Langlands.BaseChange.Unitary.SimilitudeMatchedVariation
import Langlands.BaseChange.Unitary.SimilitudeFiniteSectorTraceReplacementProof

/-! # Spherical trace comparison in one archimedean sector -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

open Langlands.Analysis.OperatorIdeals Langlands.Hecke.TestFunction
open scoped Classical CompactlySupported

namespace Langlands.BaseChange.Unitary.SimilitudeTensorTest
variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
  (f : SimilitudeTensorTest k G U) {v : Langlands.Global.FinitePlace k}
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (c : X ≃ₜ* PlaceGroupPoints k G (.inr v))

/-- The tensor at the original level obtained by replacing a single local test. -/
def atLevelVariation (hv : v ∈ S) (K : Subgroup X) (hK : ∀ x ∈ U.level v, c.symm x ∈ K)
    (b : SchwartzBruhat X) (hb : b ∈ biInvariant K K) : SimilitudeTensorTest k G U :=
  let u := pullback c.symm.toHomeomorph b
  ofFactors U f.arch (Function.update f.atFinite v u)
    (by
      intro w x y z
      by_cases hw : w = v
      · subst w
        rw [Function.update_self]
        change b (c.symm (x.val * z * y.val)) = b (c.symm z)
        rw [map_mul, map_mul]
        exact (hb.2 ⟨_, hK y y.property⟩ _).trans (hb.1 ⟨_, hK x x.property⟩ _)
      · rw [Function.update_of_ne hw]
        exact f.biLevel w x y z)
    (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ v from fun h => hw (h ▸ hv))]
      exact f.unitAway w hw z) f.archConvolutions

omit [IsTopologicalGroup X] in
theorem atLevelVariation_global (hv : v ∈ S) (K : Subgroup X)
    (hK : ∀ x ∈ U.level v, c.symm x ∈ K) (b : SchwartzBruhat X) (hb : b ∈ biInvariant K K) :
    (f.atLevelVariation c hv K hK b hb).global = f.vary hv (pullback c.symm.toHomeomorph b) :=
  (f.vary_eq hv (f.atLevelVariation c hv K hK b hb) (pullback c.symm.toHomeomorph b) (fun _ _ => rfl) rfl rfl).symm

/-- The chart carries the prescribed local level into a group containing the tensor level. -/
def RespectsLevel (U : SimilitudeTensorLevel k G S) (K : Subgroup X) : Prop :=
  ∀ x ∈ U.level v, c.symm x ∈ K

end Langlands.BaseChange.Unitary.SimilitudeTensorTest
namespace Langlands.BaseChange.Unitary


variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l}
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n} (C : SimilitudeRealizedLocalComparison D E)

local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
private local instance : IsAffine (G₁).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G₀
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G₀).X
private local instance : LocallyOfFiniteType (G₁).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G₀
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G₀
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G₀).X

open scoped Classical CompactlySupported
open Langlands.Global.AdelicGroupPoints
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

local notation "i₀" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution
local notation "i₁" => restrictedScalarTorus D.basis D.involution.involution L
local notation "I₀" => NumberField.InfinitePlace k
open SimilitudeTensorTest

private theorem action_local (g : E.upper.G) :
    localAdelicAut k τ₀ (.inr D.v₀) (C.upper g) = C.upper (E.action g) := by
  rw [C.action]
  change atPlace k G₁ (.inr D.v₀) (AdelicGroupPoints.map k G₁ G₁ (τ₀).asIso.hom
    (ofPlace k G₁ (.inr D.v₀) (C.upper g))) = _
  rw [atPlace_map, atPlace_ofPlace_same]
  rfl

include C in
private theorem action_inverse_continuous : Continuous E.action.symm := by
  let t := localAdelicAut k τ₀ (.inr D.v₀)
  have he : E.action.symm = C.upper.symm ∘ t.symm ∘ C.upper := by
    funext g
    apply C.upper.injective
    simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
    apply t.injective
    rw [ContinuousMulEquiv.apply_symm_apply, show t _ = _ from action_local C (E.action.symm g),
      MulEquiv.apply_symm_apply]
  rw [he]
  exact C.upper.symm.continuous.comp (t.symm.continuous.comp C.upper.continuous)

set_option maxHeartbeats 1600000 in
/-- In a sector with projected upper factor and projected or vanishing lower action,
the elementary trace equations imply the spherical equation at the same levels. -/
theorem similitudeSectorIdentity
    {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G₀ S}
    {W : SimilitudeTensorLevel k G₁ S} (u : SimilitudeTensorTest k G₀ U)
    (w : SimilitudeTensorTest k G₁ W) (hv : D.v₀ ∈ S)
    (d : SimilitudeTraceNormalization k G₀ i₀) (d' : SimilitudeTraceNormalization k G₁ i₁)
    (σ : SimilitudeTwistNormalization k G₁ i₁ τ₀)
    (hReplace : UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E)
    (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) (hσ : Continuous E.action)
    (levels : SimilitudeHyperspecialElementaryPairs E JF JL hσ)
    (hU : RespectsLevel C.base U JF.subgroup)
    (hW : RespectsLevel C.upper W JL.subgroup)
    (hG : IsConnectedReductive G₀) (hH : IsConnectedReductive G₁)
    (a : SimilitudeGlobalArchimedeanCharts D) (ha : a.base.AtLevel U) (ha' : a.extension.AtLevel W)
    (hu : (∃ p : SimilitudeArchimedeanSector I₀ n, IsSimilitudeArchimedeanProjection a.base p u.arch) ∨
      ∀ b ∈ biInvariant JF.subgroup JF.subgroup,
        similitudeIntegratedAction k G₀ i₀ d (u.vary hv (pullback C.base.symm.toHomeomorph b)) = 0)
    (q : SimilitudeArchimedeanSector (I₀ × Fin l) n)
    (hw : IsSimilitudeArchimedeanProjection a.extension q w.arch)
    (hElementary : ∀ (p : SimilitudeElementaryParameter E), p.IsRegular →
        ∀ (hoF : IsOpen (elementarySupport E.base.K p.leviF p.base.t.val 1))
          (hoL : IsOpen (elementarySupport E.upper.K p.leviL p.upper.t.val E.action)),
        SimilitudeTracePairIdentity D d d' σ
          (u.vary hv (pullback C.base.symm.toHomeomorph (elementaryFunction p E.base.K hoF)))
          (w.vary hv (pullback C.upper.symm.toHomeomorph (twistedElementaryFunction p E.upper.K hσ hoL))))
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) (hnorm : IsNormPair E f φ) :
    SimilitudeTracePairIdentity D d d' σ
          (u.vary hv (pullback C.base.symm.toHomeomorph f))
          (w.vary hv (pullback C.upper.symm.toHomeomorph φ)) := by
  let : SecondCountableTopology (PlaceGroupPoints k G₀ (.inr D.v₀)) :=
    PlaceGroupPoints.secondCountableTopology k G₀ _
  let : SecondCountableTopology (PlaceGroupPoints k G₁ (.inr D.v₀)) :=
    PlaceGroupPoints.secondCountableTopology k G₁ _
  let : SecondCountableTopology E.base.G := C.base.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology E.upper.G := C.upper.toHomeomorph.secondCountableTopology
  let J := similitudeTwistAction k G₁ i₁ σ
  obtain ⟨A⟩ := u.projected_cutFamily C.base E.base.normalizedHaar d hv 1 (MulEquiv.refl _)
    continuous_id (fun _ _ => rfl)
  obtain ⟨B'⟩ := w.projected_cutFamily C.upper E.upper.normalizedHaar d' hv J E.action
    (action_inverse_continuous C) (placeAction_twist C.upper d' σ E.action (action_local C))
  obtain ⟨t, ht, hl, hr⟩ := exists_projected_spectrum E A B' JF JL
  let traceF := fun b => operatorTrace (similitudeIntegratedAction k G₀ i₀ d (u.vary hv (pullback C.base.symm.toHomeomorph b)))
  let traceL := fun b => operatorTrace ((similitudeIntegratedAction k G₁ i₁ d' (w.vary hv (pullback C.upper.symm.toHomeomorph b))).comp J)
  refine similitudeFiniteSectorTraceReplacement E traceF traceL (similitudeTraceComparisonScalar n l)
    hReplace JF JL hσ levels t ht ?_ ?_ hElementary f φ hnorm
  · intro b hb
    have he : u.cutFamily C.base d hv 1 b = u.placeFamily C.base d hv 1 b := by
      rcases hu with ⟨p, hp⟩ | hzero
      · exact u.cutFamily_eq C.base d hv 1 b JF.subgroup hU hb hG a.base ha p hp
      · have hz : u.placeFamily C.base d hv 1 b = 0 := hzero b hb
        rw [cutFamily, hz, mul_zero]
    rw [← hl b hb, he]
    rfl
  · intro b hb
    rw [← hr b hb, w.cutFamily_eq C.upper d' hv J b JL.subgroup hW hb hH a.extension ha' q hw]
    rfl

end Langlands.BaseChange.Unitary
