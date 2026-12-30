import Langlands.Endoscopy.LieTrace.ToralBoundsProof
import Langlands.Endoscopy.LieTrace.IntegralOrbitsProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus

/-! # Nonstandard support bounds from integral charts -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
namespace NonstandardSupport
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel StableToralClassProof
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {F K : Type} [Field F] [ValuativeRel F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K] [IsAlgClosure F K] (A : DiagramPinned F K)

omit [CharZero F] [CharZero K] in
/-- Changing the pinned parameter of a common rational member just permutes
the characters tested for integrality. -/
theorem integral_iff_of_mem {X X' : ToralPoint A.datum K} {y : A.lie}
    (h : y ∈ stableToralClass A.pin X) (h' : y ∈ stableToralClass A.pin X') (c : F) :
    ToralIntegral A c X ↔ ToralIntegral A c X' := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨w, -, hw⟩ := toralOrbit_eq_iff.mp (orbit_eq_of_mem A.pin h h')
  rw [← hw]
  constructor
  · exact fun hi χ => hi (w.symm χ)
  · intro hi χ
    have hχ := hi (w χ)
    change IsIntegral 𝒪[F] (algebraMap F K c * X (w.symm (w χ))) at hχ
    rwa [LinearEquiv.symm_apply_apply] at hχ

omit [CharZero F] [CharZero K] in
/-- A chart and any pinned parameter for its point give the same integrality test. -/
theorem chart_iff (hA : IsConnectedReductive A.group) {X : ToralPoint A.datum K}
    {y : A.lie} (hy : y ∈ stableToralClass A.pin X) (Y : TorusChart y) (c : F) :
    Y.Integral K c ↔ ToralIntegral A c X := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let MK := B.obj A.group
  let p := A.pin.toSplitPinning
  have hi : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj Y.T) (B.map Y.i) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K Y.maximal.1 Y.maximal.2.1
      (maximalTorusCentralizer F A.group hA Y.T Y.i Y.maximal)
  have : IsAffineHom ((CommGroupScheme.baseChange b).obj Y.T).X.hom := hi.2.1.isAffineHom
  have : Smooth MK.X.hom := p.isConnectedReductive.smooth
  have : ConnectedSpace MK.X.left := p.isConnectedReductive.connectedSpace
  obtain ⟨g, φ, hφ⟩ := maximalTorusConjugacy K MK ((CommGroupScheme.baseChange b).obj Y.T)
    p.torus (B.map Y.i) p.inclusion hi p.isMaximalTorus
  let a := Lie.affineBaseChangeEquiv F K A.group K (AffineWeil.sectionsCoeffEquiv K MK g)
  have ha : GeometricLie.sectionOver K a = g := by
    simp only [GeometricLie.sectionOver, a, MulEquiv.symm_apply_apply]
    exact (AffineWeil.sectionsCoeffEquiv K MK).symm_apply_apply g
  let t := Lie.kernelFieldExtension (K := K) Y.T.toGrp Y.t
  let τ := Lie.targetMap (CommGroupScheme.groupHom φ.hom) K t
  let X' : ToralPoint A.datum K := (LocalExp.tangentValue τ).toIntLinearMap
  have hy' : y ∈ stableToralClass A.pin X' := by
    refine ⟨τ, fun χ => rfl, a, ?_⟩
    apply Additive.toMul.injective
    apply (Lie.kernelBaseChangeEquiv F K A.group K).symm.injective
    rw [toMul_ofMul, MulEquiv.symm_apply_apply]
    refine (GeometricLie.kernelBaseChangeEquiv_symm_adjoint_extend A.group a y).trans ?_
    rw [ha, ← Y.point, Lie.kernelFieldExtension_target, ← Lie.targetMap_comp_apply,
      hφ, Lie.targetMap_comp_apply]
    rfl
  have he (χ : characterLattice p.torus) : Y.value K (φ.hom ≫ χ) = X' χ :=
    congrArg (fun u : (DualNumber K)ˣ => (u : DualNumber K).snd)
      (Lie.characterValue_comp φ.hom χ t.val)
  rw [integral_iff_of_mem A hy hy' c]
  constructor
  · intro h χ
    rw [← he χ]
    exact h _
  · intro h χ
    have hχ := h (φ.inv ≫ χ)
    rw [← he, Iso.hom_inv_id_assoc] at hχ
    exact hχ

omit [ValuativeRel F] [CharZero K] in
/-- A rational member of a pinned toral class lies in a rational torus chart. -/
theorem chart (hA : IsConnectedReductive A.group) {X : ToralPoint A.datum K}
    {y : A.lie} (hy : y ∈ stableToralClass A.pin X) : Nonempty (TorusChart y) := by
  obtain ⟨t, -, g, hg⟩ := hy
  exact torusCharts A.group hA (T := A.pin.toSplitPinning.torus)
    A.pin.toSplitPinning.inclusion A.pin.toSplitPinning.isMaximalTorus y g t hg

/-- Integral chart cutoffs also recognize the pinned toral parameters. -/
theorem toralCutoff : ToralCutoffStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A hA
  obtain ⟨U, hcl, hinv, -, htest, hex⟩ := chartCutoff (K := K) A.group hA
  refine ⟨U, hcl, hinv, ?_, hex⟩
  intro c X _ y hy
  obtain ⟨Y⟩ := chart A hA hy
  exact (htest c y Y).trans (chart_iff A hA hy Y c)

/-- The rational members of integral pinned classes meet a common compact set
up to rational conjugacy. -/
theorem toralCompactness : ToralCompactnessStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A hA c hc
  obtain ⟨C, hC, h⟩ := chartCompactness (K := K) A.group hA c hc
  refine ⟨C, hC, ?_⟩
  rintro y ⟨X, -, hy, hi⟩
  obtain ⟨Y⟩ := chart A hA hy
  refine h y ⟨y, Y, (chart_iff A hA hy Y c).2 hi, 1, ?_⟩
  rw [map_one]
  rfl

/-- Bounded support in both directions for the nonstandard comparison. -/
theorem nonstandardBounds : NonstandardBoundsStatement :=
  nonstandardBoundsReduction toralCutoff toralCompactness

end NonstandardSupport
export NonstandardSupport (toralCutoff toralCompactness nonstandardBounds)
end Langlands.Endoscopy.LieTrace
