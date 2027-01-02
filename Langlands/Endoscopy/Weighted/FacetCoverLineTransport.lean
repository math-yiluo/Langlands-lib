import Langlands.Endoscopy.Weighted.FacetCoverGeneration
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.GroupScheme.Rational.CrossTorusRootTransport

/-! # Transport of normalized opposite root maps under twisted conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverConstruction

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization
open Geometry.Building.SplitIntegralPinning GroupScheme.Lie
open GroupScheme.GaloisPointComparison KostantGalois EquivariantCharacterValueDescent
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange RationalPinned.gaAffine

section Split
variable {E : Type u} [Field E] {G : GroupScheme (Spec (CommRingCat.of E))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

private theorem pair_conj {n : rationalPoints G} {e : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n e) {χ : characterLattice p.torus}
    {x y : rationalPoints G} (h : RelativeRoot.IsOppositeFactorPair p.inclusion χ x (y, y)) :
    RelativeRoot.IsOppositeFactorPair p.inclusion (characterAut e χ)
      (n * x * n⁻¹) (n * y * n⁻¹, n * y * n⁻¹) := by
  have hy := RelativeRoot.comp_mem_subgroup_of_transport (i := p.inclusion) (j := p.inclusion)
    e (G.innerIso n).hom hn (-χ) h.1
  rw [map_neg, comp_innerIso_hom, constantPoint_self] at hy
  refine ⟨hy, hy, ?_⟩
  have hmem : n ∈ normalizerPoints p.inclusion := ⟨e, hn⟩
  have hprod : y * x * y ∈ normalizerPoints p.inclusion := h.2.2
  change n * y * n⁻¹ * (n * x * n⁻¹) * (n * y * n⁻¹) ∈ _
  rw [show n * y * n⁻¹ * (n * x * n⁻¹) * (n * y * n⁻¹) = n * (y * x * y) * n⁻¹ by group]
  exact mul_mem (mul_mem hmem hprod) (inv_mem hmem)

private theorem line_of_tangent {j : p.rootIndex} (Y : Pair p j)
    {f : Ga E ⟶ G} {χ : characterLattice p.torus} (hf : VectorGroup.IsTorusEquivariant p.inclusion f χ)
    (c : Eˣ) (hd : targetMapLinear f E (gaEpsilon E) =
      c.val • targetMapLinear Y.positive E (gaEpsilon E))
    (hy : targetMapLinear Y.positive E (gaEpsilon E) ≠ 0) :
    χ = p.rootDatum.root j ∧ f = scaleHom c.val ≫ Y.positive := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have he : χ = p.rootDatum.root j := PinnedWord.eq_of_mem_weightSpace (p := p)
    (show targetMapLinear f E (gaEpsilon E) ≠ 0 by rw [hd]; exact smul_ne_zero c.ne_zero hy)
    (LinkedRoots.tangent_mem hf)
    (by rw [hd]; exact Submodule.smul_mem _ _ (LinkedRoots.tangent_mem Y.positive_equivariant))
  subst χ
  refine ⟨rfl, eq_of_isTorusEquivariant' (rootIndex_pairing_two p j)
    Y.positive_represents Y.positive_equivariant hf (isTorusEquivariant_scaleHom Y.positive_equivariant _) ?_⟩
  rw [hd, targetMap_scaleHom_comp_gaEpsilon]

private def moved (n : rationalPoints G) (w : Ga E ⟶ G) : Ga E ⟶ G :=
  VectorGroup.conjugateMap w n

private theorem conjugate_derivative (n : rationalPoints G) (w : Ga E ⟶ G) :
    targetMapLinear (moved n w) E (gaEpsilon E) =
      adjoint G E (AffineWeil.sectionsCoeffEquiv E G n) (targetMapLinear w E (gaEpsilon E)) := by
  rw [moved, VectorGroup.conjugateMap, targetMapLinear_comp, LinearMap.comp_apply,
    targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]

end Split

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

private theorem galois_point (σ : Gal(K/F)) (x : rationalPoints ((BC).obj C.G)) :
    TransferFactor.basePoints F K C.G (rationalConjugate F K C.G σ x) =
      σ • TransferFactor.basePoints F K C.G x := by
  rw [TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    TransferFactor.basePoints_eq_baseChangeCoeffEquiv', baseChangeCoeffEquiv_rationalConjugate]
  rfl

private theorem galois_line (σ : Gal(K/F)) (f : Ga K ⟶ (BC).obj C.G) (t : K) :
    rationalConjugate F K C.G σ (fieldRootPoint f t) =
      fieldRootPoint (lineConjugate σ f) (σ t) := by
  have he (w : Ga K ⟶ (BC).obj C.G) (s : K) :
      TransferFactor.basePoints F K C.G (fieldRootPoint w s) =
        Lie.affineBaseChangeEquiv F K C.G K (simpleRootPoint w s) := by
    change Lie.affineBaseChangeEquiv F K C.G K
      (AffineWeil.sectionsCoeffEquiv K _ (fieldRootPoint w s)) = _
    rw [KostantRootMaps.fieldRootPoint_coeff, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
    rfl
  apply (TransferFactor.basePoints F K C.G).injective
  rw [galois_point, he, he, ← point_simpleRootPoint,
    KostantGalois.point, MulEquiv.apply_symm_apply]
  rfl

private theorem twisted_normalizer (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    (hz : ∀ h, ∃ t, z * (σ • C.point h) * z⁻¹ = C.point t)
    (n : rationalPoints ((BC).obj C.G))
    (hn : TransferFactor.basePoints F K C.G n = C.g⁻¹ * z * (σ • C.g)) :
    n ∈ normalizerPoints C.p.toSplitPinning.inclusion := by
  apply chart_normalizes C n
  intro h
  have e : σ • Lie.affineBaseChangeEquiv F K C.G K
      (inverseConjugate F K C.p.torus σ⁻¹⁻¹ h ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
    rw [C.galois_torusPoint σ⁻¹, smul_inv_smul]
  obtain ⟨t, ht⟩ := hz (inverseConjugate F K C.p.torus σ⁻¹⁻¹ h)
  refine ⟨t, ?_⟩
  unfold Chart.point at ht ⊢
  rw [smul_mul', smul_mul', smul_inv', e] at ht
  rw [chartEquiv, MulEquiv.trans_apply, MulAut.conj_apply, hn, ← ht]
  group

private theorem change_chart (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    {a b : R} (c : Kˣ)
    (hd : adjoint C.G K z (σ • C.root a) = c.val • C.root b) :
    adjoint C.G K (C.g⁻¹ * z * (σ • C.g))
      (σ • (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw a))) =
      c.val • Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw b) := by
  have he : σ • C.root a = adjoint C.G K (σ • C.g)
      (σ • (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw a))) :=
    adjoint_naturality C.G σ.toAlgHom C.g _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← he, hd, Chart.root,
    map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

private def movedWeight (σ : Gal(K/F)) (e : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus)
    (a : R) : characterLattice C.p.toSplitPinning.torus :=
  characterAut e (characterLattice.galoisRepresentation F K C.p.torus σ
    (C.p.toSplitPinning.rootDatum.root (C.L.index.symm a)))

set_option maxHeartbeats 300000 in
private theorem raw_derivative (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    (n : rationalPoints ((BC).obj C.G))
    (hn : TransferFactor.basePoints F K C.G n = C.g⁻¹ * z * (σ • C.g))
    {a b : R} (c : Kˣ)
    (hd : adjoint C.G K z (σ • C.root a) = c.val • C.root b) :
    adjoint ((BC).obj C.G) K (AffineWeil.sectionsCoeffEquiv K _ n)
      (Lie.baseChangeGaloisEquiv F K C.G σ (C.raw a)) = c.val • C.raw b := by
  apply (Lie.kernelBaseChangeLinearEquiv F K C.G K).injective
  have he : Lie.kernelBaseChangeLinearEquiv F K C.G K
        (Lie.baseChangeGaloisEquiv F K C.G σ (C.raw a)) =
      σ • (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw a)) :=
    (Lie.kernelBaseChangeLinearEquiv F K C.G K).apply_symm_apply _
  have hn' : Lie.affineBaseChangeEquiv F K C.G K
      (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G) n) = C.g⁻¹ * z * (σ • C.g) := hn
  refine (Lie.kernelBaseChangeLinearEquiv_adjoint F K C.G (A := K)
    (AffineWeil.sectionsCoeffEquiv K _ n) (Lie.baseChangeGaloisEquiv F K C.G σ (C.raw a))).trans ?_
  refine Eq.trans ?_ ((Lie.kernelBaseChangeLinearEquiv F K C.G K).map_smul c.val (C.raw b)).symm
  rw [hn', he]
  exact change_chart C σ z c hd

set_option maxHeartbeats 300000 in
private theorem twisted_derivative (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    (n : rationalPoints ((BC).obj C.G))
    (hn : TransferFactor.basePoints F K C.G n = C.g⁻¹ * z * (σ • C.g))
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hx : targetMapLinear X.positive K (gaEpsilon K) = C.raw a)
    (hy : targetMapLinear Y.positive K (gaEpsilon K) = C.raw b)
    (hd : adjoint C.G K z (σ • C.root a) = c.val • C.root b) :
    targetMapLinear (moved n (lineConjugate σ X.positive)) K (gaEpsilon K) =
      c.val • targetMapLinear Y.positive K (gaEpsilon K) := by
  refine (conjugate_derivative n (lineConjugate σ X.positive)).trans ?_
  rw [lineConjugate_derivative, hx, hy]
  exact raw_derivative C σ z n hn c hd

set_option maxHeartbeats 90000

private theorem chart_conjugate (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    (n : rationalPoints ((BC).obj C.G))
    (hn : TransferFactor.basePoints F K C.G n = C.g⁻¹ * z * (σ • C.g))
    (x : rationalPoints ((BC).obj C.G)) :
    z * (σ • chartEquiv C x) * z⁻¹ =
      chartEquiv C (n * rationalConjugate F K C.G σ x * n⁻¹) := by
  simp only [chartEquiv, MulEquiv.trans_apply, MulAut.conj_apply, smul_mul', smul_inv',
    map_mul, map_inv, hn, galois_point]
  group

private theorem opposite_transport (σ : Gal(K/F)) (n : rationalPoints ((BC).obj C.G))
    {e : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint C.p.toSplitPinning.inclusion n e)
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hw : movedWeight C σ e a =
        C.p.toSplitPinning.rootDatum.root (C.L.index.symm b))
    (hpos : ∀ s, n * rationalConjugate F K C.G σ (X.xpPoint s) * n⁻¹ = Y.xpPoint (c.val * σ s))
    (s : K) : n * rationalConjugate F K C.G σ (X.xmPoint s) * n⁻¹ =
      Y.xmPoint (c.val⁻¹ * σ s) := by
  unfold movedWeight at hw
  have hu (v : Kˣ) : n * rationalConjugate F K C.G σ (X.xmPoint (-(v : K)⁻¹)) * n⁻¹ =
      Y.xmPoint (c.val⁻¹ * σ (-(v : K)⁻¹)) := by
    have hg := RelativeRoot.IsOppositeFactorPair.rationalConjugate F K C.p.inclusion
      (X.isOppositeFactorPair_xpPoint v) σ
    have hq := pair_conj (p := C.p.toSplitPinning) hn hg
    rw [hw, hpos] at hq
    have hr := Y.eq_of_isOppositeFactorPair (c * Units.map σ.toMonoidHom v) hq
    have ht := congrArg Prod.fst hr
    change _ = Y.xmPoint (-((c : K) * σ v)⁻¹) at ht
    refine ht.trans (congrArg Y.xmPoint ?_)
    rw [map_neg, map_inv₀, mul_neg, mul_inv_rev, mul_comm]
  by_cases hs : s = 0
  · rw [hs, map_zero, mul_zero, show X.xmPoint 0 = 1 from X.pinnedData.xm_zero,
      show Y.xmPoint 0 = 1 from Y.pinnedData.xm_zero, map_one, mul_one, mul_inv_cancel]
  · simpa only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0, inv_neg, inv_inv, neg_neg]
      using hu (-(Units.mk0 s hs)⁻¹)

private theorem positive_transport (σ : Gal(K/F)) (n : rationalPoints ((BC).obj C.G))
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hline : moved n (lineConjugate σ X.positive) =
      scaleHom c.val ≫ Y.positive) (s : K) :
    n * rationalConjugate F K C.G σ (X.xpPoint s) * n⁻¹ = Y.xpPoint (c.val * σ s) := by
  unfold moved at hline
  change n * rationalConjugate F K C.G σ (fieldRootPoint X.positive s) * n⁻¹ =
    fieldRootPoint Y.positive (c.val * σ s)
  rw [galois_line C, ← KostantRootMaps.RootLift.fieldRootPoint_conjugateMap,
    hline, fieldRootPoint_scaleHom]

private theorem twist_weight (σ : Gal(K/F)) (n : rationalPoints ((BC).obj C.G))
    {e : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint C.p.toSplitPinning.inclusion n e)
    {a : R} (X : Lines C a) :
    VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion
      (moved n (lineConjugate σ X.positive))
      (movedWeight C σ e a) :=
  (lineConjugate_equivariant σ C.p rfl X.positive_equivariant).conjugateMap hn

private theorem tangent_test {b : R} (Y : Lines C b) (f : Ga K ⟶ (BC).obj C.G)
    (χ : characterLattice C.p.toSplitPinning.torus) (c : Kˣ)
    (hw : VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion f χ)
    (hd : targetMapLinear f K (gaEpsilon K) = c.val • targetMapLinear Y.positive K (gaEpsilon K))
    (hy : targetMapLinear Y.positive K (gaEpsilon K) = C.raw b) :
    χ = C.p.toSplitPinning.rootDatum.root (C.L.index.symm b) ∧ f = scaleHom c.val ≫ Y.positive :=
  line_of_tangent (p := C.p.toSplitPinning) (f := f) (χ := χ) Y hw c hd
    (hy.symm ▸ C.nonzero b)

private theorem line_result (σ : Gal(K/F)) (n : rationalPoints ((BC).obj C.G))
    {e : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (he : IsNormalizingPoint C.p.toSplitPinning.inclusion n e)
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hd : targetMapLinear (moved n (lineConjugate σ X.positive)) K (gaEpsilon K) =
      c.val • targetMapLinear Y.positive K (gaEpsilon K))
    (hy : targetMapLinear Y.positive K (gaEpsilon K) = C.raw b) :
    movedWeight C σ e a =
        C.p.toSplitPinning.rootDatum.root (C.L.index.symm b) ∧
    moved n (lineConjugate σ X.positive) = scaleHom c.val ≫ Y.positive :=
  tangent_test C Y
    (moved n (lineConjugate σ X.positive))
    (movedWeight C σ e a) c
    (twist_weight C σ n he X) hd hy

private theorem conjugated_maps (σ : Gal(K/F)) (n : rationalPoints ((BC).obj C.G))
    {e : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (he : IsNormalizingPoint C.p.toSplitPinning.inclusion n e)
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hd : targetMapLinear (moved n (lineConjugate σ X.positive)) K (gaEpsilon K) =
      c.val • targetMapLinear Y.positive K (gaEpsilon K))
    (hy : targetMapLinear Y.positive K (gaEpsilon K) = C.raw b) :
    (∀ s : K, n * rationalConjugate F K C.G σ (X.xpPoint s) * n⁻¹ = Y.xpPoint (c.val * σ s)) ∧
    (∀ s : K, n * rationalConjugate F K C.G σ (X.xmPoint s) * n⁻¹ = Y.xmPoint (c.val⁻¹ * σ s)) := by
  have h := line_result C σ n he X Y c hd hy
  have hpos := positive_transport C σ n X Y c h.2
  exact ⟨hpos, opposite_transport C σ n he X Y c h.1 hpos⟩

/-- The twisted conjugation and the given derivative determine both root parameters. -/
theorem transport (σ : Gal(K/F)) (z : GeometricLie.Points K C.G)
    (hz : ∀ h, ∃ t, z * (σ • C.point h) * z⁻¹ = C.point t)
    {a b : R} (X : Lines C a) (Y : Lines C b) (c : Kˣ)
    (hx : targetMapLinear X.positive K (gaEpsilon K) = C.raw a)
    (hy : targetMapLinear Y.positive K (gaEpsilon K) = C.raw b)
    (hd : adjoint C.G K z (σ • C.root a) = c.val • C.root b) :
    (∀ s : K, z * (σ • chartEquiv C (X.xpPoint s)) * z⁻¹ = chartEquiv C (Y.xpPoint (c.val * σ s))) ∧
    (∀ s : K, z * (σ • chartEquiv C (X.xmPoint s)) * z⁻¹ = chartEquiv C (Y.xmPoint (c.val⁻¹ * σ s))) := by
  obtain ⟨n, hn⟩ := (TransferFactor.basePoints F K C.G).surjective (C.g⁻¹ * z * (σ • C.g))
  obtain ⟨e, he⟩ := twisted_normalizer C σ z hz n hn
  obtain ⟨hpos, hneg⟩ := conjugated_maps C σ n he X Y c (twisted_derivative C σ z n hn X Y c hx hy hd) hy
  exact ⟨fun s => (chart_conjugate C σ z n hn _).trans (congrArg (chartEquiv C) (hpos s)),
    fun s => (chart_conjugate C σ z n hn _).trans (congrArg (chartEquiv C) (hneg s))⟩

end Langlands.Endoscopy.Weighted.Facet.CoverConstruction
