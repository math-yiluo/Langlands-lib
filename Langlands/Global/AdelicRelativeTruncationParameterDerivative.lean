import Langlands.Global.AdelicNormOneConstantTermDerivative
import Langlands.Global.ArthurTruncationRelativeFiniteness
import Langlands.Representation.LanglandsClassification.StandardParabolicDatum
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of relative truncation with the cutoff fixed -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

section ConstantTerm

variable {F : Type} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine U.X.left]
  [LocallyOfFiniteType G.X.hom]
  (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]

set_option maxHeartbeats 1700000 in
/-- Differentiate the normalized unipotent average using its compactly
supported fundamental-domain measure. -/
theorem hasDerivAt_subgroupConstantTerm_of_continuousOn [Smooth U.X.hom]
    (hconn : ConnectedSpace U.X.left) (hu : IsUnipotent U)
    {f f' : ℝ → AdelicGroupPoints F G → ℂ} {t₀ r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Metric.ball t₀ r, Continuous (f t))
    (hf' : Continuous (f' t₀))
    (hjoint : ContinuousOn (fun z : ℝ × AdelicGroupPoints F G => f' z.1 z.2)
      (Metric.closedBall t₀ r ×ˢ Set.univ))
    (hinv : ∀ t ∈ Metric.ball t₀ r, IsLeftInvariantUnder F G (rationalImage F j) (f t))
    (hinv' : IsLeftInvariantUnder F G (rationalImage F j) (f' t₀))
    (hder : ∀ t ∈ Metric.ball t₀ r, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (x : AdelicGroupPoints F G) :
    HasDerivAt (fun t => subgroupConstantTerm F j (f t) x) (subgroupConstantTerm F j (f' t₀) x) t₀ := by
  obtain ⟨m, C, hm, hC, hmC, hrep⟩ := exists_unipotentFundamentalMeasure j hconn hu
  let : IsProbabilityMeasure m := hm
  let N := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let Φ (t : ℝ) (u : N) := f t (u.val * x)
  let Φ' (t : ℝ) (u : N) := f' t (u.val * x)
  have hCae : ∀ᵐ u ∂m, u ∈ C := by rw [ae_iff]; exact hmC
  have hcon (t : ℝ) (ht : t ∈ Metric.ball t₀ r) : Continuous (Φ t) :=
    (hf t ht).comp (continuous_subtype_val.mul continuous_const)
  have hcon' : Continuous (Φ' t₀) := hf'.comp (continuous_subtype_val.mul continuous_const)
  have hj : ContinuousOn (Function.uncurry Φ') (Metric.closedBall t₀ r ×ˢ C) :=
    hjoint.comp ((continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).continuousOn)
      (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall _ _).prod hC).exists_bound_of_continuousOn hj
  have ht : t₀ ∈ Metric.ball t₀ r := Metric.mem_ball_self hr
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ Metric.ball t₀ r := Metric.ball_mem_nhds t₀ hr
  have hcalc := hasDerivAt_integral_of_dominated_loc_of_deriv_le («μ» := m) (F := Φ) (F' := Φ')
    (bound := fun _ => B) hnear
    (hnear.mono fun t ht => (hcon t ht).aestronglyMeasurable)
    (integrable_of_continuous_of_ae_mem hC hCae (hcon t₀ ht)) hcon'.aestronglyMeasurable
    (hCae.mono fun u hu t ht => hB (t, u) ⟨Metric.ball_subset_closedBall ht, hu⟩)
    (integrable_const B) (ae_of_all _ fun u t ht => hder t ht (u.val * x))
  have hfvalue : (fun t => ∫ u, Φ t u ∂m) =ᶠ[𝓝 t₀] fun t => subgroupConstantTerm F j (f t) x :=
    hnear.mono fun t ht => (hrep (f t) (hf t ht) (fun q y => hinv t ht _ ⟨q, rfl⟩ y) x).symm
  have hf'value : (∫ u, Φ' t₀ u ∂m) = subgroupConstantTerm F j (f' t₀) x :=
    (hrep (f' t₀) hf' (fun q y => hinv' _ ⟨q, rfl⟩ y) x).symm
  rw [← hf'value]
  exact hcalc.2.congr_of_eventuallyEq hfvalue.symm

end ConstantTerm

namespace ArthurTruncation

open GroupScheme.RealTorusSpace ArthurParabolicSpaces ArthurRelative EisensteinConstantTerm

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Points" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots i ν

omit [IsAffine G.X.left] in
set_option maxHeartbeats 3200000 in
include hν in
/-- With the truncation point and cutoff fixed, the derivative of the
truncated family is the truncation of the derivative family. -/
theorem hasDerivAt_relativeTruncation_of_continuousOn {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (Tp : V T) (x : Points)
    {f f' : ℝ → Points → ℂ} {t₀ r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Metric.ball t₀ r, Continuous (f t)) (hf' : Continuous (f' t₀))
    (hjoint : ContinuousOn (fun z : ℝ × Points => f' z.1 z.2) (Metric.closedBall t₀ r ×ˢ Set.univ))
    (hinv : ∀ (R : Finset Roots), R ⊆ P → ∀ t ∈ Metric.ball t₀ r,
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (R : Set Roots))) (f t))
    (hinv' : ∀ (R : Finset Roots), R ⊆ P →
      IsLeftInvariantUnder F G (rationalImage F (Standard.unipotentHom i ν (R : Set Roots))) (f' t₀))
    (hder : ∀ t ∈ Metric.ball t₀ r, ∀ y, HasDerivAt (fun s => f s y) (f' t y) t) :
    HasDerivAt (fun t => relativeTruncation hG hi D hK hρ P Tp (f t) x)
      (relativeTruncation hG hi D hK hρ P Tp (f' t₀) x) t₀ := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let C (R : Finset Roots) := RelativeCosets (F := F) (i := i) (ν := ν) (R : Set Roots) (P : Set Roots)
  let y (R : Finset Roots) (c : C R) : Points :=
    (((c.out : parabolicRationalSubgroup F (Standard.parabolicHom i ν (P : Set Roots))) :
      rationalSubgroup F G) : Points) * x
  let W (R : Finset Roots) (c : C R) : ℤ :=
    tauHat hG hi ν D (R : Set Roots) (P : Set Roots) (height hi hK hρ (y R c) - Tp)
  have hW (R : Finset Roots) (hRP : R ∈ P.powerset) : (Function.support (W R)).Finite :=
    relative_tauHat_finite hG hi hν D hK hρ (Finset.mem_powerset.mp hRP) hP Tp x
  have hct (R : Finset Roots) (hRP : R ∈ P.powerset) (z : Points) :
      HasDerivAt (fun t => constantTerm F i ν (R : Set Roots) (f t) z)
        (constantTerm F i ν (R : Set Roots) (f' t₀) z) t₀ := by
    have hs : (R : Set Roots) ⊆ Δ := fun _ ha => (mem_simpleFinset hG hi).mp (hP (Finset.mem_powerset.mp hRP ha))
    let hu := (Standard.parabolicStructure i ν hG hi hν _ hs).2.2.1.1
    let : Smooth (Standard.unipotentScheme i ν (R : Set Roots)).X.hom := hu.smooth
    let : IsAffineHom (Standard.unipotentScheme i ν (R : Set Roots)).X.hom :=
      (Standard.isClosedSubgroup_unipotentHom i ν (R : Set Roots)).isAffineHom_source
    let : IsAffine (Standard.unipotentScheme i ν (R : Set Roots)).X.left :=
      isAffine_of_isAffineHom (Standard.unipotentScheme i ν (R : Set Roots)).X.hom
    let : IsClosedImmersion (Standard.unipotentHom i ν (R : Set Roots)).hom.hom.left :=
      Standard.isClosedSubgroup_unipotentHom i ν (R : Set Roots)
    exact hasDerivAt_subgroupConstantTerm_of_continuousOn (Standard.unipotentHom i ν (R : Set Roots))
      hu.connectedSpace hu.isUnipotent hr hf hf' hjoint (hinv R (Finset.mem_powerset.mp hRP))
      (hinv' R (Finset.mem_powerset.mp hRP)) hder z
  have hsum (R : Finset Roots) (hRP : R ∈ P.powerset) (g : Points → ℂ) :
      (∑' c : C R, constantTerm F i ν (R : Set Roots) g (y R c) * (W R c : ℂ)) =
        ∑ c ∈ (hW R hRP).toFinset, constantTerm F i ν (R : Set Roots) g (y R c) * (W R c : ℂ) := by
    apply tsum_eq_sum
    intro c hc
    have hz : W R c = 0 := by
      by_contra ht
      exact hc ((hW R hRP).mem_toFinset.mpr ht)
    rw [hz, Int.cast_zero, mul_zero]
  unfold relativeTruncation
  change HasDerivAt (fun t => ∑ R ∈ P.powerset, (-1 : ℂ) ^ (P.card - R.card) *
      ∑' c : C R, constantTerm F i ν (R : Set Roots) (f t) (y R c) * (W R c : ℂ))
    (∑ R ∈ P.powerset, (-1 : ℂ) ^ (P.card - R.card) *
      ∑' c : C R, constantTerm F i ν (R : Set Roots) (f' t₀) (y R c) * (W R c : ℂ)) t₀
  apply HasDerivAt.fun_sum
  intro R hRP
  simp only [hsum R hRP]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro c _
  exact (hct R hRP (y R c)).mul_const (W R c : ℂ)

/-- On the full group, compact radical averaging and finite cutoff support
commute with differentiation in the input family. -/
def TruncationParameterDerivativeStatement : Prop :=
  have := ‹IsAffine G.X.left›;
    ∀ (Tp : V T) (x : Points) {f f' : ℝ → Points → ℂ} {t₀ r : ℝ}, 0 < r →
    (∀ t ∈ Metric.ball t₀ r, Continuous (f t)) → Continuous (f' t₀) →
    ContinuousOn (fun z : ℝ × Points => f' z.1 z.2) (Metric.closedBall t₀ r ×ˢ Set.univ) →
    (∀ t ∈ Metric.ball t₀ r, IsLeftInvariantUnder F G (rationalSubgroup F G) (f t)) →
    IsLeftInvariantUnder F G (rationalSubgroup F G) (f' t₀) →
    (∀ t ∈ Metric.ball t₀ r, ∀ y, HasDerivAt (fun s => f s y) (f' t y) t) →
    HasDerivAt (fun t => truncation hG hi D hK hρ Tp (f t) x)
      (truncation hG hi D hK hρ Tp (f' t₀) x) t₀

set_option maxHeartbeats 3000000 in
include hν in
theorem hasDerivAt_truncation_of_continuousOn :
    TruncationParameterDerivativeStatement hG hi D hK hρ := by
  intro Tp x f f' t₀ r hr hf hf' hjoint hinv hinv' hder
  let R₀ := simpleFinset ν hG hi
  let C (R : Finset Roots) :=
    ParabolicRationalCosets F (Standard.parabolicHom i ν (R : Set Roots))
  let y (R : Finset Roots) (q : C R) : Points := (q.out : rationalSubgroup F G).val * x
  let W (R : Finset Roots) (q : C R) : ℤ :=
    tauHat hG hi ν D (R : Set Roots) Δ (height hi hK hρ (y R q) - Tp)
  let term (R : Finset Roots) (u : Points → ℂ) :=
    ∑' q : C R, constantTerm F i ν (R : Set Roots) u (y R q) * (W R q : ℂ)
  change HasDerivAt (fun t => ∑ R ∈ R₀.powerset, (-1 : ℂ) ^ (R₀.card - R.card) * term R (f t))
    (∑ R ∈ R₀.powerset, (-1 : ℂ) ^ (R₀.card - R.card) * term R (f' t₀)) t₀
  apply HasDerivAt.fun_sum
  intro R hR
  have hfin : {q : C R | W R q ≠ 0}.Finite :=
    truncationFiniteness F G T i ν hG hi hν D K hK hρ R hR Tp x
  have hterm (u : Points → ℂ) :
      term R u = ∑ q ∈ hfin.toFinset, constantTerm F i ν (R : Set Roots) u (y R q) * (W R q : ℂ) := by
    apply tsum_eq_sum
    intro q hq
    have hw : W R q = 0 := by
      by_contra hn
      exact hq (hfin.mem_toFinset.mpr hn)
    rw [hw, Int.cast_zero, mul_zero]
  have hRs : (R : Set Roots) ⊆ Δ :=
    fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hR ha)
  let hU := (Standard.parabolicStructure i ν hG hi hν _ hRs).2.2.1.1
  let j := Standard.unipotentHom i ν (R : Set Roots)
  let : Smooth (Standard.unipotentScheme i ν (R : Set Roots)).X.hom := hU.smooth
  let : IsClosedImmersion j.hom.hom.left := Standard.isClosedSubgroup_unipotentHom i ν (R : Set Roots)
  let : IsAffineHom (Standard.unipotentScheme i ν (R : Set Roots)).X.hom :=
    (Standard.isClosedSubgroup_unipotentHom i ν (R : Set Roots)).isAffineHom_source
  let : IsAffine (Standard.unipotentScheme i ν (R : Set Roots)).X.left :=
    isAffine_of_isAffineHom (Standard.unipotentScheme i ν (R : Set Roots)).X.hom
  simp only [hterm]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro q _
  exact (hasDerivAt_subgroupConstantTerm_of_continuousOn j hU.connectedSpace hU.isUnipotent
    hr hf hf' hjoint
    (fun t ht a ha => hinv t ht a (rationalImage_le_rationalSubgroup j ha))
    (fun a ha => hinv' a (rationalImage_le_rationalSubgroup j ha)) hder (y R q)).mul_const (W R q : ℂ)

end ArthurTruncation

end Langlands.Global
