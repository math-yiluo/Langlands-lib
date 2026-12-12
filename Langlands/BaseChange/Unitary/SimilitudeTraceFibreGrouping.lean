import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeNormParameter

/-! # Grouping the rational trace terms by their stable parameter -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical

namespace Langlands.BaseChange.Unitary

private theorem sum_eq_of_fibres {α β κ : Type} [Fintype α] [Fintype β] [DecidableEq κ]
    (p : α → κ) (q : β → κ) (a : α → ℂ) (b : β → ℂ) (c : ℂ)
    (h : ∀ t, t ∈ Set.range p ∪ Set.range q →
      (∑ j, if q j = t then b j else 0) = c * (∑ i, if p i = t then a i else 0)) :
    (∑ j, b j) = c * (∑ i, a i) := by
  let S := (Finset.univ.image p) ∪ (Finset.univ.image q)
  have hp (i : α) (_ : i ∈ Finset.univ) : p i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ _))
  have hq (j : β) (_ : j ∈ Finset.univ) : q j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ _))
  have hS (t : κ) (ht : t ∈ S) : t ∈ Set.range p ∪ Set.range q := by
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact Or.inr ⟨j, rfl⟩
  calc
    (∑ j, b j) = ∑ t ∈ S, ∑ j, if q j = t then b j else 0 := by
      simp_rw [← Finset.sum_filter]
      exact (Finset.sum_fiberwise_of_maps_to hq b).symm
    _ = ∑ t ∈ S, c * (∑ i, if p i = t then a i else 0) :=
      Finset.sum_congr rfl fun t ht => h t (hS t ht)
    _ = c * (∑ i, a i) := by
      rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_filter]
      rw [Finset.sum_fiberwise_of_maps_to hp a]

section Global

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ₁" => ContinuousMulEquiv.refl X
local notation "θσ" => normOneAut k τ
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)
local notation "RationalParameter" =>
  {g : RationalGroupPoints k G //
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g)}

private theorem baseFibre_refl (g : RationalGroupPoints k G) :
    baseFibre[g, rationalNormOne k G g] :=
  ⟨fun _ => SimilitudeStablyConjugate.refl _, fun _ => SimilitudeStablyConjugate.refl _⟩

private theorem baseFibre_symm {g g' : RationalGroupPoints k G}
    (h : baseFibre[g, rationalNormOne k G g']) :
    baseFibre[g', rationalNormOne k G g] :=
  ⟨fun v => (h.1 v).symm, fun v => (h.2 v).symm⟩

private theorem baseFibre_trans {g g' : RationalGroupPoints k G} {x : X}
    (h : baseFibre[g, rationalNormOne k G g']) (h' : baseFibre[g', x]) :
    baseFibre[g, x] :=
  ⟨fun v => (h.1 v).trans (h'.1 v), fun v => (h.2 v).trans (h'.2 v)⟩

private theorem upperFibre_trans {g g' : RationalGroupPoints k G} {y : Y}
    (h : baseFibre[g, rationalNormOne k G g']) (h' : upperFibre[g', y]) :
    upperFibre[g, y] :=
  ⟨fun v => (h'.1 v).trans ((h.1 v).symm.map j),
    fun v => (h'.2 v).trans ((h.2 v).symm.map j)⟩

private theorem baseFibre_of_same_upper {g g' : RationalGroupPoints k G} {y : Y}
    (h : upperFibre[g, y]) (h' : upperFibre[g', y]) :
    baseFibre[g, rationalNormOne k G g'] :=
  ⟨fun v => (stablyConjugate_weilUnit_iff _ _).mp ((h.1 v).symm.trans (h'.1 v)),
    fun v => (stablyConjugate_weilUnit_iff _ _).mp ((h.2 v).symm.trans (h'.2 v))⟩

private def rationalParameterSetoid : Setoid RationalParameter where
  r g g' := baseFibre[g.val, rationalNormOne k G g'.val]
  iseqv :=
    ⟨fun g => baseFibre_refl D g.val, fun h => baseFibre_symm D h,
      fun h h' => baseFibre_trans D h h'⟩

omit [IsTotallyReal k] in
private theorem exists_rationalNormOne_preimage
    (J : GroupScheme (Spec (CommRingCat.of k))) (x : rationalNormOneSubgroup k J) :
    ∃ g, rationalNormOne k J g = x.val :=
  x.property

set_option maxHeartbeats 4500000 in
/-- Grouping by stable parameters preserves the two finite trace sums. The
factorization identity at a regular parameter gives the ratio of its subtotals. -/
theorem similitudeTracePairIdentity_of_fibreValues
    (hCount : SimilitudeAdelicNormFibreCount D)
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W}
    (t : SimilitudeGlobalFiniteMatch D f φ) (c : SimilitudeGlobalArchimedeanCharts D)
    (hDiag : SimilitudeDiagonalHaarComparison D d d') (hc : SimilitudeArchimedeanMatch D c f φ)
    (hGeom : SimilitudeStableBaseChangeGeometricComparison D)
    (hTrace : SimilitudeGlobalTraceInputs D d d' σ f.global φ.global)
    (hFactor : ∀ g, IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
      ∀ (y : Y) (a b : ℂ), SimilitudePrescribedOrbitalFactorization D t g y a b → b = a / l) :
    SimilitudeTracePairIdentity D d d' σ f.global φ.global := by
  classical
  obtain ⟨_, _, _, _, ⟨r, _, hTrace₁⟩, ⟨r', _, hTraceσ⟩⟩ := hTrace
  obtain ⟨m₁, mσ, hFibre⟩ := hGeom d d' S U W f φ false t c hDiag hc r r'
  unfold SimilitudeTracePairIdentity
  rw [(hTrace₁ m₁).2, (hTraceσ mσ).2]
  choose g₁ hg₁ using fun a => exists_rationalNormOne_preimage G (r.representative a)
  choose y hy using fun a => exists_rationalNormOne_preimage H (r'.representative a)
  have hReg₁ (a) : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G (g₁ a)) :=
    hg₁ a ▸ r.regularPoint a
  have hRegσ (a) : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H (y a)) :=
    hy a ▸ r'.regularPoint a
  choose gσ hReg hNorm hUpper using fun a => hCount.1.1 (y a) (hRegσ a)
  let P := rationalParameterSetoid D
  let p : Fin r.count → Quotient P := fun a => Quotient.mk P ⟨g₁ a, hReg₁ a⟩
  let q : Fin r'.count → Quotient P := fun a => Quotient.mk P ⟨gσ a, hReg a⟩
  apply sum_eq_of_fibres p q
  intro u _
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exists_rep u
  have hp (a) :
      p a = Quotient.mk P ⟨g, hg⟩ ↔ baseFibre[g, (r.representative a : X)] := by
    rw [← hg₁ a]
    exact ⟨fun h => baseFibre_symm D (Quotient.exact h),
      fun h => Quotient.sound (baseFibre_symm D h)⟩
  have hq (a) :
      q a = Quotient.mk P ⟨g, hg⟩ ↔ upperFibre[g, (r'.representative a : Y)] := by
    rw [← hy a]
    exact ⟨fun h => upperFibre_trans D (baseFibre_symm D (Quotient.exact h)) (hUpper a),
      fun h => Quotient.sound (baseFibre_of_same_upper D (hUpper a) h)⟩
  simp_rw [hp, hq]
  obtain ⟨m, ref, a, b, _, _, _, h₁, hσ, hfac, hempty⟩ := hFibre g hg
  refine hσ.2.2.trans (Eq.trans ?_ (congrArg (similitudeTraceComparisonScalar n l * ·) h₁.2.2.symm))
  have hb : b.value = a.value / l := by
    by_cases h : ∃ y : Y, upperFibre[g, y]
    · obtain ⟨z, hz⟩ := h
      exact hFactor g hg z a.value b.value (hfac z hz)
    · obtain ⟨ha, hb⟩ := hempty rfl h
      simp only [ha, hb, zero_div]
  rw [hb]
  simp only [similitudeTraceComparisonScalar, div_eq_mul_inv, mul_inv_rev]
  ring

end Global

end Langlands.BaseChange.Unitary
