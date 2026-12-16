import Langlands.Covering.KazhdanPatterson.KPTraceCutReplacement
import Langlands.Covering.KazhdanPatterson.KPReducedWeylFactor
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Covering.KazhdanPatterson.KPIwahoriAuxiliary

/-! # Removing finitely many nonelliptic classes at an auxiliary place -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory QuotientIntegration BaseChange TraceFormula HarmonicAnalysis JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
open private triangularDiagonalUnit weylDiscriminant_eq_diagonal_of_upperTriangular from
  Langlands.BaseChange.WeylDiscriminantRegularity
open private projection_central_scalar from Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits

/-- Regularity detected over a splitting field by the adjoint discriminant. -/
theorem kpRegular_of_discriminant {F : Type} [Field F] {r : ℕ} {x : GeneralLinear r F}
    (h : weylDiscriminant x ≠ 0) : IsRegularSemisimple x := by
  let φ := algebraMap F (AlgebraicClosure F)
  let g := Matrix.GeneralLinearGroup.map φ x
  obtain ⟨u,hu⟩ := exists_upper_conj g
  have hd : weylDiscriminant (u⁻¹ * g * u) ≠ 0 := by
    have hc := weylDiscriminant_conj u⁻¹ g
    rw [inv_inv] at hc
    rw [hc, show weylDiscriminant g = _ from (map_weylDiscriminant φ x).symm]
    exact (map_ne_zero_iff φ φ.injective).mpr h
  let d := triangularDiagonalUnit _ hu
  rw [weylDiscriminant_eq_diagonal_of_upperTriangular _ hu, weylDiscriminant_diagonalUnits] at hd
  have hi : Function.Injective d := by
    intro i j hij
    by_contra hne
    apply hd
    apply Finset.prod_eq_zero (i := (i,j)) (by simp [hne])
    change 1 - (d i : AlgebraicClosure F) / (d j : AlgebraicClosure F) = 0
    rw [hij, div_self (d j).ne_zero, sub_self]
  have hr : IsRegularSemisimple g := by
    rw [← isRegularSemisimple_conj_iff u]
    change (u⁻¹ * g * u).val.charpoly.Separable
    rw [Matrix.charpoly_of_isUpperTriangular _ hu, Polynomial.separable_prod_X_sub_C_iff]
    exact fun _ _ he => hi (Units.ext he)
  change (x.val.map φ).charpoly.Separable at hr
  rwa [Matrix.charpoly_map, Polynomial.separable_map] at hr

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

/-- A clopen union of nonelliptic regular conjugacy classes, stable under scalars. -/
structure Removal (U : Set p.Lin) : Prop where
  clopen : IsClopen U
  regular : ∀ x ∈ U, IsRegularSemisimple x ∧ ¬ IsRegularElliptic x
  conj : ∀ a x : p.Lin, a⁻¹ * x * a ∈ U ↔ x ∈ U
  central : ∀ (z : p.Fˣ) (x : p.Lin), scalar z * x ∈ U ↔ x ∈ U

private theorem exists_removal (T : Set p.F) (hT : T.Finite) :
    ∃ U : Set p.Lin, p.Removal U ∧ ∀ x : p.Lin, IsRegularSemisimple x →
      weylDiscriminant x ∈ T → x ∉ U → IsRegularElliptic x := by
  have := LocalFieldTopology.totallyDisconnectedSpace p.F
  obtain ⟨B,hB,hTB,hB0⟩ := SchwartzBruhat.exists_isClopen_between
    (hT.sdiff (t := {(0 : p.F)})).isCompact isClosed_singleton.isOpen_compl (Set.sdiff_subset_compl _ _)
  let A : Set p.Lin := weylDiscriminant ⁻¹' B
  let U := A ∩ {x | ¬ IsRegularElliptic x}
  have hA : IsClopen A := hB.preimage continuous_weylDiscriminant
  have hr (x) (hx : x ∈ A) : IsRegularSemisimple x := kpRegular_of_discriminant (hB0 hx)
  have hu : IsClopen U := by
    constructor
    · exact hA.isClosed.inter (isOpen_regularElliptic p.F _).isClosed_compl
    · have eq : U = A ∩ {x : p.Lin | IsRegularSemisimple x ∧ ¬ IsRegularElliptic x} := by
        ext x; exact ⟨fun h => ⟨h.1,hr x h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
      rw [eq]
      exact hA.isOpen.inter (isOpen_setOf_isRegularSemisimple_and_not_isRegularElliptic _)
  refine ⟨U, ⟨hu,fun x hx => ⟨hr x hx.1,hx.2⟩,?_,?_⟩,?_⟩
  · intro a x
    have he := weylDiscriminant_conj a⁻¹ x
    rw [inv_inv] at he
    simp only [U,A,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,he,BaseChange.isRegularElliptic_conj_iff]
  · intro z x
    simp only [U,A,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,weylDiscriminant_scalar_mul,
      kpTrace_elliptic_scalar_iff]
  · intro x hx hxt hxU
    by_contra he
    have hd := det_ordinaryWeylDifferential x hx
    exact hxU ⟨hTB ⟨hxt,show weylDiscriminant x ≠ 0 from hd.2 ▸ hd.1.ne_zero⟩,he⟩

private def restrictTo {X : Type} [TopologicalSpace X] {U : Set X} (h : IsClopen U)
    (f : SchwartzBruhat X) : SchwartzBruhat X :=
  cutOff f h.isOpen h.isClosed.isOpen_compl disjoint_compl_right (by simp)

private theorem restrictTo_apply {X : Type} [TopologicalSpace X] {U : Set X} (h : IsClopen U)
    (f : SchwartzBruhat X) (x : X) : restrictTo h f x = if x ∈ U then f x else 0 := by
  simp only [restrictTo, coe_cutOff, Set.indicator]

variable {p} {U : Set p.Lin} (h : p.Removal U) (x : p.Test)

/-- Cut the linear factor at powers and the genuine factor at projections. -/
def Removal.cut (h : p.Removal U) (x : p.Test) : p.Test :=
  (restrictTo (h.clopen.compl.preimage (continuous_pow n)) x.1,
   restrictTo (h.clopen.compl.preimage p.D.continuous_projection) x.2)

theorem Removal.linear_apply (g : p.Lin) : (h.cut x).1 g = if g ^ n ∈ U then 0 else x.1 g := by
  simp only [Removal.cut, restrictTo_apply, Set.mem_preimage, Set.mem_compl_iff, ite_not]

theorem Removal.cover_apply (y : p.E) : (h.cut x).2 y = if projection p.G y ∈ U then 0 else x.2 y := by
  simp only [Removal.cut, restrictTo_apply, Set.mem_preimage, Set.mem_compl_iff, ite_not]

private theorem conj_pow_mem (a g : p.Lin) (h : p.Removal U) :
    (a⁻¹ * g * a) ^ n ∈ U ↔ g ^ n ∈ U := by
  have he : (a⁻¹ * g * a) ^ n = a⁻¹ * g ^ n * a := by
    simpa only [inv_inv] using (conj_pow (a := a⁻¹) (b := g) (i := n))
  rw [he, h.conj]

private theorem vanishing_mul {y : p.Test} (b : p.Lin → ℂ)
    (hb : ∀ a g, b (a⁻¹ * g * a) = b g)
    (hl : ∀ g : p.Lin, y.1 g = b (g ^ n) * x.1 g)
    (hc : ∀ g : p.E, y.2 g = b (projection p.G g) * x.2 g)
    (hv : HasVanishingNonEllipticOrbitalIntegrals x.1)
    (hw : HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2) :
    HasVanishingNonEllipticOrbitalIntegrals y.1 ∧
      HasVanishingNonEllipticCoverOrbitalIntegrals p.G y.2 := by
  constructor
  · intro g hr he ν hν ht
    have eq : twistedOrbitFunction (MonoidHom.id p.Lin) g y.1 = fun q =>
        b (g ^ n) * twistedOrbitFunction (MonoidHom.id p.Lin) g x.1 q := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        have e : (a⁻¹ * g * a) ^ n = a⁻¹ * g ^ n * a := by
          simpa only [inv_inv] using (conj_pow (a := a⁻¹) (b := g) (i := n))
        rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply, hl, e, hb]
    rw [orbitalIntegral, twistedOrbitalIntegral, eq, integral_const_mul]
    exact mul_eq_zero_of_right _ (hv g hr he ν hν ht)
  · intro g hr he hg ν hν ht
    have eq (a : p.E) : y.2 (a⁻¹ * g * a) = b (projection p.G g) * x.2 (a⁻¹ * g * a) := by
      rw [hc, map_mul, map_mul, map_inv, hb]
    simp only [coverOrbitalIntegral, eq, integral_const_mul]
    exact mul_eq_zero_of_right _ (hw g hr he hg ν hν ht)

include h in
theorem Removal.vanishing (hv : HasVanishingNonEllipticOrbitalIntegrals x.1)
    (hw : HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2) :
    HasVanishingNonEllipticOrbitalIntegrals (h.cut x).1 ∧
      HasVanishingNonEllipticCoverOrbitalIntegrals p.G (h.cut x).2 := by
  refine vanishing_mul x (fun g => if g ∈ U then 0 else 1) ?_ ?_ ?_ hv hw
  · intro a g; simp only [h.conj]
  · intro g; rw [h.linear_apply]; split <;> simp
  · intro g; rw [h.cover_apply]; split <;> simp

private theorem vanishing_sub (hv : HasVanishingNonEllipticOrbitalIntegrals x.1)
    (hw : HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2) :
    HasVanishingNonEllipticOrbitalIntegrals (x.1 - (h.cut x).1 : SchwartzBruhat p.Lin) ∧
      HasVanishingNonEllipticCoverOrbitalIntegrals p.G (x.2 - (h.cut x).2 : SchwartzBruhat p.E) := by
  refine vanishing_mul x (y := x - h.cut x) (fun g => if g ∈ U then 1 else 0) ?_ ?_ ?_ hv hw
  · intro a g; simp only [h.conj]
  · intro g; change x.1 g - (h.cut x).1 g = _; rw [h.linear_apply]; split <;> simp
  · intro g; change x.2 g - (h.cut x).2 g = _; rw [h.cover_apply]; split <;> simp

variable (hv : HasVanishingNonEllipticOrbitalIntegrals x.1)
    (hw : HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2)

include hv hw in
theorem Removal.linear_trace (μ : Measure p.Lin) [μ.IsHaarMeasure] (W : Type*)
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ p.Lin W) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) : Character.distribution μ π hπ (h.cut x).1 =
      Character.distribution μ π hπ x.1 := by
  let f := x.1 - (h.cut x).1
  have hs (g) (hg : f g ≠ 0) : g ^ n ∈ U := by
    by_contra hu
    apply hg
    change x.1 g - (h.cut x).1 g = 0
    rw [h.linear_apply, ite_eq_right hu, sub_self]
  have hr (g) (hg : ¬ IsRegularSemisimple g) : f g = 0 := by
    by_contra hn
    exact hg (kpRegular_of_regular_pow (h.regular _ (hs g hn)).1)
  have zero : kpTraceEllipticCut id continuous_id f hr = 0 := by
    ext g
    rw [kpTraceEllipticCut_apply, id_eq]
    split
    · next he =>
        change f g = 0
        by_contra hn
        obtain ⟨hrg,hne⟩ := h.regular _ (hs g hn)
        exact hne (kpTrace_elliptic_power he hrg)
    · rfl
  have e := kpTrace_linear_character_ellipticCut μ f hr (vanishing_sub h x hv hw).1 W π hπ hi
  dsimp only [f] at e zero
  rw [zero, map_zero, map_sub] at e
  exact (sub_eq_zero.mp e.symm).symm

include hv hw in
theorem Removal.cover_trace (ν : Measure p.E) [ν.IsHaarMeasure] (W : Type*)
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ p.E W) (hπ : IsAdmissible π)
    (hε : ∀ a v, π (NormalizedTwoCocycle.Extension.inl p.G a) v = (p.ε.val a : ℂ) • v) :
    Character.distribution ν π hπ (h.cut x).2 = Character.distribution ν π hπ x.2 := by
  let f := x.2 - (h.cut x).2
  have hs (g) (hg : f g ≠ 0) : projection p.G g ∈ U := by
    by_contra hu
    apply hg
    change x.2 g - (h.cut x).2 g = 0
    rw [h.cover_apply, ite_eq_right hu, sub_self]
  have hr (g) (hg : ¬ IsRegularSemisimple (projection p.G g)) : f g = 0 := by
    by_contra hn
    exact hg (h.regular _ (hs g hn)).1
  have zero : kpTraceEllipticCut (projection p.G) p.D.continuous_projection f hr = 0 := by
    ext g
    rw [kpTraceEllipticCut_apply]
    split
    · next he =>
        change f g = 0
        by_contra hn
        exact (h.regular _ (hs g hn)).2 he
    · rfl
  have e := kpTrace_cover_character_ellipticCut p.G p.D (Nat.succ_pos r) p.hn p.ε ν f hr
    (vanishing_sub h x hv hw).2 W π hπ hε
  dsimp only [f] at e zero
  rw [zero, map_zero, map_sub] at e
  exact (sub_eq_zero.mp e.symm).symm

set_option maxHeartbeats 800000 in
theorem Removal.matching (μ : Measure p.Fˣ) (ν : Measure (Subgroup.center p.E))
    (ω : p.Fˣ →* ℂˣ) (hm : AreKPCentralAverageMatching p.hn p.K p.H c p.ε μ ν ω x.1 x.2) :
    AreKPCentralAverageMatching p.hn p.K p.H c p.ε μ ν ω (h.cut x).1 (h.cut x).2 := by
  intro η hε hη g hg m hreg ht
  let b : ℂ := if g ^ n ∈ U then 0 else 1
  let y := kpTwistedStarMap p.hn p.K p.H c g
  have hlin : twistedOrbitFunction (MonoidHom.id p.Lin) g (glCentralAverage μ ω (h.cut x).1) =
      fun z => b * twistedOrbitFunction (MonoidHom.id p.Lin) g (glCentralAverage μ ω x.1) z := by
    funext z
    induction z using Quotient.inductionOn with
    | h a =>
      rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply,
        glCentralAverage, glCentralAverage, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hc : Commute (scalar z) (a⁻¹ * g * a) := Matrix.GeneralLinearGroup.scalar_commute _ _
      rw [h.linear_apply, hc.mul_pow, ← map_pow, h.central, conj_pow_mem a g h]
      by_cases hu : g ^ n ∈ U <;> simp [b, hu]
  have hcov (a : p.E) : centerAverage ν η (h.cut x).2 (a⁻¹ * y * a) =
      b * centerAverage ν η x.2 (a⁻¹ * y * a) := by
    rw [centerAverage, centerAverage, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    obtain ⟨t, htz⟩ := projection_central_scalar p.K p.H c z
    rw [h.cover_apply, map_mul, ← htz, h.central, map_mul, map_mul, map_inv, h.conj,
      show projection p.G y = g ^ n from projection_kpTwistedStarMap p.hn p.K p.H c g]
    by_cases hu : g ^ n ∈ U <;> simp [b, hu]
  have e := hm η hε hη g hg m hreg ht
  change _ * coverOrbitalIntegral p.G g y m _ = _ * orbitalIntegral g m _
  change _ * coverOrbitalIntegral p.G g y m _ = _ * orbitalIntegral g m _ at e
  simp only [orbitalIntegral, twistedOrbitalIntegral, coverOrbitalIntegral, hlin, hcov,
    integral_const_mul] at e ⊢
  rw [mul_left_comm _ b, mul_left_comm _ b, e]

/-- A finite set of discriminants can be treated simultaneously, before choosing
any of the tests, central measures or representations. -/
def FiniteCutStatement : Prop :=
  ∀ (r n : ℕ) [NeZero n] (c : ℤ) (p : KPTracePlace r n c) (T : Set p.F), T.Finite →
    ∃ (U : Set p.Lin) (h : p.Removal U),
      (∀ g : p.Lin, IsRegularSemisimple g → weylDiscriminant g ∈ T → g ∉ U →
        IsRegularElliptic g) ∧
      ∀ x : p.Test, HasVanishingNonEllipticOrbitalIntegrals x.1 →
        HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2 →
        HasVanishingNonEllipticOrbitalIntegrals (h.cut x).1 ∧
        HasVanishingNonEllipticCoverOrbitalIntegrals p.G (h.cut x).2 ∧
        (∀ (μ : Measure p.Lin) [μ.IsHaarMeasure] (W : Type) [AddCommGroup W] [Module ℂ W]
          (π : Representation ℂ p.Lin W) (hπ : IsAdmissible π), π.IsIrreducible →
          Character.distribution μ π hπ (h.cut x).1 = Character.distribution μ π hπ x.1) ∧
        (∀ a : p.Term, p.cover a (h.cut x) = p.cover a x) ∧
        ∀ (μ : Measure p.Fˣ) (ν : Measure (Subgroup.center p.E)) (ω : p.Fˣ →* ℂˣ),
          AreKPCentralAverageMatching p.hn p.K p.H c p.ε μ ν ω x.1 x.2 →
          AreKPCentralAverageMatching p.hn p.K p.H c p.ε μ ν ω (h.cut x).1 (h.cut x).2

theorem finiteCut : FiniteCutStatement := by
  intro r n _ c p T hT
  obtain ⟨U,h,hU⟩ := exists_removal p T hT
  refine ⟨U,h,hU,?_⟩
  intro x hv hw
  obtain ⟨hl,hc⟩ := h.vanishing x hv hw
  exact ⟨hl,hc,h.linear_trace x hv hw, fun a =>
    h.cover_trace x hv hw p.ν _ a.L.obj.representation a.ha a.L.property, h.matching x⟩

end KPTracePlace
end Langlands.KazhdanPatterson
