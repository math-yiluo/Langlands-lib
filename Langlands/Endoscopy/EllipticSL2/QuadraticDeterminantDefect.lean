import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantIsolation
import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantCoefficients
import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantConorm

/-! # Testing mixed transfer by the scalar elliptic expansion -/

noncomputable section
open scoped CategoryTheory.MonObj MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
open Cone
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

set_option maxHeartbeats 800000

section Scalar
variable (M : OrbitalData T dg) (V : TorusVolumes p)
  (f : AdelicGroupPoints K (group K) → ℂ) (h : TorusFunctions p)

/-- Error in the regular elliptic expansion for a proposed transfer. -/
def defect : ℂ :=
  M.elliptic f V - ((∑' t, traceVolume T V t / 2 * M.stable f t) +
    ∑' u, traceVolume T V (T.tr u) / 4 * restriction h u)

private theorem summable_torus (hh : FiniteTests h) :
    Summable (fun u => traceVolume T V (T.tr u) / 4 * restriction h u) := by
  apply summable_of_hasFiniteSupport
  refine (restriction_finite h hh).subset fun u hu => ?_
  exact fun hz => hu (mul_eq_zero_of_right _ hz)

theorem defect_eq (hc : Continuous f) (hf : HasCompactSupport f) (hh : FiniteTests h) :
    defect M V f h = ∑' u, traceVolume T V (T.tr u) / 4 *
      (signed M f (T.tr u) - restriction h u) := by
  obtain ⟨g, hg, hm⟩ := exists_matching M f hf
  rw [defect, expands_standard M V f hc hf g hg hm, add_sub_add_left_eq_sub]
  simp only [Function.comp_apply]
  rw [← (summable_torus V g hg).tsum_sub (summable_torus V h hh)]
  apply tsum_congr
  intro u
  rw [(matchesTori_iff_signed M f g).mp hm, Function.comp_apply, mul_sub]

theorem defect_single (hc : Continuous f) (hf : HasCompactSupport f) (hh : FiniteTests h)
    (u : TorusPoints p) (he : ∀ v : TorusPoints p, v ≠ u →
      SL2.torusValue h v.1 v.2 = total M f true v.1 v.2) :
    defect M V f h = ((V u.1).covolume : ℂ) / 4 *
      (total M f true u.1 u.2 - restriction h u) := by
  rw [defect_eq M V f h hc hf hh, tsum_eq_single u]
  · rw [total_true, ← traceVolume_tr T V u.1 u.2]
  · intro v hv
    rw [restriction, he v hv, total_true, sub_self, mul_zero]

end Scalar

variable (M : OrbitalData T dg) (E : Quadratics K) {I : Type*} [Fintype I]
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val (p E).d))]
  [∀ i, Fact (¬ IsSquare (radicands r (p E).d i))]
  {N : Mixed.Choices (p E).d S} (O : Mixed.Quotients N)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r (p E).d i))]
  («μ» : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r (p E).d i)))
section Point
variable {M E r O a t «μ» dt} {v : Row (p E).d W} {l : Mixed.Source I S →₀ ℂ}
  {q : Mixed.Target r (p E).d S →₀ ℂ} (D : Probe M E r O a t «μ» dt v l q)

variable {D} (h : D.Isolated) (V : TorusVolumes p)
include h

/-- Undo the nonzero local leading factors to read the discrepancy in the row. -/
theorem Probe.Isolated.scaled_defect :
    (multiplier r a t N v : ℂ) * defect M V D.f D.h = ((V E).covolume : ℂ) / 4 *
      (Finsupp.linearCombination ℂ (Mixed.groupRows r N a t «μ» dt W) l v -
       Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v) := by
  rw [defect_single M V D.f D.h h.continuous D.compact h.finite ⟨E,point v⟩ h.elsewhere,
    mul_left_comm, mul_sub]
  simp only [restriction, D.torus,
    total_linearCombination M D.f E r O a t «μ» dt v l D.c D.compact D.entries, h.unit,
    Selection.outside_unit, one_mul]

theorem Probe.Isolated.defect_eq_zero_iff : defect M V D.f D.h = 0 ↔ D.Matches := by
  have hn : ((V E).covolume : ℂ) / 4 ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr
      ((adelicVolume K _ (isConnectedReductive_torus (p := p) E)).2.1 (V E)).2.ne') (by norm_num)
  rw [← mul_right_inj' (multiplier r a t N v).ne_zero, mul_zero, h.scaled_defect V,
    mul_eq_zero, or_iff_right hn, sub_eq_zero, D.matches_iff]

/-- The inverse point supplies an independent comparison of the same two values. -/
theorem Probe.Isolated.invariant_iff_matches : Invariant D.h ↔ D.Matches := by
  rw [invariant_iff D.h T]
  constructor
  · intro hi
    obtain ⟨w, -, hn, he⟩ := T.fibre E (point v)
    have hw := (he ⟨E,w⟩).mpr (Or.inr rfl)
    have hne : (⟨E,w⟩ : TorusPoints p) ≠ ⟨E,point v⟩ := by
      intro heq
      exact hn (by cases heq; rfl)
    have hu := h.elsewhere ⟨E,w⟩ hne
    rw [total_true M D.f E w, hw] at hu
    rw [Probe.Matches, total_true]
    exact (hi _ _ hw).symm.trans hu
  · intro hm u u' hu
    rw [(matchesTori_iff_signed M D.f D.h).mp (h.matchesTori_iff.mpr hm),
      Function.comp_apply, Function.comp_apply, hu]

end Point

variable {X : Type*} {m n : ℕ}
  (P : X → Mixed.Source I S →₀ ℂ) (Q : X → Mixed.Target r (p E).d S →₀ ℂ)
  (U : Fin m → X) (V : Fin n → Row (p E).d W)

variable {M E r O a t «μ» dt P Q U V}
  (G : Grid E r (N := N) a t «μ» dt P Q U V)
  {D : Probes M E r O a t «μ» dt P Q U V} (h : ∀ i j, (D i j).Isolated)
include G h

theorem Grid.defect_iff_values [Nonempty I] [BorelSpace (SL(2, ℝ))]
    [∀ i, («μ» i).IsHaarMeasure] (hW : IsOpen W) (C : TorusVolumes p) :
    (∀ i j, defect M C (D i j).f (D i j).h = 0) ↔
      ∀ (x : X) (w : LocalRow (p E).d W) (z : Points (radicands r (p E).d)),
        Mixed.value r ((P x).mapDomain (Mixed.transferPair r N a t «μ» dt)) w.val z =
          Mixed.value r (Q x) w.val z :=
  (forall_congr' fun i => forall_congr' fun j => (h i j).defect_eq_zero_iff C).trans
    (G.values_iff D hW).symm

theorem Grid.invariant_iff_agreement :
    (∀ i j, Invariant (D i j).h) ↔ ∀ x, Mixed.RegularAgreement r N a t «μ» dt W (P x) (Q x) :=
  (forall_congr' fun i => forall_congr' fun j => (h i j).invariant_iff_matches).trans
    (G.agreement_iff D).symm

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {k : ℕ} {U : Fin k → positiveTwistedCentre τ}

namespace Determinant
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2
open scoped CategoryTheory.MonObj

variable {p : ∀ E : Quadratics K, Presentation E} {T : TraceIndex p}
  {dg : AdelicVolume K (SL2.group K)} {M : SL2.OrbitalData T dg} {E : Quadratics K}
  {r : I ↪ RealPlace K} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r (p E).d i))]
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val (p E).d))]
  {z : J → Points (radicands r (p E).d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J)
  {N : Mixed.Choices (p E).d S} {O : Mixed.Quotients N}
  {a t : I → ℝˣ} [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r (p E).d i))]
  {«μ» : I → Measure (SL(2, ℝ))} [∀ i, («μ» i).IsHaarMeasure]
  {dt : ∀ i, Measure (Torus (radicands r (p E).d i))}
  {P : positiveTwistedCentre τ → Mixed.Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → Mixed.Target r (p E).d S →₀ ℂ}
  {n : ℕ} {V : Fin n → Row (p E).d W}
  (hW : IsOpen W) (hs : Grid E r (N := N) a t «μ» dt P Q U V)
  {Y : Probes M E r O a t «μ» dt P Q U V} (hy : ∀ i j, (Y i j).Isolated)
  (he : ∀ i j, ∃ C : TorusVolumes p, defect M C (Y i j).f (Y i j).h = 0)
  (hc : ∀ s : Finset (positiveTwistedCentre τ), s.card ≤ k + 1 →
    Mixed.ConormsOn r hz A π N a t «μ» dt W m f g P Q s)

include hW hs hy he hc

/-- Scalar comparisons may use different volume families. The conorm comparisons
use one fixed pair of tests on every subset of at most `k + 1` translates. -/
theorem Grid.matchesTranslates_of_defect : MatchesTranslates m f g := by
  let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  have h := (hs.1.conorms_iff_finite r hz A π N a t «μ» dt).mpr hc
  refine Mixed.Conorms.matchesTranslates r hz A π N a t «μ» dt hW h ((hs.agreement_iff Y).mpr ?_)
  intro i j
  obtain ⟨C, hC⟩ := he i j
  exact ((hy i j).defect_eq_zero_iff C).mp hC

end Determinant
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
