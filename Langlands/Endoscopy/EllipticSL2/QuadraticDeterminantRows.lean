import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantMatching
import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantOrbits

/-! # Adelic determinant totals and mixed regular transfer rows -/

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

def point {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)} (v : Row d W) :
    RegularPoints d := ⟨v.val, v.property.1⟩

/-- The signed sum over the complementary determinant classes. -/
def Selection.outside {d : K} [Fact (¬ IsSquare d)] {A : Type*} (P : Selection d A)
    (c : P.away → ℂ) : ℂ := ∑' x : P.away, weight true x.val * c x

variable (M : OrbitalData T dg) (f : AdelicGroupPoints K (group K) → ℂ) (h : TorusFunctions p)
  (E : Quadratics K) {I : Type*} [Fintype I] (r : I ↪ RealPlace K)
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [∀ w : S, Fact (¬ IsSquare (FiniteSheets.radicand w.val (p E).d))]
  [∀ i, Fact (¬ IsSquare (radicands r (p E).d i))]
  {N : Mixed.Choices (p E).d S} (O : Mixed.Quotients N)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r (p E).d i))]
  («μ» : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r (p E).d i)))
  (v : Row (p E).d W)

omit [MeasurableSpace (SL(2, ℝ))] in
private theorem scale_sum {X : Type*} {J : X → Type*} [∀ x, Fintype (J x)]
    (m : ℂ) (w : X → ℂ) (c f g : ∀ x, J x → ℂ) (h : ∀ x j, g x j = m * f x j) :
    m * (∑' x, w x * ∑ j, c x j * f x j) = ∑' x, w x * ∑ j, c x j * g x j := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (w x * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, mul_left_comm]

set_option maxHeartbeats 850000 in
theorem total_groupRows (hf : HasCompactSupport f)
    {J : (places r O).away → Type*} [∀ x, Fintype (J x)]
    (c : ∀ x, J x → ℂ) (y : ∀ x, J x → Mixed.Source I S)
    (hw : ∀ x b, entry M f E (point v) (places r O) x b =
      ∑ j, c x j * ∏ i, orbits r O «μ» dt (y x j) v i (b i)) :
    (multiplier r a t N v : ℂ) * total M f true E (point v) =
      ∑' x : (places r O).away, weight true x.val *
        ∑ j, c x j * Mixed.groupRows r N a t «μ» dt W (y x j) v := by
  refine (congrArg ((multiplier r a t N v : ℂ) * ·)
    (total_expansion M f E (point v) (places r O) hf true c
      (fun x j => orbits r O «μ» dt (y x j) v) hw)).trans ?_
  exact scale_sum (multiplier r a t N v) (fun x : (places r O).away => weight true x.val) c
    (fun x j => ∏ i, pair true (orbits r O «μ» dt (y x j) v i))
    (fun x j => Mixed.groupRows r N a t «μ» dt W (y x j) v)
    (fun x j => groupRows_eq r O a t «μ» dt (y x j) v)

variable (l : Mixed.Source I S →₀ ℂ) (q : Mixed.Target r (p E).d S →₀ ℂ)
  (c : (places r O).away → ℂ)

/-- The local sum at a specified tuple of rational orbits, before taking differences. -/
def localEntry (b : I ⊕ S → Bool) : ℂ :=
  Finsupp.linearCombination ℂ (fun y : Mixed.Source I S =>
    ∏ i, orbits r O «μ» dt y v i (b i)) l

theorem total_linearCombination (hf : HasCompactSupport f)
    (hw : ∀ x b, entry M f E (point v) (places r O) x b =
      c x * localEntry E r O «μ» dt v l b) :
    (multiplier r a t N v : ℂ) * total M f true E (point v) =
      (places r O).outside c *
        Finsupp.linearCombination ℂ (Mixed.groupRows r N a t «μ» dt W) l v := by
  rw [total_groupRows M f E r O a t «μ» dt v hf (J := fun _ => ↥l.support)
    (fun x j => c x * l j) (fun _ j => j.val) (by
      intro x b
      rw [hw]
      simp only [localEntry, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
      rw [← Finset.sum_coe_sort l.support])]
  rw [Selection.outside, ← tsum_mul_right]
  apply tsum_congr
  intro x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_coe_sort l.support]

/-- The same complementary coefficients in the orbital and torus factorizations.
They may vary with the rational point. -/
def Factors (W : Set (Coordinates S)) (c : Row (p E).d W → (places r O).away → ℂ) : Prop :=
  (∀ v x b, entry M f E (point v) (places r O) x b =
    c v x * localEntry E r O «μ» dt v l b) ∧
  ∀ v, (multiplier r a t N v : ℂ) * SL2.torusValue h E (point v) =
    (places r O).outside (c v) * Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v

variable {M f h E r O a t «μ» dt l q}
  {C : Row (p E).d W → (places r O).away → ℂ}
  (H : Factors M f h E r O a t «μ» dt l q W C)
include H

theorem Factors.eq_iff (hf : HasCompactSupport f) :
    SL2.torusValue h E (point v) = total M f true E (point v) ↔
      (places r O).outside (C v) = 0 ∨
      Finsupp.linearCombination ℂ (Mixed.groupRows r N a t «μ» dt W) l v =
        Finsupp.linearCombination ℂ (Mixed.rows r (p E).d W) q v := by
  rw [← mul_right_inj' (multiplier r a t N v).ne_zero, H.2 v,
    total_linearCombination M f E r O a t «μ» dt v l (C v) hf (H.1 v), eq_comm]
  exact mul_eq_mul_left_iff.trans or_comm

theorem Factors.matches_of_agreement (hf : HasCompactSupport f)
    (hlq : Mixed.RegularAgreement r N a t «μ» dt W l q) :
    ∀ v : Row (p E).d W, SL2.torusValue h E (point v) = total M f true E (point v) :=
  fun v => (H.eq_iff v hf).2 (Or.inr (congrFun hlq v))

theorem Factors.matches_iff (hf : HasCompactSupport f)
    (hc : ∀ v, (places r O).outside (C v) ≠ 0) :
    (∀ v : Row (p E).d W, SL2.torusValue h E (point v) = total M f true E (point v)) ↔
      Mixed.RegularAgreement r N a t «μ» dt W l q :=
  ⟨fun hm => funext fun v => ((H.eq_iff v hf).1 (hm v)).resolve_left (hc v),
    H.matches_of_agreement hf⟩

theorem Factors.matches_iff_value [Nonempty I] [BorelSpace (SL(2, ℝ))]
    [∀ i, («μ» i).IsHaarMeasure] (hW : IsOpen W) (hf : HasCompactSupport f)
    (hc : ∀ v, (places r O).outside (C v) ≠ 0) :
    (∀ v : Row (p E).d W, SL2.torusValue h E (point v) = total M f true E (point v)) ↔
      ∀ (w : LocalRow (p E).d W) (z : Points (radicands r (p E).d)),
        Mixed.value r (l.mapDomain (Mixed.transferPair r N a t «μ» dt)) w.val z =
          Mixed.value r q w.val z :=
  (H.matches_iff hf hc).trans (Mixed.regularAgreement_iff_value r N a t «μ» dt hW l q)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
