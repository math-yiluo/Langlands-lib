import Langlands.Endoscopy.EllipticSL2.AdelicOrbitInterpolation
import Langlands.Endoscopy.EllipticSL2.AdelicTorusInterpolation
import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantRows

/-! # Interpolation for the signed determinant sums of elliptic SL₂ -/

noncomputable section
open scoped CategoryTheory.MonObj QuadraticAlgebra
open Langlands.Global Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

/-- Continuous compact tests, identically zero outside finitely many tori. -/
def FiniteTests (h : TorusFunctions p) : Prop :=
  AdelicTorus.Tests h ∧ {E | h E ≠ 0}.Finite

theorem exists_finiteTests (w : TorusPoints p → ℂ) (hw : (Function.support w).Finite) :
    ∃ h : TorusFunctions p, FiniteTests h ∧ ∀ u : TorusPoints p, SL2.torusValue h u.1 u.2 = w u := by
  classical
  let s := Sigma.fst '' Function.support w
  obtain ⟨h, hc, he⟩ := (AdelicTorus.exists_tests_iff (p := p) (fun E z => w ⟨E,z⟩)).mpr
    (fun E => hw.preimage (f := Sigma.mk E) sigma_mk_injective.injOn)
  let g : TorusFunctions p := fun E => if E ∈ s then h E else 0
  refine ⟨g, ⟨?_, (hw.image Sigma.fst).subset ?_⟩, ?_⟩
  · intro E
    by_cases hE : E ∈ s
    · simpa only [g, ite_eq_left hE] using hc E
    · simp only [g, ite_eq_right hE]
      exact ⟨continuous_const, HasCompactSupport.zero⟩
  · intro E hE
    exact Classical.byContradiction fun hn => hE (ite_eq_right hn)
  · rintro ⟨E,z⟩
    by_cases hE : E ∈ s
    · simpa only [SL2.torusValue, g, ite_eq_left hE] using he E z
    · have hz : w ⟨E,z⟩ = 0 := Classical.byContradiction fun hn => hE ⟨⟨E,z⟩, hn, rfl⟩
      simp only [SL2.torusValue, g, ite_eq_right hE, Pi.zero_apply, hz]

variable (M : OrbitalData T dg) (f : AdelicGroupPoints K (group K) → ℂ)

theorem total_support_finite (hf : HasCompactSupport f) (twist : Bool) :
    (Function.support fun u : TorusPoints p => total M f twist u.1 u.2).Finite := by
  have hs := M.value_support_finite strongIndex regularOrbitFiniteness f hf
  refine ((hs.image Sigma.fst).preimage' (f := T.tr) ?_).subset ?_
  · intro t _
    have hc : Nat.card {u : TorusPoints p // T.tr u = t} ≠ 0 := by rw [T.card t]; norm_num
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hc)
  · rintro ⟨E,z⟩ hu
    by_contra hn
    have hz : ∀ a, M.value f (T.tr ⟨E,z⟩) a = 0 := by
      intro a
      exact Classical.byContradiction fun ha => hn ⟨⟨T.tr ⟨E,z⟩,a⟩, ha, rfl⟩
    apply Function.mem_support.mp hu
    simp [total, hz]

/-- Match all regular rational torus values of a compactly supported test. -/
theorem exists_matching (hf : HasCompactSupport f) :
    ∃ h : TorusFunctions p, FiniteTests h ∧ M.MatchesTori f h := by
  obtain ⟨h, hc, he⟩ := exists_finiteTests _ (total_support_finite M f hf true)
  exact ⟨h, hc, (matchesTori_iff M f h).mpr fun E z => he ⟨E,z⟩⟩

/-- Prescribe one value and match every other regular rational point, including
the inverse point of the same trace. -/
theorem exists_matching_except (hf : HasCompactSupport f) (u : TorusPoints p) (y : ℂ) :
    ∃ h : TorusFunctions p, FiniteTests h ∧ SL2.torusValue h u.1 u.2 = y ∧
      ∀ v : TorusPoints p, v ≠ u → SL2.torusValue h v.1 v.2 = total M f true v.1 v.2 := by
  classical
  let w := fun v : TorusPoints p => if v = u then y else total M f true v.1 v.2
  have hw : (Function.support w).Finite := by
    refine ((total_support_finite M f hf true).insert u).subset ?_
    intro v hv
    by_cases h : v = u
    · exact Or.inl h
    · exact Or.inr (by simpa only [Function.mem_support, w, ite_eq_right h] using hv)
  obtain ⟨h, hc, he⟩ := exists_finiteTests w hw
  exact ⟨h, hc, (he u).trans (ite_eq_left rfl), fun v hv => (he v).trans (ite_eq_right hv)⟩

section Coordinates
variable {d : K} [Fact (¬ IsSquare d)] {A : Type*} (P : Selection d A)

open scoped Classical in
/-- Concentrate the complementary determinant class at the identity. -/
def Selection.unit (x : P.away) : ℂ := if x = 1 then 1 else 0

theorem Selection.outside_unit : P.outside P.unit = 1 := by
  classical
  rw [Selection.outside, tsum_eq_single (1 : P.away)]
  · simp [weight, Selection.unit]
  · intro x hx
    simp [Selection.unit, hx]

end Coordinates

/-- Realize any table on the selected two-class coordinates at a single trace. -/
theorem exists_entries (E : Quadratics K) (z : RegularPoints (p E).d)
    {A : Type*} [Fintype A] (P : Selection (p E).d A) (y : (A → Bool) → ℂ) :
    ∃ g : AdelicGroupPoints K (group K) → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x b, entry M g E z P x b = P.unit x * y b) ∧
      ∀ s, s ≠ T.tr ⟨E,z⟩ → M.value g s = 0 := by
  classical
  let e := (fibre T E z).trans P.assemble.symm
  let w := fun a => P.unit (e a).1 * y (e a).2
  have hw : (Function.support w).Finite := by
    refine (Set.finite_range (fun b => e.symm (1,b))).subset ?_
    intro a ha
    have h : (e a).1 = 1 := by
      by_contra hn
      exact ha (by simp [w, Selection.unit, hn])
    exact ⟨(e a).2, by rw [← h]; exact e.symm_apply_apply a⟩
  obtain ⟨g, hc, hs, he, hz⟩ := AdelicOrbit.exists_trace M _ w hw
  refine ⟨g, hc, hs, ?_, hz⟩
  intro x b
  simp only [entry, he, w, e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
