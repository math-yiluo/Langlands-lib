import Langlands.Endoscopy.Weighted.FacetAlcoveDecomposition
import Langlands.Endoscopy.Weighted.FacetAlcoveClosure
import Langlands.Endoscopy.Weighted.FacetHeckeFiltration
import Langlands.Endoscopy.Weighted.FacetHeckeLiftHeight

/-! # A lift and the residual Bruhat factors of a graded translation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart

variable {C : Chart R P} {m h a b : rationalPoints C.G}

/-- Removing the outer point fixers preserves both the target bounds and the height. -/
theorem CarriesBounds.remove_fixers (hm : C.CarriesBounds v v' m)
    (ha : a ∈ C.fixer v') (hb : b ∈ C.fixer v) (heq : m = a * h * b) :
    C.CarriesBounds v v' h ∧ valuationHeight C.G h = valuationHeight C.G m := by
  have ha' : C.Fixes v' a⁻¹ := (C.fixer v').inv_mem ha
  have hb' : C.Fixes v b⁻¹ := (C.fixer v).inv_mem hb
  have he : h = a⁻¹ * m * b⁻¹ := by rw [heq]; group
  rw [he]
  constructor
  · intro d X
    simp only [map_mul, Module.End.mul_apply]
    exact (ha'.2 d _).trans ((hm d _).trans (hb'.2 d X))
  · rw [valuationHeight_mul, valuationHeight_mul, ha'.1, hb'.1, zero_add, add_zero]

/-- If a lift transports the bounds to `v'`, its motion has the prescribed root values. -/
theorem Lifts.root_eq_of_carriesBounds {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : C.Lifts t n h) (hv : t.Position v) (hh : C.CarriesBounds v v' h) :
    ∀ a : R, n v (D.datum.root a) = v' (D.datum.root a) := by
  apply C.splitBound_eq_iff.mp
  intro d X
  have he : C.geometricAdjoint h (C.geometricAdjoint h⁻¹ X) = X := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← he]
  exact ((hn v hv).bounds d _).trans (hh d _).symm

end Chart

namespace Inherited

omit [FiniteDimensional ℝ V] in
/-- If a point fixer element has a Bruhat decomposition between incident alcoves,
then the middle lift fixes the point. -/
theorem residualBruhat_of_decomposition
    (h₀ : t.Position v₀) (hv : t.Position v) (Y : Inherited t S W v₀ e P)
    {p₂ p₁ : ToralPoint D ℚ} (hp₂ : t.Regular p₂) (hc₂ : t.InClosure v p₂)
    (hp₁ : t.Regular p₁) (hc₁ : t.InClosure v p₁)
    (g : rationalPoints Y.C.G) (hg : g ∈ Y.C.fixer v)
    (hB : ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G), Y.C.Lifts t n h ∧
      ∃ a ∈ Y.C.alcoveFixer t p₂, ∃ b ∈ Y.C.alcoveFixer t p₁, g = a * h * b) :
    ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G), n.val v = v ∧ Y.C.Lifts t n h ∧
      h ∈ Y.C.fixer v ∧ ∃ a ∈ Y.C.alcoveFixer t p₂, ∃ b ∈ Y.C.alcoveFixer t p₁, g = a * h * b := by
  obtain ⟨n, h, hn, a, ha, b, hb, heq⟩ := hB
  have ha' := Y.C.alcoveFixer_le_fixer hv hp₂ hc₂ ha
  have hb' := Y.C.alcoveFixer_le_fixer hv hp₁ hc₁ hb
  have hh : h ∈ Y.C.fixer v := by
    rw [show h = a⁻¹ * g * b⁻¹ by rw [heq]; group]
    exact (Y.C.fixer v).mul_mem ((Y.C.fixer v).mul_mem ((Y.C.fixer v).inv_mem ha') hg)
      ((Y.C.fixer v).inv_mem hb')
  exact ⟨n, h, hn.apply_eq_of_fixes Y.realizes h₀ hv hh, hn, hh, a, ha, b, hb, heq⟩

/-- Decompose a point fixer element using two alcoves incident to the point.
The middle motion fixes the point in the enlarged apartment. -/
theorem residualBruhat_of_lattice_lift (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w})
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v) (Y : Inherited t S W v₀ e P)
    {p₂ p₁ : ToralPoint D ℚ} (hp₂ : t.Regular p₂) (hc₂ : t.InClosure v p₂)
    (hp₁ : t.Regular p₁) (hc₁ : t.InClosure v p₁)
    (g : rationalPoints Y.C.G) (hg : g ∈ Y.C.fixer v) :
    ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G), n.val v = v ∧ Y.C.Lifts t n h ∧
      h ∈ Y.C.fixer v ∧ ∃ a ∈ Y.C.alcoveFixer t p₂, ∃ b ∈ Y.C.alcoveFixer t p₁, g = a * h * b := by
  exact residualBruhat_of_decomposition h₀ hv Y hp₂ hc₂ hp₁ hc₁ g hg
    (twoAlcoveBruhat_of_lattice_lift hA hL hN hD he h₀ hp₂ hp₁ Y g).exists

namespace At

variable {Y : Inherited t S W v₀ e P} {Z : Residual t v}

/-- Removing the outer factors of a decomposition of `m` gives the lift of
its index with the specified central height. -/
theorem exists_index_lift_of_decomposition (U : Y.At Z) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hv : t.Position v) (hv' : t.Position v') {p p' : ToralPoint D ℚ}
    (hp : t.Regular p) (hc : t.InClosure v p) (hp' : t.Regular p') (hc' : t.InClosure v' p')
    {m : rationalPoints Y.C.G} (hm : Y.C.CarriesBounds v v' m)
    {b : t.flat e R} (hb : valuationHeight Y.C.G m = Y.C.eval t e b)
    (hB : ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G), Y.C.Lifts t n h ∧
      ∃ a ∈ Y.C.alcoveFixer t p', ∃ c ∈ Y.C.alcoveFixer t p, m = a * h * c) :
    ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G) (x : U.compact.K),
      Y.C.Lifts t n h ∧ m = h * x.val ∧
      (∀ a : R, n.val v (D.datum.root a) = v' (D.datum.root a)) ∧
      t.flatHeight e R (n.val v - v) = b := by
  obtain ⟨n, h, hn, a, ha, c, hc₁, heq⟩ := hB
  obtain ⟨hh, hheight⟩ := hm.remove_fixers (Y.C.alcoveFixer_le_fixer hv' hp' hc' ha)
    (Y.C.alcoveFixer_le_fixer hv hp hc hc₁) heq
  have hx := (U.coset_iff hh m).mpr ⟨hm, hheight.symm⟩
  refine ⟨n, h, ⟨h⁻¹ * m, hx⟩, hn, (mul_inv_cancel_left h m).symm,
    hn.root_eq_of_carriesBounds hv hh, ChartHeight.eval_injective Y.C Y.realizes ?_⟩
  exact (hn.valuationHeight_eq_flatHeight Y.realizes he h₀ hv).symm.trans (hheight.trans hb)

/-- Choose the first index and a lift through which the given translation factors
on the right by an element of the residual compact. -/
theorem exists_index_lift (U : Y.At Z) (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hv : t.Position v) (hv' : t.Position v') {p p' : ToralPoint D ℚ}
    (hp : t.Regular p) (hc : t.InClosure v p) (hp' : t.Regular p') (hc' : t.InClosure v' p')
    {m : rationalPoints Y.C.G} (hm : Y.C.CarriesBounds v v' m)
    {b : t.flat e R} (hb : valuationHeight Y.C.G m = Y.C.eval t e b) :
    ∃ (n : t.iwahoriWeyl v₀) (h : rationalPoints Y.C.G) (x : U.compact.K),
      Y.C.Lifts t n h ∧ m = h * x.val ∧
      (∀ a : R, n.val v (D.datum.root a) = v' (D.datum.root a)) ∧
      t.flatHeight e R (n.val v - v) = b := by
  exact U.exists_index_lift_of_decomposition he h₀ hv hv' hp hc hp' hc' hm hb
    (twoAlcoveBruhat_of_lattice_lift hA hL hN hD he h₀ hp' hp Y m).exists

omit [FiniteDimensional ℝ V] in
/-- A decomposition of the compact factor realizes a single residual index
and a simultaneous factorization on all grades. -/
theorem exists_residual_indices_of_decomposition (U : Y.At Z) (h₀ : t.Position v₀)
    (hv : t.Position v) {p₂ p₁ : ToralPoint D ℚ} (hp₂ : t.Regular p₂) (hc₂ : t.InClosure v p₂)
    (hp₁ : t.Regular p₁) (hc₁ : t.InClosure v p₁)
    {m h : rationalPoints Y.C.G} {n : t.iwahoriWeyl v₀} (hn : Y.C.Lifts t n h)
    (x : U.compact.K) (heq : m = h * x.val) {τ : ∀ d, t.grade v d ≃+ t.grade v' d}
    (hm : Y.f.GradedTranslation v v' m τ)
    (hB : ∃ (l : t.iwahoriWeyl v₀) (g : rationalPoints Y.C.G), Y.C.Lifts t l g ∧
      ∃ a ∈ Y.C.alcoveFixer t p₂, ∃ b ∈ Y.C.alcoveFixer t p₁, x.val = a * g * b) :
    ∃ n' : t.iwahoriWeyl v₀, n'.val v = v ∧
      ∃ (σ : ∀ d, t.grade v d → t.grade v' d) (z₂ z' z₁ : Z.H),
        t.Sends n σ ∧ z₂ ∈ t.borel Z p₂ ∧ z₁ ∈ t.borel Z p₁ ∧
        t.Sends (v := v) (v' := v) n' (fun d (z : t.grade v d) => z' • z) ∧
        ∀ d (z : t.grade v d), τ d z = σ d ((z₂ * z' * z₁) • z) := by
  obtain ⟨n', h', hvn', hn', hh', a, ha, b, hb, hx⟩ :=
    residualBruhat_of_decomposition h₀ hv Y hp₂ hc₂ hp₁ hc₁ x.val
      ((U.full x.val).mp x.property) hB
  let a' : U.compact.K := ⟨a, (U.full a).mpr (Y.C.alcoveFixer_le_fixer hv hp₂ hc₂ ha)⟩
  let b' : U.compact.K := ⟨b, (U.full b).mpr (Y.C.alcoveFixer_le_fixer hv hp₁ hc₁ hb)⟩
  let y : U.compact.K := ⟨h', (U.full h').mpr hh'⟩
  have hxy : x = a' * y * b' := Subtype.ext hx
  have hσ := hm.mul (U.gradedTranslation x⁻¹)
  rw [heq, Subgroup.coe_inv, mul_inv_cancel_right] at hσ
  refine ⟨n', hvn', fun d z => τ d (U.gradeMap x⁻¹ d z),
    U.compact.red a', U.compact.red y, U.compact.red b',
    hσ.sends U.compact.range_eq hn, U.red_mem_borel a' ha, U.red_mem_borel b' hb,
    (U.gradedTranslation y).sends U.compact.range_eq hn', ?_⟩
  intro d z
  dsimp only
  rw [U.gradeMap_apply, ← map_mul, ← map_mul, ← hxy, map_inv, inv_smul_smul]

/-- The residual cell for the right factor and the grade maps of the first lift
jointly account for every prescribed grade map. -/
theorem exists_residual_indices (U : Y.At Z) (hA : FacetKPLatticeStatement.{i,x,y,r,u})
    (hL : IwahoriWeylLiftStatement.{i,x,y,r,u,w}) (hN : WaldspurgerGood N (ringChar k))
    (hD : Module.finrank ℤ D.X ≤ N) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hv : t.Position v) {p₂ p₁ : ToralPoint D ℚ} (hp₂ : t.Regular p₂) (hc₂ : t.InClosure v p₂)
    (hp₁ : t.Regular p₁) (hc₁ : t.InClosure v p₁)
    {m h : rationalPoints Y.C.G} {n : t.iwahoriWeyl v₀} (hn : Y.C.Lifts t n h)
    (x : U.compact.K) (heq : m = h * x.val) {τ : ∀ d, t.grade v d ≃+ t.grade v' d}
    (hm : Y.f.GradedTranslation v v' m τ) :
    ∃ n' : t.iwahoriWeyl v₀, n'.val v = v ∧
      ∃ (σ : ∀ d, t.grade v d → t.grade v' d) (z₂ z' z₁ : Z.H),
        t.Sends n σ ∧ z₂ ∈ t.borel Z p₂ ∧ z₁ ∈ t.borel Z p₁ ∧
        t.Sends (v := v) (v' := v) n' (fun d (z : t.grade v d) => z' • z) ∧
        ∀ d (z : t.grade v d), τ d z = σ d ((z₂ * z' * z₁) • z) := by
  exact U.exists_residual_indices_of_decomposition h₀ hv hp₂ hc₂ hp₁ hc₁ hn x heq hm
    (twoAlcoveBruhat_of_lattice_lift hA hL hN hD he h₀ hp₂ hp₁ Y x.val).exists

end At
end Inherited
end Langlands.Endoscopy.Weighted.Facet
