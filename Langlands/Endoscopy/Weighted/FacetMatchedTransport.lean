import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.Endoscopy.Weighted.FacetInitialTransportProof
import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetTameCommon

/-! # Uniqueness of transport and comparison from matched pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {t s : Transport R k}

namespace Chart.Realizes

private theorem unique_weight (ht : C.Realizes t) (hs : C.Realizes s) :
    t.weight = s.weight := by
  funext τ
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  obtain ⟨τ', hτ'⟩ := WeightImage.exists_realizedBy B σ⁻¹
  ext χ
  apply WeightImage.character_ext C
  intro z
  obtain ⟨h, hh, -⟩ := ht.torus τ' _ hτ' z
  have he : σ • C.point h = C.point z := by rw [← hh, smul_inv_smul]
  obtain ⟨z₁, h₁, hv₁⟩ := ht.torus τ σ hσ h
  obtain ⟨z₂, h₂, hv₂⟩ := hs.torus τ σ hσ h
  have ez₁ := WeightImage.point_injective C (h₁.symm.trans he)
  have ez₂ := WeightImage.point_injective C (h₂.symm.trans he)
  rw [ez₁] at hv₁
  rw [ez₂] at hv₂
  exact (hv₁ χ).symm.trans (hv₂ χ)

private theorem unique_term {d d' : ℚ} {x : P.graded.piece d} {y : P.graded.piece d'}
    {a b : (AlgebraicClosure k)ˣ} (hx : P.graded.reduce d x = a)
    (hy : P.graded.reduce d' y = b) (he : x.val = y.val) : d = d' ∧ a = b := by
  have val_eq {j : ℚ} {z : P.graded.piece j} {c : (AlgebraicClosure k)ˣ}
      (hz : P.graded.reduce j z = c) : P.graded.val z.val = ↑j := by
    refine le_antisymm (not_lt.mp fun h => ?_) ((P.graded.mem_piece _ _).mp z.property)
    exact c.ne_zero (hz.symm.trans ((P.graded.ker_reduce _ _).mpr h))
  have hd : d = d' := by
    apply WithTop.coe_injective
    rw [← val_eq hx, he, val_eq hy]
  subst d'
  have e : x = y := Subtype.ext he
  subst y
  exact ⟨rfl, Units.ext (hx.symm.trans hy)⟩

/-- A chart determines the full transport, including all graded root units. -/
theorem unique (ht : C.Realizes t) (hs : C.Realizes s) : t = s := by
  have hw := ht.unique_weight hs
  have hi : t.index = s.index := by
    funext τ
    apply Equiv.ext
    intro a
    apply Subtype.ext
    apply D.datum.root.injective
    rw [← t.root, ← s.root, hw]
  have h (τ : TameOperator k) (a : R) :
      t.shift τ a = s.shift τ a ∧ t.residue τ a = s.residue τ a := by
    obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
    obtain ⟨c, hc, he⟩ := ht.multiplier τ σ hσ a
    obtain ⟨b, hb, he'⟩ := hs.multiplier τ σ hσ a
    apply unique_term hc hb
    apply Subtype.ext
    rw [hi] at he
    have eq := congrArg (Denominator.rootCoord C (s.index τ a)) (he.symm.trans he')
    simpa only [map_smul, Denominator.rootCoord_root, Pi.single_eq_same, smul_eq_mul, mul_one]
      using eq
  have hd : t.shift = s.shift := funext fun τ => funext fun a => (h τ a).1
  have hu : t.residue = s.residue := funext fun τ => funext fun a => (h τ a).2
  cases t
  cases s
  congr

end Chart.Realizes

namespace PinnedData.Matched

variable {U : PinnedData R P} {V : PinnedData R Q} {b : U.p.base.support ≃ V.p.base.support}
  {N : ℕ} {w : Words R} (hm : U.Matched V b) (hp : WaldspurgerGood N (ringChar k))
  (hr : Module.finrank ℤ D.X ≤ N) (a : U.Expansion w) (a' : V.Expansion w)
  (hb : a'.b = a.b.trans b)

/-- Common descent data for prescribed aligned word expansions. -/
def transport (hm : U.Matched V b) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : U.Expansion w) (a' : V.Expansion w)
    (hb : a'.b = a.b.trans b) : Transport R k :=
  (pinnedTransport hp hr hm a a' hb).choose

theorem left : a.chart.Realizes (hm.transport hp hr a a' hb) :=
  (pinnedTransport hp hr hm a a' hb).choose_spec.1

theorem right : a'.chart.Realizes (hm.transport hp hr a a' hb) :=
  (pinnedTransport hp hr hm a a' hb).choose_spec.2

include hm hp hr hb in
/-- An already chosen transport on either side works on the other side. -/
theorem realizes_iff : a.chart.Realizes t ↔ a'.chart.Realizes t := by
  have hl := hm.left hp hr a a' hb
  have hr' := hm.right hp hr a a' hb
  exact ⟨fun h => (hl.unique h) ▸ hr', fun h => (hr'.unique h) ▸ hl⟩

include hm hp hr in
/-- Matched pinnings yield a unique transport for the resulting charts, and
a common tame grid for the two rational coordinate systems. -/
theorem exists_common_grid :
    ∃ (w : Words R) (a : U.Expansion w) (a' : V.Expansion w) (t : Transport R k),
      a'.b = a.b.trans b ∧ U.WeightFormula t ∧ V.WeightFormula t ∧
      (∀ s, a.chart.Realizes s ↔ s = t) ∧ (∀ s, a'.chart.Realizes s ↔ s = t) ∧
      ∃ (f : a.chart.Coordinates) (g : a'.chart.Coordinates) (n : ℕ),
        0 < n ∧ ¬ ringChar k ∣ n ∧ t.Grid n ∧ f.Gridded n ∧ g.Gridded n := by
  obtain ⟨w, a, a', hb⟩ := pinnedExpansion hp hr hm
  have hl := hm.left hp hr a a' hb
  have hr' := hm.right hp hr a a' hb
  exact ⟨w, a, a', _, hb, pinnedWeight a hl, pinnedWeight a' hr',
    fun _ => ⟨fun h => h.unique hl, fun h => h.symm ▸ hl⟩,
    fun _ => ⟨fun h => h.unique hr', fun h => h.symm ▸ hr'⟩,
    hl.coordinates, hr'.coordinates, hl.common_grid hr' _ _⟩

end PinnedData.Matched

/-- The full tame model induces the intrinsic comparison at every fixed position. -/
theorem TameCommonFacets.compareQuotient_eq {n : ℕ} {w : Words W}
    (Z : TameCommonFacets C E w t n) (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Position v) :
    Z.compareQuotient v d hv = Z.real.compare d Z.real' hv Z.f Z.g := rfl

end Langlands.Endoscopy.Weighted.Facet
