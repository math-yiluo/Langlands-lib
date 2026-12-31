import Langlands.Endoscopy.Weighted.FacetMoveTight
import Langlands.Endoscopy.Weighted.FacetMoveHeights
import Langlands.Endoscopy.Weighted.FacetNonTameSupportProof

/-! # Simultaneous tame approximation of a move -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Wild
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t s : Transport R k} {v w x y : ToralPoint D ℚ} {N e : ℕ}
  {g : GeometricLie.Points (SeparableClosure F) C.G} {n : rationalPoints C.G} {W : Words U}

/-- One denominator for the matrices of all rational elements in both directions. -/
def MatrixGrid (C : Chart R P) (g : GeometricLie.Points (SeparableClosure F) C.G) (e : ℕ) : Prop :=
  ∀ m : rationalPoints C.G, Grid C e (g⁻¹ * geometricPoint C.G m) ∧
    Grid C e (g⁻¹ * geometricPoint C.G m)⁻¹

theorem MatrixGrid.mono (h : MatrixGrid C g e) {a : ℕ} (ha : e ∣ a) : MatrixGrid C g a :=
  fun m => ⟨(h m).1.mono ha, (h m).2.mono ha⟩

/-- Include the coordinates at both ends in the denominator. -/
theorem exists_matrixGrid (ht : C.Realizes t) (hs : (C.rechart g).Realizes s)
    (f : C.Coordinates) (f' : (C.rechart g).Coordinates) :
    ∃ a : ℕ, 0 < a ∧ ¬ ringChar k ∣ a ∧ MatrixGrid C g a ∧ f.Gridded a ∧ f'.Gridded a ∧
      (∀ τ b, ¬ ringChar k ∣ (t.shift τ b).den) ∧ (∀ τ b, ¬ ringChar k ∣ (s.shift τ b).den) := by
  obtain ⟨a, ha, hpa, h⟩ := exists_grid g ht hs
  obtain ⟨b, hb, hpb, ht', hf⟩ := denominatorStatement ht f
  obtain ⟨c, hc, hpc, hs', hf'⟩ := denominatorStatement hs f'
  have hp := CharP.char_is_prime k (ringChar k)
  refine ⟨a * (b * c), Nat.mul_pos ha (Nat.mul_pos hb hc), ?_,
    MatrixGrid.mono (C := C) (g := g) h (dvd_mul_right a (b*c)),
    (show f.Gridded b from hf).mono ((dvd_mul_right b c).trans (dvd_mul_left _ _)),
    (show f'.Gridded c from hf').mono ((dvd_mul_left c b).trans (dvd_mul_left _ _)),
    fun τ d => (show OnGrid b (t.shift τ d) from ht' τ d).primeDen hpb, fun τ d => (show OnGrid c (s.shift τ d) from hs' τ d).primeDen hpc⟩
  exact fun hx => (hp.dvd_mul.mp hx).elim hpa (fun hbc => (hp.dvd_mul.mp hbc).elim hpb hpc)

/-- A move gives a link in each direction, using the same tame field. -/
theorem MatrixGrid.links (hm : MatrixGrid C g e) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy W) (ht : C.Realizes t)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) (he : ¬ ringChar k ∣ e)
    (hn : C.CarriesTo g v w n) :
    Link (ringChar k) v w (Tight C (g⁻¹ * geometricPoint C.G n) v w) ∧
    Link (ringChar k) w v (Tight C (g⁻¹ * geometricPoint C.G n)⁻¹ w v) := by
  obtain ⟨S, hS, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨M⟩ := originModelExistence hp hr hC S hS
  obtain ⟨hf, hb⟩ := (sends_both_iff g n (v := v) (w := w)).mpr hn.bounds
  have hq (σ) (hσ : σ ∈ B.tameField.fixingSubgroup) :
      σ • (g⁻¹ * geometricPoint C.G n) = g⁻¹ * geometricPoint C.G n := by
    have hn' : σ • geometricPoint C.G n = geometricPoint C.G n := PositionDescent.smul_rational C.G n σ
    rw [smul_mul', smul_inv', hg σ hσ, hn']
  refine ⟨tight_link hp hr ht M hq hf hb (hm n).1 he,
    tight_link hp hr ht M ?_ hb (by rw [inv_inv]; exact hf) (hm n).2 he⟩
  intro σ hσ
  rw [smul_inv', hq σ hσ]

/-- The two directions of perturbation, with their common height constraint. -/
structure Approximation (C : Chart R P) (e : ℕ) (v w x y : ToralPoint D ℚ) : Prop where
  forward : Adjustment R (ringChar k) e v w x y
  backward : Adjustment R (ringChar k) e w v y x
  height : SameHeight C v w x y

/-- Simultaneously approximate the two positions, preserving all heights. -/
theorem exists_approximation (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (ht : C.Realizes t) (hv : t.Position v) (hw : s.Position w)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) (hn : C.CarriesTo g v w n)
    (he : 0 < e) (hpe : ¬ ringChar k ∣ e) (hm : MatrixGrid C g e)
    (ht' : ∀ τ b, ¬ ringChar k ∣ (t.shift τ b).den) (hs' : ∀ τ b, ¬ ringChar k ∣ (s.shift τ b).den) :
    ∃ x y, t.Position x ∧ s.Position y ∧ TamePoint (ringChar k) x ∧ TamePoint (ringChar k) y ∧
      Approximation C e v w x y := by
  obtain ⟨h₁, h₂⟩ := hm.links hp hr hC ht hg hpe hn
  obtain ⟨v', w', hv', hw', htv, htw, ha, hb⟩ := nearby_pair hp hr he hv hw ht' hs' h₁ h₂
  obtain ⟨x, y, hx, hy, htx, hty, hxr, hyr, hχ⟩ :=
    representatives hp hr ht hv' hw' htv htw (height_tame hg hn)
  exact ⟨x, y, hx, hy, htx, hty, ha.congr hxr hyr, hb.congr hyr hxr, hχ⟩

theorem Approximation.transfer {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
    {Q : TameGrading B'} {E : Chart R Q} (ha : Approximation C e v w x y)
    (ht : C.Realizes t) (ht' : E.Realizes t) : Approximation E e v w x y :=
  ⟨ha.forward, ha.backward, ha.height.transfer ht ht'⟩

/-- The rational moves are unchanged by the perturbation. -/
theorem Approximation.carries_iff (ha : Approximation C e v w x y)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (ht : C.Realizes t)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) (he : ¬ ringChar k ∣ e)
    (hm : MatrixGrid C g e) (m : rationalPoints C.G) :
    C.CarriesTo g x y m ↔ C.CarriesTo g v w m := by
  obtain ⟨hf, hb⟩ := hm m
  constructor
  · intro h
    refine ⟨fun χ => by rw [← ha.height χ]; exact h.height χ, ?_⟩
    obtain ⟨h₁, h₂⟩ := (sends_both_iff g m (v := x) (w := y)).mpr h.bounds
    exact (sends_both_iff g m).mp ⟨hf.transfer ha.forward h₁, hb.transfer ha.backward h₂⟩
  · intro h
    refine ⟨fun χ => by rw [ha.height χ]; exact h.height χ, ?_⟩
    obtain ⟨h₁, h₂⟩ := (sends_both_iff g m (v := v) (w := w)).mpr h.bounds
    obtain ⟨l₁, l₂⟩ := hm.links hp hr hC ht hg he h
    exact (sends_both_iff g m).mp ⟨hf.adjust ha.forward h₁ l₁, hb.adjust ha.backward h₂ l₂⟩

end Langlands.Endoscopy.Weighted.Facet.Move
