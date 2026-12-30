import Langlands.Endoscopy.Weighted.FacetMoveAdjustment
import Langlands.Endoscopy.Weighted.FacetPairedCoboundary
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof

/-! # Partner moves from fixed points on translated fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable OriginFibre
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k} {M : C.OriginModel S}

local notation "K" => SeparableClosure F

/-- The left translate of a shifted reduction fibre. The variable is the
 geometric point before removing the translation. -/
def OriginFibre.translatedFibre (M : C.OriginModel S)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (a : GeometricLie.Points K C.G) (z : GeometricLie.Points (AlgebraicClosure k) S.G) :
    Set (GeometricLie.Points K C.G) :=
  (fun b => a * b) '' fibre M h z

namespace OriginMove

private theorem generic_eq (C : Chart R P) (g H J b : GeometricLie.Points K C.G) :
    H * ((g * J⁻¹ * H)⁻¹ * b) * H⁻¹ = J * g⁻¹ * b * H⁻¹ := by group

theorem translated_mem {g : GeometricLie.Points K C.G} {n : rationalPoints C.G}
    {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {s : M.model.integralSections}
    (hs : M.model.integralPointMap s = sectionsEquiv C.G
      (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹)) :
    (g * (C.point j)⁻¹ * C.point h)⁻¹ * geometricPoint C.G n ∈ fibre M h (M.reduce s) := by
  exact ⟨s, rfl, by rw [generic_eq, hs]⟩

/-- Descend a fixed point in the left translate of the fibre, keeping the
 reduction of the shifted geometric point. -/
theorem translated_lift {g : GeometricLie.Points K C.G}
    {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {z : GeometricLie.Points (AlgebraicClosure k) S.G}
    (hf : ∃ y ∈ translatedFibre M h (g * (C.point j)⁻¹ * C.point h) z,
      ∀ σ : Gal(K/F), σ • y = y) :
    ∃ (n : rationalPoints C.G) (s : M.model.integralSections), M.reduce s = z ∧
      M.model.integralPointMap s = sectionsEquiv C.G
        (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹) := by
  obtain ⟨y, ⟨b, ⟨s, hs, he⟩, rfl⟩, hy⟩ := hf
  obtain ⟨n, hn⟩ := exists_geometric C.G _ hy
  refine ⟨n, s, hs, ?_⟩
  rw [← generic_eq, hn, inv_mul_cancel_left, he]

/-- The original move and its partner have shifted sections with a common
 reduction. The power shifts at the source and the split chart may be fixed
 beforehand. Only the second field needs the lifting hypothesis. -/
theorem pairedSections {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {E : Chart R Q} {N : ℕ} {U : Set D.I} {W : Words U} {Z : SplitChart R k}
    {t : Transport R k} {S : Set D.I} {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R}
    {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G}
    {g : GeometricLie.Points K M.G} {g' : GeometricLie.Points (SeparableClosure L) M'.G}
    {v w : ToralPoint D ℚ} {n : rationalPoints C.G}
    {H : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {H' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp (SeparableClosure L)}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hE : E.NormalizedBy W) (hZ : Z.NormalizedBy W) (hrat : Z.Rational)
    (ht : C.Realizes t) (ht' : E.Realizes t) (hi : C.Restricts M h i) (hj : E.Restricts M' h j)
    (hg : M.PairedTransporters M' g g') (hv : t.Position v)
    (htv : TamePoint (ringChar k) v) (htw : TamePoint (ringChar k) w)
    (hn : C.CarriesTo (g ≫ i.hom.hom) v w n) (hH : C.PowerShift v H) (hH' : E.PowerShift v H')
    (fixed : ∀ (Y : E.OriginModel Z) (a : GeometricLie.Points (SeparableClosure L) E.G),
      (∀ σ ∈ B'.tameField.fixingSubgroup, σ • a = a) →
      ∀ z : GeometricLie.Points (AlgebraicClosure k) Z.G,
      (∀ σ : Gal(SeparableClosure L/L), ∀ y ∈ translatedFibre Y H' a z,
        σ • y ∈ translatedFibre Y H' a z) →
      ∃ y ∈ translatedFibre Y H' a z, ∀ σ : Gal(SeparableClosure L/L), σ • y = y) :
    ∃ (X : C.OriginModel Z) (Y : E.OriginModel Z) (w₀ : ToralPoint D ℚ)
      (J : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (J' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp (SeparableClosure L))
      (n' : rationalPoints E.G) (d : X.model.integralSections) (d' : Y.model.integralSections),
      TamePoint (ringChar k) w₀ ∧ (∀ a : R, w₀ (D.datum.root a) = w (D.datum.root a)) ∧
      (∀ χ, w₀ (LeviHeight.restrict C.p C.L χ) = w (LeviHeight.restrict C.p C.L χ)) ∧
      C.PowerShift w₀ J ∧ E.PowerShift w₀ J' ∧ E.CarriesTo (g' ≫ j.hom.hom) v w n' ∧
      X.model.integralPointMap d = sectionsEquiv C.G
        (C.point J * (g ≫ i.hom.hom)⁻¹ * geometricPoint C.G n * (C.point H)⁻¹) ∧
      Y.model.integralPointMap d' = sectionsEquiv E.G
        (E.point J' * (g' ≫ j.hom.hom)⁻¹ * geometricPoint E.G n' * (E.point H')⁻¹) ∧
      X.reduce d = Y.reduce d' := by
  have hreal := splitRealization hp hr hC ht hv (fun a => htv _) Z hZ hrat
  obtain ⟨X, Y, hc⟩ := pairedCoboundary hp hr hC hE hZ ht ht'
  have hfix : ∀ σ ∈ B.tameField.fixingSubgroup, σ • (g ≫ i.hom.hom) = (g ≫ i.hom.hom) := by
    intro σ hσ
    rw [← Chart.Restricts.galois_comp, hg.1 σ hσ]
  obtain ⟨w₀, J, d, hw₀, hJ, hw, hχ, hd⟩ :=
    OriginMove.exists_section hp hr ht htv htw hfix hn X hH
  obtain ⟨J', hJ'⟩ := E.exists_powerShift hw₀
  obtain ⟨hmatch, hfix'⟩ := hc hi hj hg hH hH' hJ hJ'
  let a := (g ≫ i.hom.hom) * (C.point J)⁻¹ * C.point H
  let a' := (g' ≫ j.hom.hom) * (E.point J')⁻¹ * E.point H'
  have hx := OriginMove.translated_mem (M := X) (h := H) (j := J) (g := g ≫ i.hom.hom) (n := n) hd
  have hy (σ : Gal(SeparableClosure F/F)) :
      σ • (a * (a⁻¹ * geometricPoint C.G n)) = a * (a⁻¹ * geometricPoint C.G n) := by
    rw [mul_inv_cancel_left]
    exact PositionDescent.smul_rational C.G n σ
  have stable := translated_stable (M := X) (N := Y) (a := a) (a' := a')
    hreal hrat ht ht' hv hH.shift hH'.shift hx hy hmatch
  have hpoint := fixed Y a' hfix' (X.reduce d) stable
  obtain ⟨n', d', hz, hd'⟩ := OriginMove.translated_lift (M := Y) (h := H') (j := J')
    (g := g' ≫ j.hom.hom) hpoint
  exact ⟨X, Y, w₀, J, J', n', d, d', hw₀, hw, hχ, hJ, hJ',
    OriginMove.carriesTo (M := Y) hH' hJ' hw (OriginMove.central_transfer ht ht' hw hχ) hd',
    hd, hd', hz.symm⟩

end OriginMove

/-- A fixed point in each stable translate over the second field suffices.
 The move on the first side can be kept unchanged. -/
theorem pairedMove_of_translated_fixed
    (fixed : ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
      {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      {A : FieldFrame k L} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
      {t : Transport R k} {v : ToralPoint D ℚ} {S : SplitChart R k} {N : ℕ},
      WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → C.Realizes t → t.Position v →
      ∀ (M : C.OriginModel S) {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure L)},
      C.Shift v h → ∀ a : GeometricLie.Points (SeparableClosure L) C.G,
      (∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a) →
      ∀ z : GeometricLie.Points (AlgebraicClosure k) S.G,
      (∀ σ : Gal(SeparableClosure L/L), ∀ y ∈ translatedFibre M h a z,
        σ • y ∈ translatedFibre M h a z) →
      ∃ y ∈ translatedFibre M h a z, ∀ σ : Gal(SeparableClosure L/L), σ • y = y) :
    FacetPairedMoveStatement.{i,x,y,r,u,u'} := by
  intro D R S k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE ht ht'
    M M' h i j hi hj g g' hg s _ _ f b f' b' v w hv htv _ htw hm
  obtain ⟨n, hn⟩ := hm
  obtain ⟨Z, hZ, hrat, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hC
  obtain ⟨H, hH⟩ := C.exists_powerShift htv
  obtain ⟨H', hH'⟩ := E.exists_powerShift htv
  obtain ⟨X, Y, w₀, J, J', n', d, d', -, hw, -, hJ, hJ', hn', hd, hd', hz⟩ :=
    OriginMove.pairedSections hp hr hC hE hZ hrat ht ht' hi hj hg hv htv htw hn hH hH'
      (fun Y => fixed hp hr ht' hv Y hH'.shift)
  refine ⟨n, n', hn, hn', ?_⟩
  intro r hr
  exact OriginMove.inverse_leading (M := X) (N := Y) (g := g ≫ i.hom.hom) (g' := g' ≫ j.hom.hom)
    (n := n) (n' := n') hH.shift (hJ.shift_of_root_eq hw) hH'.shift (hJ'.shift_of_root_eq hw)
    hd hd' hz f b f' b' hr

end Langlands.Endoscopy.Weighted.Facet
