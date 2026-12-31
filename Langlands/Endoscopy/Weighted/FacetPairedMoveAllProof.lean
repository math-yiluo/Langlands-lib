import Langlands.Endoscopy.Weighted.FacetPairedMoveAll
import Langlands.Endoscopy.Weighted.FacetPairedMoveProof
import Langlands.Endoscopy.Weighted.FacetMoveApproximation
import Langlands.Endoscopy.Weighted.FacetMoveTransfer
import Langlands.Endoscopy.Weighted.FacetExtension
import Langlands.Endoscopy.Weighted.FacetPairedReduction
import Langlands.Endoscopy.Weighted.FacetNonTameImageProof
import Langlands.Endoscopy.Weighted.FacetTameModelAssembly

/-! # Partner moves at arbitrary rational positions and depths -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.GroupScheme Move
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

/-- One can prescribe the first move in a matching pair by correcting
its partner by a member of the full fixer at the source. -/
theorem Move.prescribed {D : BasedDatum.{i,x,y}} {R U : Set D.I}
    {k : Type r} [Field k] [Finite k] {N : ℕ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {W : Words U} {t : Transport R k}
    {g : GeometricLie.Points (SeparableClosure F) C.G}
    {g' : GeometricLie.Points (SeparableClosure L) E.G}
    {v w : ToralPoint D ℚ} {m n : rationalPoints C.G} {n' : rationalPoints E.G}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hE : E.NormalizedBy W) (ht : C.Realizes t) (ht' : E.Realizes t)
    (hv : t.Position v) (hm : C.CarriesTo g v w m)
    (hn : C.CarriesTo g v w n) (hn' : E.CarriesTo g' v w n')
    (f : C.Coordinates) (b : E.Coordinates) (f' : (C.rechart g).Coordinates)
    (b' : (E.rechart g').Coordinates)
    (hmatch : ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
        (hX' : n⁻¹ • X ∈ f.lattice v d) (hY' : n'⁻¹ • Y ∈ b.lattice v d),
        f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩ →
        f.leading v d ⟨n⁻¹ • X, hX'⟩ = b.leading v d ⟨n'⁻¹ • Y, hY'⟩) :
    ∃ m' : rationalPoints E.G, E.CarriesTo g' v w m' ∧
      ∀ (d : ℚ) (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
        (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
        (hX' : m⁻¹ • X ∈ f.lattice v d) (hY' : m'⁻¹ • Y ∈ b.lattice v d),
        f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩ →
        f.leading v d ⟨m⁻¹ • X, hX'⟩ = b.leading v d ⟨m'⁻¹ • Y, hY'⟩ := by
  have hfix : C.Fixes v (m⁻¹ * n) := (hm.right_iff _).mp (by rw [mul_inv_cancel_left]; exact hn)
  obtain ⟨z, hz, hz'⟩ : ∃ z, E.Fixes v z ∧ f.Matches b v (m⁻¹ * n) z := by
    by_cases h : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den
    · obtain ⟨M⟩ := tameCommonModel hp hr hC hE ht ht' hv h f b
      exact Chart.Coordinates.exists_matches_of_reductions ht ht' hv
        M.full.reduction M.full'.reduction hfix
    · push Not at h
      exact nonTameImage hp hr hC hE ht ht' hv h f b _ hfix
  have hzi : E.Fixes v z⁻¹ := inv_mem (show z ∈ E.fixer v from hz)
  refine ⟨n' * z⁻¹, (hn'.right_iff _).mpr hzi, ?_⟩
  intro d X Y hX hY hX' hY' heq
  have hx := (hn.inv_smul_mem_lattice_iff f f' d X).mpr hX
  have hy := (hn'.inv_smul_mem_lattice_iff b b' d Y).mpr hY
  refine hz' d ⟨_, hx⟩ ⟨_, hX'⟩ ⟨_, hy⟩ ⟨_, hY'⟩ ?_ ?_ (hmatch d X Y hX hY hx hy heq)
  · change m⁻¹ • X = (m⁻¹ * n) • n⁻¹ • X
    rw [mul_smul, smul_inv_smul]
  · change (n' * z⁻¹)⁻¹ • Y = z • n'⁻¹ • Y
    rw [mul_inv_rev, inv_inv, mul_smul]

/-- The same partner moves work simultaneously in every rational depth. -/
theorem facetPairedMoveAll : FacetPairedMoveAllStatement.{i,x,y,r,u,u'} := by
  intro D R S k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE ht ht'
    M M' h i j hi hj g g' hg s hs hs' f b f' b' v w hv hw hm
  obtain ⟨m, hm⟩ := hm
  have hfix : ∀ σ ∈ B.tameField.fixingSubgroup, σ • (g ≫ i.hom.hom) = (g ≫ i.hom.hom) := by
    intro σ hσ
    rw [← Chart.Restricts.galois_comp, hg.1 σ hσ]
  have hfix' : ∀ σ ∈ B'.tameField.fixingSubgroup, σ • (g' ≫ j.hom.hom) = (g' ≫ j.hom.hom) := by
    intro σ hσ
    rw [← Chart.Restricts.galois_comp, hg.2.1 σ hσ]
  obtain ⟨a, ha, hpa, h₁, -, -, hts, hss⟩ := exists_matrixGrid ht hs f f'
  obtain ⟨c, hc, hpc, h₂, -⟩ := exists_matrixGrid ht' hs' b b'
  have he : ¬ ringChar k ∣ a * c := fun he => (hp.1.dvd_mul.mp he).elim hpa hpc
  have hG := h₁.mono (dvd_mul_right a c)
  have hG' := h₂.mono (dvd_mul_left c a)
  obtain ⟨x, y, hx, hy, htx, hty, ha⟩ := exists_approximation hp hr hC ht hv hw hfix hm
    (Nat.mul_pos ha hc) he hG hts hss
  have hc₁ := ha.carries_iff hp hr hC ht hfix he hG
  have hc₂ := (ha.transfer ht ht').carries_iff hp hr hE ht' hfix' he hG'
  obtain ⟨n, n', hk, hk', hmatch⟩ := facetPairedMove hp hr W t hC hE ht ht' h i j hi hj
    g g' hg s hs hs' f b f' b' x y hx htx hy hty ⟨m, (hc₁ m).mpr hm⟩
  have hn := (hc₁ n).mp hk
  have hn' := (hc₂ n').mp hk'
  have hlink := (hG.links hp hr hC ht hfix he hn).2
  have hlink' := (hG'.links hp hr hE ht' hfix' he hn').2
  obtain ⟨m', hm', heq⟩ := prescribed hp hr hC hE ht ht' hv hm hn hn' f b f' b'
    (inverse_transfer hs hs' hw hy htx ha.backward hlink hlink' hn hn' hk hk' f b f' b' hmatch)
  exact ⟨m, m', hm, hm', heq⟩

end Langlands.Endoscopy.Weighted.Facet
