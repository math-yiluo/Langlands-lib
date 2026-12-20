import Langlands.Endoscopy.Weighted.PinnedCell
import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.Weighted.KostantNormalization
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Descent of the unipotent orbit of a regular pinned element -/

noncomputable section
universe u v w t

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open TwistedConjugacy
open scoped GeometricLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KostantChart

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {z : RegularCartan p}
    {Γ : Type t} [Group Γ] {B : Type v} [Group B] [MulDistribMulAction Γ B]
    {X : Type w} [MulAction Γ X] [MulAction B X]
    (D : KostantChart Γ B X z) {c : p.base.support → ℤ} (r : KostantRootMaps p c)

/-- Geometric points of the positive radical in the original coordinates. -/
def radical : Subgroup B := (kostantUPlus p).comap D.group.toMonoidHom

/-- The orbit in the coefficient chart, without the choice of a section. -/
def cell (x : X) : Prop := InPinnedCell p r.lowering z.vector (D.lie x)

theorem cell_smul {g : B} (hg : g ∈ D.radical) {x : X} (hx : D.cell r x) :
    D.cell r (g • x) := by
  obtain ⟨a, ha, he⟩ := hx
  refine ⟨D.group g * a, (kostantUPlus p).mul_mem hg ha, ?_⟩
  rw [D.act, map_mul (adjoint G K), Module.End.mul_apply, he]

variable (h : PinnedCellStatement.{u}) (hw : IsUnit (Nat.card p.rootDatum.weylGroup : K))
    (hc : ∀ a, IsUnit (c a : K))
include h hw hc

/-- Simple transitivity in the original coordinates. -/
theorem unique_move {x y : X} (hx : D.cell r x) (hy : D.cell r y) :
    ∃! g, g ∈ D.radical ∧ g • x = y := by
  obtain ⟨a, ⟨ha, he⟩, hu⟩ := h.unique_between hw hc r z hx hy
  refine ⟨D.group.symm a, ⟨?_, D.lie.injective ?_⟩, ?_⟩
  · change D.group (D.group.symm a) ∈ kostantUPlus p
    rwa [MulEquiv.apply_symm_apply]
  · rw [D.act, MulEquiv.apply_symm_apply, he]
  · rintro g ⟨hg, hgx⟩
    apply D.group.injective
    rw [MulEquiv.apply_symm_apply]
    exact hu _ ⟨hg, by rw [← D.act, hgx]⟩

variable [SMulDistribClass Γ B X]

/-- The unique positive unipotent transporter between fixed points is fixed. -/
theorem fixed_move (x y : MulAction.fixedPoints Γ X) (hx : D.cell r x.val) (hy : D.cell r y.val) :
    ∃! g, g ∈ D.radical ∧ (∀ σ : Γ, σ • g = g) ∧ g • x.val = y.val := by
  obtain ⟨g, ⟨hg, hxy⟩, hu⟩ := D.unique_move r h hw hc hx hy
  refine ⟨g, ⟨hg, ?_, hxy⟩, fun a ha => hu a ⟨ha.1, ha.2.2⟩⟩
  intro σ
  refine hu _ ⟨D.plus σ g hg, ?_⟩
  have he := congrArg (fun v : X => σ • v) hxy
  change σ • (g • x.val) = σ • y.val at he
  rwa [smul_distrib_smul, x.property σ, y.property σ] at he

/-- The unique maps from each conjugate back to the chosen origin form a
locally constant left cocycle. -/
theorem descent_cocycle [TopologicalSpace Γ] (x : X) (hx : D.cell r x)
    (hs : ∀ σ : Γ, D.cell r (σ • x)) (hl : IsLocallyConstant (fun σ : Γ => σ • x)) :
    ∃ m : Cocycle Γ B, IsLocallyConstant m.val ∧
      ∀ σ, m.val σ ∈ D.radical ∧ m.val σ • (σ • x) = x := by
  have he := fun σ => D.unique_move r h hw hc (hs σ) hx
  choose m hm hu using he
  have hmul (σ τ : Γ) : m (σ * τ) = m σ * σ • m τ := by
    refine (hu _ _ ⟨D.radical.mul_mem (hm σ).1 (D.plus σ _ (hm τ).1), ?_⟩).symm
    rw [mul_smul, mul_smul, ← smul_distrib_smul, (hm τ).2, (hm σ).2]
  refine ⟨⟨m, hmul⟩, ?_, hm⟩
  change IsLocallyConstant m
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [hl.eventually_eq σ] with τ heq
  exact hu σ _ ⟨(hm τ).1, by rw [← show τ • x = σ • x from heq, (hm τ).2]⟩

end KostantChart

local instance affineChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Discreteness of the geometric Lie action and vanishing of first
Galois cohomology of the positive unipotent radical. -/
def PinnedRadicalStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M),
    (∀ σ : Gal(K/F), KostantGalois.PreservesPinning σ P) →
    (∀ x : Additive (lieKernel M K), IsLocallyConstant (fun σ : Gal(K/F) => σ • x)) ∧
    let U := (kostantUPlus P.toSplitPinning).comap
      (Lie.affineBaseChangeEquiv F K M K).symm.toMonoidHom
    ∀ m : Cocycle (Gal(K/F)) (GeometricLie.Points K M), IsLocallyConstant m.val →
      (∀ σ, m.val σ ∈ U) → ∃ g ∈ U, ∀ σ, m.val σ = g⁻¹ * σ • g

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] {P : GaloisPinningData F K M}
    {z : RegularCartan P.toSplitPinning}
    (D : KostantChart (Gal(K/F)) (GeometricLie.Points K M) (Additive (lieKernel M K)) z)
    {c : P.base.support → ℤ} (r : KostantRootMaps P.toSplitPinning c)

/-- Descent requires only that each Galois translate of the origin have
the same lowering element and a Weyl-translated Cartan part. -/
theorem PinnedRadicalStatement.descend (hU : PinnedRadicalStatement.{u})
    (h : PinnedCellStatement.{u}) (hp : ∀ σ : Gal(K/F), KostantGalois.PreservesPinning σ P)
    (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K)) (hc : ∀ a, IsUnit (c a : K))
    (hD : D.group = (Lie.affineBaseChangeEquiv F K M K).symm)
    (hs : ∀ σ : Gal(K/F), ∃ z' : RegularCartan P.toSplitPinning,
      D.lie (σ • D.lie.symm (z.vector + r.lowering)) = z'.vector + r.lowering ∧
      ∃ w, z'.x = z.x.comp (toralAction K P.rootDatum w)) :
    ∃ y : RationalLie.Space M, D.cell r (GeometricLie.extend K M y).val := by
  let x := D.lie.symm (z.vector + r.lowering)
  have hx : D.cell r x := by
    refine ⟨1, (kostantUPlus _).one_mem, ?_⟩
    rw [map_one, Module.End.one_apply, show D.lie x = _ from D.lie.apply_symm_apply _]
  have hσ (σ : Gal(K/F)) : D.cell r (σ • x) := by
    obtain ⟨z', he, ht⟩ := hs σ
    change InPinnedCell _ _ _ (D.lie (σ • D.lie.symm _))
    rw [he]
    obtain ⟨u, hu, -⟩ := ((h K _ _ hw c hc).2 r z).2 z' ht
    exact ⟨u, hu⟩
  obtain ⟨hl, hv⟩ := hU F K M P hp
  obtain ⟨m, hm, hm'⟩ := D.descent_cocycle r h hw hc x hx hσ (hl x)
  unfold KostantChart.radical at hm'
  rw [hD] at hm'
  obtain ⟨g, hg, he⟩ := hv m hm (fun σ => (hm' σ).1)
  have hfix (σ : Gal(K/F)) : σ • (g • x) = g • x := by
    have ht := (hm' σ).2
    rw [he, mul_smul, inv_smul_eq_iff] at ht
    rwa [smul_distrib_smul]
  obtain ⟨y, hy⟩ := (GeometricLie.fixedEquiv K M).surjective ⟨g • x, hfix⟩
  refine ⟨y, ?_⟩
  change D.cell r ((GeometricLie.fixedEquiv K M) y).val
  rw [hy]
  exact D.cell_smul r (g := g) (by unfold KostantChart.radical; rw [hD]; exact hg) hx

/-- All rational points in the cell belong to a single rational Levi orbit. -/
theorem KostantChart.rational_move [IsAffine M.X.left]
    (h : PinnedCellStatement.{u}) (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K))
    (hc : ∀ a, IsUnit (c a : K)) {y y' : RationalLie.Space M}
    (hy : D.cell r (GeometricLie.extend K M y).val)
    (hy' : D.cell r (GeometricLie.extend K M y').val) :
    ∃ a : rationalPoints M, a • y = y' := by
  obtain ⟨g, ⟨-, hg, he⟩, -⟩ := D.fixed_move r h hw hc
    (GeometricLie.extend K M y) (GeometricLie.extend K M y') hy hy'
  obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K M g).mpr hg
  refine ⟨(AffineWeil.sectionsCoeffEquiv F M).symm b, ?_⟩
  apply Lie.lieKernelMapLinear_base_injective F K M
  change (GeometricLie.extend K M (_ • y)).val = (GeometricLie.extend K M y').val
  rw [GeometricLie.extend_smul, MulEquiv.apply_symm_apply, hb, he]

end Langlands.Endoscopy.Weighted
