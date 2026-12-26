import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # Recovering a toral displacement from the depths of root vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SubsystemMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local instance rootsFinite : Fintype R := Fintype.ofFinite R

/-- The depth inequalities for brackets of roots and a nonnegative total depth
force the depths to be the values of a single rational toral direction. -/
theorem exists_toral_of_root_inequalities (C : Chart R P) (q : R → ℚ)
    (hopp : ∀ a b : R, D.datum.root b = -D.datum.root a → q a + q b ≤ 0)
    (hadd : ∀ a b c : R, D.datum.root c = D.datum.root a + D.datum.root b →
      q a + q b ≤ q c) (hsum : 0 ≤ ∑ a : R, q a) :
    ∃ z : ToralPoint D ℚ, ∀ a : R, z (D.datum.root a) = q a := by
  classical
  let p := C.p.toSplitPinning
  let := p.rootDatum.indexNeg
  let := Fintype.ofFinite p.rootIndex
  let Q (j : p.rootIndex) := q (C.L.index j)
  have hroot_neg (j : p.rootIndex) : p.rootDatum.root (-j) = -p.rootDatum.root j := by simp
  have hneg (j : p.rootIndex) : Q j + Q (-j) ≤ 0 := by
    apply hopp
    apply C.L.weight.injective
    rw [map_neg, C.L.root, C.L.root]
    exact hroot_neg j
  have hQ : 0 ≤ ∑ j, Q j := by
    rw [show ∑ j, Q j = ∑ a, q a from Equiv.sum_comp C.L.index q]
    exact hsum
  have htotal : ∑ j, (Q j + Q (-j)) = 0 := by
    refine le_antisymm (Finset.sum_nonpos fun j _ => hneg j) ?_
    rw [Finset.sum_add_distrib, show ∑ j, Q (-j) = ∑ j, Q j from Equiv.sum_comp (Equiv.neg _) Q]
    exact add_nonneg hQ hQ
  have hneg' (j : p.rootIndex) : Q (-j) = -Q j := by
    have h := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hneg i)).mp htotal j (Finset.mem_univ _)
    linarith
  have hle (a b c : p.rootIndex) (h : p.rootDatum.root c = p.rootDatum.root a + p.rootDatum.root b) :
      Q a + Q b ≤ Q c := by
    apply hadd
    apply C.L.weight.injective
    rw [map_add, C.L.root, C.L.root, C.L.root]
    exact h
  have heq (a b c : p.rootIndex) (h : p.rootDatum.root c = p.rootDatum.root a + p.rootDatum.root b) :
      Q c = Q a + Q b := by
    have h' := hle c (-b) a (by rw [h, hroot_neg, add_neg_cancel_right])
    rw [hneg'] at h'
    exact le_antisymm (by linarith) (hle _ _ _ h)
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property
    (Finsupp.linearCombination ℤ fun j : p.base.support => p.rootDatum.root j)
    p.base.linearIndepOn_root (Finsupp.linearCombination ℤ fun j : p.base.support => Q j)
  have hs (j : p.rootIndex) (hj : j ∈ p.base.support) : f (p.rootDatum.root j) = Q j := by
    have h := LinearMap.congr_fun hf (Finsupp.single ⟨j, hj⟩ 1)
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] using h
  have hp (j : p.rootIndex) (hj : p.base.IsPos j) : f (p.rootDatum.root j) = Q j := by
    apply hj.induction_on_add hs
    intro a b c h ha hb
    rw [h, map_add, ha, hs _ hb, heq _ _ _ h]
  refine ⟨f.comp C.L.weight.toLinearMap, fun a => ?_⟩
  obtain ⟨j, rfl⟩ := C.L.index.surjective a
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, C.L.root]
  rcases RootPairing.Base.IsPos.or_neg p.base j with hj | hj
  · exact hp _ hj
  · have hn := hp _ hj
    rw [hroot_neg, map_neg, hneg'] at hn
    exact neg_injective hn

open scoped GeometricLie
local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

/-- The toral coordinates retain depth `d`, while each root coordinate has
threshold `d - q a`. The offsets `q` can be specified one root at a time. -/
def rootBound (C : Chart R P) (q : R → ℚ) (d : ℚ) (X : Additive (lieKernel C.G K)) : Prop :=
  (∀ χ, ((d : ℝ) : WithTop ℝ) ≤ ord ((C.expand.symm X).1 χ)) ∧
  ∀ a : R, (((d - q a : ℚ) : ℝ) : WithTop ℝ) ≤ ord ((C.expand.symm X).2 a)

theorem splitBound_iff_rootBound {C : Chart R P} {q : R → ℚ} {z : ToralPoint D ℚ}
    (hz : ∀ a : R, z (D.datum.root a) = q a) (d : ℚ) (X : Additive (lieKernel C.G K)) :
    C.splitBound z d X ↔ rootBound C q d X := by
  simp only [Chart.splitBound, rootDepth, hz, rootBound]

/-- For a stable filtration, the change of offsets from any fixed position is
represented by a transport-invariant direction. On any subsystem where the
original offsets are unchanged, the direction is central. -/
theorem exists_displacement {C : Chart R P} {t : Transport R k} (ht : C.Realizes t)
    {w : ToralPoint D ℚ} (hw : t.Position w) {S : Set D.I} (h : S ⊆ R) (q : R → ℚ)
    (hopp : ∀ a b : R, D.datum.root b = -D.datum.root a → q a + q b ≤ 0)
    (hadd : ∀ a b c : R, D.datum.root c = D.datum.root a + D.datum.root b →
      q a + q b ≤ q c) (hsum : 0 ≤ ∑ a : R, q a)
    (hgal : ∀ (σ : Gal(K/F)) (d : ℚ) (X : Additive (lieKernel C.G K)),
      rootBound C q d (σ • X) ↔ rootBound C q d X)
    (hsub : ∀ a : S, q (Set.inclusion h a) = w (D.datum.root a)) :
    ∃ c : ToralPoint D ℚ, (∀ τ χ, c (t.weight τ χ) = c χ) ∧
      (∀ a : S, c (D.datum.root a) = 0) ∧ t.Position (w + c) ∧
      (∀ a : R, (w + c) (D.datum.root a) = q a) ∧
      ∀ d X, C.splitBound (w + c) d X ↔ rootBound C q d X := by
  classical
  obtain ⟨z, hz⟩ := exists_toral_of_root_inequalities C q hopp hadd hsum
  have hp : t.Position z := ht.position_iff.mpr fun σ d X =>
    (splitBound_iff_rootBound hz d _).trans ((hgal σ d X).trans (splitBound_iff_rootBound hz d X).symm)
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let := Fintype.ofFinite H
  let c : ToralPoint D ℚ :=
    ∑ g : H, (Fintype.card H : ℚ)⁻¹ • (z - w).comp (g.val : D.X ≃ₗ[ℤ] D.X).toLinearMap
  have hc (x : D.X) : c x = ∑ g : H, (Fintype.card H : ℚ)⁻¹ * (z - w) (g.val x) := by
    simp [c]
  have hfix (τ : TameOperator k) (x : D.X) : c (t.weight τ x) = c x := by
    have hmem : t.weight τ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩
    rw [hc, hc]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t.weight τ, hmem⟩ : H))
      (fun g : H => (Fintype.card H : ℚ)⁻¹ * (z - w) (g.val x))
  have hroot (a : R) : (w + c) (D.datum.root a) = q a := by
    have he (g : H) : (z - w) (g.val (D.datum.root a)) = (z - w) (D.datum.root a) := by
      have hg : g.val ∈ (H : Set (D.X ≃ₗ[ℤ] D.X)) := g.property
      rw [hH] at hg
      obtain ⟨τ, hτ⟩ := hg
      rw [← hτ, t.root, LinearMap.sub_apply, LinearMap.sub_apply]
      linarith [hp τ a, hw τ a]
    rw [LinearMap.add_apply, hc, ← hz a]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul, LinearMap.sub_apply]
    abel
  refine ⟨c, hfix, fun a => ?_, position_add hw hfix, hroot, splitBound_iff_rootBound hroot⟩
  have ha := hroot (Set.inclusion h a)
  rw [hsub, LinearMap.add_apply] at ha
  exact add_left_cancel (ha.trans (add_zero _).symm)

end Langlands.Endoscopy.Weighted.Facet.SubsystemMotion
