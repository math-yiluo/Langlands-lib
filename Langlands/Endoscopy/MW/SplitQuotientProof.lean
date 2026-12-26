import Langlands.Endoscopy.MW.SplitQuotient
import Langlands.Endoscopy.MW.CenterQuotientProof
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Comparison of the root and coroot orbit determinants -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Weighted
open scoped TensorProduct

variable {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

private def rootQ (H : BasedDatum.{0,0,0}) (i : H.I) : H.XQ :=
  ratMap H.X (H.datum.root i)

private def weights (H : BasedDatum.{0,0,0}) :
    basedAutomorphisms H.datum H.base →* (H.XQ ≃ₗ[ℚ] H.XQ) where
  toFun a := a.val.weightEquiv.baseChange ℤ ℚ _ _
  map_one' := by
    change (RootPairing.Equiv.weightEquiv (1 : H.datum.Aut)).baseChange ℤ ℚ _ _ = _
    apply LinearEquiv.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' a b := by
    rw [← LinearEquiv.baseChange_mul, Subgroup.coe_mul, RootPairing.Equiv.mul_eq_comp,
      RootPairing.Equiv.weightEquiv_comp_toLin, RootPairing.Equiv.weightEquiv_mul]

private theorem weights_root (a : basedAutomorphisms H.datum H.base) (i : H.I) :
    weights H a (rootQ H i) = rootQ H (a.val.indexEquiv i) := by
  change (1 : ℚ) ⊗ₜ[ℤ] a.val.weightEquiv (H.datum.root i) = _
  rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply]
  rfl

/-- Extend simple values by divisibility, then average over the finite action. -/
private theorem real_extension [Finite Γ] (ρ : Γ →* basedAutomorphisms H.datum H.base)
    (b : H.I → ℝ) (hb : ∀ γ i, i ∈ H.simple → b ((ρ γ).val.indexEquiv i) = b i) :
    ∃ f : RealCocharacters H, (∀ γ x, f (weights H (ρ γ) x) = f x) ∧
      ∀ i ∈ H.simple, f (rootQ H i) = b i := by
  let := Fintype.ofFinite Γ
  let : DivisibleBy ℝ ℤ := divisibleByIntOfCharZero
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (Finsupp.linearCombination ℤ fun i : H.base.support => H.datum.root i)
    H.base.linearIndepOn_root (Finsupp.linearCombination ℤ fun i => b i.val)
  let l := g.liftBaseChange ℚ
  have hl (i) (hi : i ∈ H.simple) : l (rootQ H i) = b i := by
    change g.liftBaseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] H.datum.root i) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] using
      LinearMap.congr_fun hg (Finsupp.single ⟨i, hi⟩ 1)
  let f : RealCocharacters H := (Fintype.card Γ : ℝ)⁻¹ •
    ∑ γ, l.comp (weights H (ρ γ)).toLinearMap
  have hf (x : H.XQ) : f x = (Fintype.card Γ : ℝ)⁻¹ *
      ∑ γ, l (weights H (ρ γ) x) := by simp [f, LinearMap.sum_apply]
  refine ⟨f, ?_, ?_⟩
  · intro σ x
    rw [hf, hf]
    congr 1
    simpa only [Equiv.coe_mulRight, map_mul, LinearEquiv.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight σ) (fun γ => l (weights H (ρ γ) x))
  · intro i hi
    have he (γ : Γ) : l (weights H (ρ γ) (rootQ H i)) = b i := by
      rw [weights_root, hl _ (((ρ γ).property i).mp hi), hb γ i hi]
    have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hf]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

namespace StandardLevi
variable (M : StandardLevi H Γ)

private theorem value_invariant (v : M.realSpace) (γ : Γ) (i : H.I) :
    realFrame H v.val (rootQ H ((M.ρ γ).val.indexEquiv i)) =
      realFrame H v.val (rootQ H i) := by
  rw [← weights_root]
  exact v.property.2 γ _

theorem realValues_mk (v : M.realSpace) (i : ↥(H.simple \ M.J)) :
    M.realValues v (Quotient.mk M.orbitRel i) =
      realFrame H v.val (ratMap H.X (H.datum.root i)) := by
  obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk M.orbitRel i))
  exact (M.value_invariant v γ _).symm.trans (congrArg
    (fun j => realFrame H v.val (rootQ H j)) hγ)

theorem realValues_ker : LinearMap.ker M.realValues = M.globalSpace := by
  apply Submodule.ext
  intro v
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨?_, v.property.2⟩
    rintro _ ⟨i, hi, rfl⟩
    by_cases hj : i ∈ M.J
    · exact v.property.1 _ ⟨i, hj, rfl⟩
    let j : ↥(H.simple \ M.J) := ⟨i, hi, hj⟩
    exact (M.realValues_mk v j).symm.trans (congrFun h _)
  · intro h
    funext o
    exact h.1 _ ⟨o.out.val, o.out.property.1, rfl⟩

theorem realValues_surjective [Finite Γ] : Function.Surjective M.realValues := by
  classical
  intro v
  let b (i : H.I) := if h : i ∈ H.simple \ M.J then
    v (Quotient.mk M.orbitRel ⟨i, h⟩) else 0
  have hJ (i) (hi : i ∈ M.J) : b i = 0 := dite_eq_right fun h => h.2 hi
  have hb (γ : Γ) (i) (hi : i ∈ H.simple) : b ((M.ρ γ).val.indexEquiv i) = b i := by
    by_cases h : i ∈ M.J
    · rw [hJ _ ((M.stable γ i).mp h), hJ i h]
    have hj : (M.ρ γ).val.indexEquiv i ∈ H.simple \ M.J :=
      ⟨((M.ρ γ).property i).mp hi, mt (M.stable γ i).mpr h⟩
    dsimp only [b]
    rw [dite_eq_left hj, dite_eq_left (show i ∈ H.simple \ M.J from ⟨hi, h⟩)]
    symm
    exact congrArg v (Quotient.sound ⟨γ, rfl⟩)
  obtain ⟨f, hf, he⟩ := real_extension M.ρ b hb
  obtain ⟨u, rfl⟩ := (realFrame H).surjective f
  have hu : u ∈ M.realSpace := by
    refine ⟨?_, hf⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (he i (M.subset hi)).trans (hJ i hi)
  refine ⟨⟨u, hu⟩, funext fun o => ?_⟩
  exact (he o.out.val o.out.property.1).trans
    ((dite_eq_left o.out.property).trans (congrArg v (Quotient.out_eq o)))

end StandardLevi

namespace LeviTwist
variable {M : StandardLevi H Γ} (t : LeviTwist M)

private theorem rotate_apply (v : M.realSpace) (x : H.XQ) :
    realFrame H (t.rotate v).val x = realFrame H v.val (weights H (t.θ⁻¹) x) := by
  change realFrame H ((realFrame H).symm ((realFrame H v.val).comp
    (weights H (t.θ⁻¹)).toLinearMap)) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem realValues_rotate (v : M.realSpace) (o : M.Orbits) :
    M.realValues (t.rotate v) o = M.realValues v (t.perm.symm o) := by
  obtain ⟨o, rfl⟩ := t.perm.surjective o
  rw [Equiv.symm_apply_apply]
  induction o using Quotient.inductionOn with
  | _ i =>
    change M.realValues (t.rotate v) (Quotient.mk M.orbitRel (t.omitted i)) = _
    rw [M.realValues_mk, M.realValues_mk, t.rotate_apply]
    change realFrame H v.val (weights H (t.θ⁻¹) (rootQ H (t.θ.val.indexEquiv i))) = _
    rw [← weights_root, map_inv]
    exact congrArg (realFrame H v.val) ((weights H t.θ).symm_apply_apply _)

/-- A tuple fixed by the twist lifts to a fixed cocharacter. -/
private theorem lift_fixed [Finite Γ] (v : M.realSpace)
    (hv : M.realValues v = M.realValues (t.rotate v)) :
    ∃ u, t.rotate u = u ∧ M.realValues u = M.realValues v := by
  let b (i : H.I) := realFrame H v.val (rootQ H i)
  have hθ (i) (hi : i ∈ H.simple) : b (t.θ.val.indexEquiv i) = b i := by
    by_cases h : i ∈ M.J
    · exact (v.property.1 _ ⟨_, (t.stable i).mp h, rfl⟩).trans
        (v.property.1 _ ⟨_, h, rfl⟩).symm
    let j : ↥(H.simple \ M.J) := ⟨i, hi, h⟩
    have e := congrFun hv (t.perm (Quotient.mk M.orbitRel j))
    rw [t.realValues_rotate, Equiv.symm_apply_apply, M.realValues_mk] at e
    exact (M.realValues_mk v (t.omitted j)).symm.trans e
  have hp (n : ℕ) (i) (hi : i ∈ H.simple) : b ((t.θ ^ n).val.indexEquiv i) = b i := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      exact (hθ _ (((t.θ ^ n).property i).mp hi)).trans ih
  let : Finite (Subgroup.zpowers t.θ) := Finite.of_equiv _ (finEquivZPowers t.finite)
  let ρ := M.ρ.noncommCoprod (Subgroup.zpowers t.θ).subtype (by
    intro γ x
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
    change Commute (M.ρ γ) x.val
    rw [← hn]
    exact ((t.commute γ).zpow_left n).symm)
  have hρ (x) (i) (hi : i ∈ H.simple) : b ((ρ x).val.indexEquiv i) = b i := by
    obtain ⟨n, hn⟩ := t.finite.mem_powers_iff_mem_zpowers.mpr x.2.property
    change b ((M.ρ x.1).val.indexEquiv (x.2.val.val.indexEquiv i)) = b i
    rw [← hn]
    exact (M.value_invariant v x.1 _).trans (hp n i hi)
  obtain ⟨f, hf, he⟩ := real_extension ρ b hρ
  obtain ⟨u, rfl⟩ := (realFrame H).surjective f
  have hu : u ∈ M.realSpace := by
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      exact (he i (M.subset hi)).trans (v.property.1 _ ⟨i, hi, rfl⟩)
    · intro γ x
      have e := hf (γ, 1) x
      change realFrame H u (weights H (M.ρ γ * 1) x) = _ at e
      rw [mul_one] at e
      exact e
  refine ⟨⟨u, hu⟩, ?_, funext fun o => he o.out.val o.out.property.1⟩
  apply Subtype.ext
  apply (realFrame H).injective
  apply LinearMap.ext
  intro x
  rw [t.rotate_apply]
  have e := hf (1, ⟨t.θ⁻¹, (Subgroup.zpowers t.θ).inv_mem (Subgroup.mem_zpowers _)⟩) x
  change realFrame H u (weights H (M.ρ 1 * t.θ⁻¹) x) = _ at e
  rw [map_one, one_mul] at e
  exact e

end LeviTwist

/-- The action on lattice coefficients and the action on simple values
use inverse permutations. Relabel the orbits by a conjugating permutation. -/
private theorem orbit_coordinates {I : Type} [Finite I] (σ : Equiv.Perm I) :
    let d : Module.End ℤ (I →₀ ℤ) := LinearMap.id - (Finsupp.domLCongr σ.symm).toLinearMap
    ∃ e : (ℝ ⊗[ℤ] (I →₀ ℤ)) ≃ₗ[ℝ] (I → ℝ),
      ∀ x i, e (d.baseChange ℝ x) i = e x i - e x (σ.symm i) := by
  classical
  intro d
  let := Fintype.ofFinite I
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr
    (Equiv.Perm.cycleType_inv σ))
  have hc' (i : I) : σ (c i) = c (σ.symm i) :=
    DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp hc).symm i
  let e := (TensorProduct.finsuppScalarRight ℤ ℝ ℝ I).trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ I).trans (LinearEquiv.funCongrLeft ℝ ℝ c))
  have he (r : ℝ) (v : I →₀ ℤ) (i : I) : e (r ⊗ₜ[ℤ] v) i = v (c i) • r :=
    TensorProduct.finsuppScalarRight_apply_tmul_apply r v (c i)
  refine ⟨e, fun x i => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, hx, hy]
    abel
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, he, he, he]
    change (v (c i) - v (σ (c i))) • r = _
    rw [hc', sub_smul]

section Moving
variable {X : Type} [AddCommGroup X] (d : Module.End ℤ X)

private theorem range_surjective : Function.Surjective (d.rangeRestrict.baseChange ℝ) := by
  apply LinearMap.baseChange_surjective
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

private theorem range_zero (x : ℝ ⊗[ℤ] X) :
    d.rangeRestrict.baseChange ℝ x = 0 ↔ d.baseChange ℝ x = 0 := by
  have h : Function.Injective ((LinearMap.range d).subtype.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  rw [← h.eq_iff, map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

private theorem range_intertwines (x : ℝ ⊗[ℤ] X) :
    d.rangeRestrict.baseChange ℝ (d.baseChange ℝ x) =
      (TorusIndex.moving d).baseChange ℝ (d.rangeRestrict.baseChange ℝ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  rfl

end Moving

namespace LeviTwist
variable {M : StandardLevi H Γ} (t : LeviTwist M)

private theorem removed_iff [Finite Γ] (v : M.realSpace) :
    v ∈ t.removed ↔ M.realValues v = M.realValues (t.rotate v) := by
  unfold removed
  rw [← M.realValues_ker, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw
    rw [LinearMap.mem_ker] at hu
    have h : M.realValues (t.rotate u) = 0 := by
      funext o
      rw [t.realValues_rotate, hu]; rfl
    rw [map_add, map_add, map_add, hu, h, ← hw]
  · intro hv
    obtain ⟨w, hw, he⟩ := t.lift_fixed v hv
    refine ⟨w, LinearMap.mem_ker.mpr ?_, v - w, LinearMap.mem_ker.mpr ?_,
      add_sub_cancel _ _⟩
    · rw [LinearMap.sub_apply, LinearMap.id_apply, hw, sub_self]
    · rw [map_sub, he, sub_self]

private theorem real_quotient [Finite Γ] :
    ∃ e : (M.realSpace ⧸ t.removed) ≃ₗ[ℝ] ℝ ⊗[ℤ] LinearMap.range t.delta,
      ∀ v, e (t.removed.mkQ (v - t.rotate v)) =
        (TorusIndex.moving t.delta).baseChange ℝ (e (t.removed.mkQ v)) := by
  obtain ⟨c, hc⟩ := orbit_coordinates t.perm
  let p := c.symm.toLinearMap.comp M.realValues
  have hp : Function.Surjective p := c.symm.surjective.comp M.realValues_surjective
  have ep (v) : c (p v) = M.realValues v := c.apply_symm_apply _
  have he (v) : p (v - t.rotate v) = t.delta.baseChange ℝ (p v) := by
    apply c.injective
    funext o
    rw [ep, delta, hc, ep, map_sub, Pi.sub_apply, t.realValues_rotate]
  let q := (t.delta.rangeRestrict.baseChange ℝ).comp p
  have hq : Function.Surjective q := (range_surjective t.delta).comp hp
  have hk : t.removed = LinearMap.ker q := by
    apply Submodule.ext
    intro v
    rw [t.removed_iff, LinearMap.mem_ker, LinearMap.comp_apply, range_zero, ← he,
      ← c.injective.eq_iff, ep, map_zero, map_sub, sub_eq_zero]
  let e := (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)
  have eq (v) : e (t.removed.mkQ v) = t.delta.rangeRestrict.baseChange ℝ (p v) := rfl
  refine ⟨e, fun v => ?_⟩
  rw [eq, eq, he, range_intertwines]

end LeviTwist

theorem splitQuotient : SplitQuotientStatement := by
  intro H Γ _ _ M t
  obtain ⟨e, he⟩ := t.real_quotient
  let D := (TorusIndex.moving t.delta).baseChange ℝ
  let d := e.symm.toLinearMap.comp (D.comp e.toLinearMap)
  have hd (x) : e (d x) = D (e x) := e.apply_symm_apply _
  obtain ⟨_, _, hs, hf, hn⟩ := centerQuotient H Γ M t
  refine ⟨M.realValues_surjective, M.realValues_ker, t.realValues_rotate, d, ?_,
    ⟨e, hd⟩, hs, hf, ?_⟩
  · intro v
    apply e.injective
    exact (hd _).trans (he v).symm
  · exact hn.trans (congrArg abs (LinearMap.det_conj D e.symm)).symm

end Langlands.Endoscopy.MW
