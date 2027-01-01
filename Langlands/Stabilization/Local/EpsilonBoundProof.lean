import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.HarmonicAnalysis.TorusFourierInversion

/-! # Proof of the local epsilon estimate by restriction to finitely many traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.EpsilonBound

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Weighted BaseChange HarmonicAnalysis
open PadicTraceBound HarishChandraSchwartz Plancherel
open Langlands.Stabilization.Local.Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

private theorem summable_of_coordinates {V : Type} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V} {J : Type} [Fintype J] (n : Λ → J → ℤ)
    (hinj : Function.Injective n) (l : J → V →ₗ[ℝ] ℝ)
    (hl : ∀ i (x : Λ), l i (x : V) = (n x i : ℝ))
    (c : Λ → ℂ) (h : Schwartz.RapidlyDecreasing c) :
    Summable (fun x => ‖c x‖) := by
  let k := 2 * Fintype.card J
  obtain ⟨D, hD⟩ := h 0 0
  choose B hB using fun i => h (l i) k
  let C := |D| + ∑ i, |B i|
  have hzero (x) : ‖c x‖ ≤ C := by
    have hd := hD x
    rw [pow_zero, one_mul] at hd
    exact hd.trans ((le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hb (i) (x) : |(n x i : ℝ)| ^ k * ‖c x‖ ≤ C := by
    rw [← hl]
    exact (hB i x).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    ((TorusFourier.summable_prod_one_add_abs_sq_inv.comp_injective hinj).mul_left
      ((2 : ℝ) ^ k * C))
  change ‖c x‖ ≤ 2 ^ k * C * ∏ i, ((1 + |(n x i : ℝ)|) ^ 2)⁻¹
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀
    (Finset.prod_pos fun _ _ => by positivity), mul_comm ‖c x‖]
  suffices ∃ m : ℝ, 1 ≤ m ∧ (∀ i, |(n x i : ℝ)| ≤ m) ∧ m ^ k * ‖c x‖ ≤ C by
    obtain ⟨m, hm, hi, hbound⟩ := this
    have hp : ∏ i, (1 + |(n x i : ℝ)|) ^ 2 ≤ (2 * m) ^ k := by
      rw [show k = 2 * Fintype.card J from rfl, pow_mul, ← Finset.card_univ,
        ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      exact pow_le_pow_left₀ (by positivity) (by linarith [hi i]) 2
    apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  by_cases hs : ∀ i, |(n x i : ℝ)| ≤ 1
  · exact ⟨1, le_rfl, hs, by simpa using hzero x⟩
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => |(n x j : ℝ)|) ⟨i, Finset.mem_univ i⟩
  exact ⟨_, hi.le.trans (hj i (Finset.mem_univ _)), fun a => hj a (Finset.mem_univ _), hb j x⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem summable_height (M : SourceSpace F) (c : HeightImage M.α → ℂ)
    (h : Schwartz.RapidlyDecreasing c) : Summable (fun x => ‖c x‖) := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F M.G M.D.reductive
  let S : Submodule ℤ (rationalCharacters M.G) :=
    { carrier := {χ | characterRestrict M.α.hom χ = χ}
      zero_mem' := map_zero _
      add_mem' := fun {a b} ha hb => (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
      smul_mem' := fun z a ha => (map_zsmul _ z a).trans (congrArg (z • ·) ha) }
  let b := Module.Free.chooseBasis ℤ S
  let J := Module.Free.ChooseBasisIndex ℤ S
  let g := fun x : HeightImage M.α => x.property.choose.toMul
  let n : HeightImage M.α → J → ℤ := fun x i =>
    (rationalCharacterValuation M.G (g x)).toAdd (b i).val
  let r := -Real.log (LocalField.residueCardinality F : ℝ)
  have hr : r ≠ 0 := neg_ne_zero.mpr
    (Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)).ne'
  have hx (x : HeightImage M.α) (χ : FixedCharacter M.α) :
      x.val χ = (localHeight M.G (g x)).toAdd χ.val :=
    congrFun x.property.choose_spec.symm χ
  have he (x : HeightImage M.α) (i : J) :
      x.val (b i) = r * (n x i : ℝ) := by
    rw [hx, localHeight_apply, rationalNormLogarithm_eq_intValuation]
  let l : J → (FixedCharacter M.α → ℝ) →ₗ[ℝ] ℝ := fun i =>
    r⁻¹ • LinearMap.proj (b i : FixedCharacter M.α)
  refine summable_of_coordinates n ?_ l ?_ c h
  · intro x y hxy
    let t := fun x => ((localHeight M.G (g x)).toAdd.toIntLinearMap).comp S.subtype
    have ht : t x = t y := by
      apply b.ext
      intro i
      exact (hx x (b i)).symm.trans ((he x i).trans
        (by rw [hxy, ← he]; exact hx y (b i)))
    apply Subtype.ext
    funext χ
    rw [hx, hx]
    exact DFunLike.congr_fun ht (χ : S)
  · intro i x
    change r⁻¹ * x.val (b i) = _
    rw [he, inv_mul_cancel_left₀ hr]

private theorem vanish_component {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V] [TotallyDisconnectedSpace V]
    {B : Type} [AddCommGroup B] {D : HeightChart V B} {I : Type}
    (O : OrbitalChart D I) (q : O.almost.Q) (p : I) (hp : O.almost.eval p q = 0) (x : B) :
    O.compact.eval p (O.component x q) = 0 := by
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective q
  change O.value p (D.slice x f) = 0
  by_cases h : O.ht p = x
  · subst x
    exact hp
  have he : D.compactCut (HeightChart.point x) (D.slice x f) = D.slice x f := by
    apply Subtype.ext
    funext g
    change HeightChart.point x (D.height g) * (HeightChart.point x (D.height g) * f.val g) =
      HeightChart.point x (D.height g) * f.val g
    by_cases hg : D.height g = x <;> simp [HeightChart.point, hg]
  rw [← he, O.atHeight]
  simp [HeightChart.point, h]

variable [CharZero F]

private theorem annihilate (laws : DescentLaws.{0}) {q : (sourceChart M).almost.Q}
    (hq : Cuspidal q) {T : M.tests.Q →ₗ[ℂ] ℂ} (hT : T ∈ induced M laws)
    (x : HeightImage M.α) : T ((sourceChart M).component x q) = 0 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨N, R, hR, t, rfl⟩ := hT
    have h : R.constant laws ((sourceChart M).component x q) = 0 := by
      apply SourceRestriction.eq_of_eval (L := R.L) N.d laws.separation
      intro p
      change N.tests.eval p.val (R.constant laws _) = N.tests.eval p.val 0
      exact (R.eval laws p _).trans
        ((vanish_component (sourceChart M) q (R.L.ambient p) (hq R hR p) x).trans
          (map_zero (N.tests.eval p.val)).symm)
    exact (congrArg t h).trans (map_zero t)
  | zero => rfl
  | add _ _ _ _ a b => exact (congrArg₂ (· + ·) a b).trans (add_zero _)
  | smul z _ _ a => exact (congrArg (z • ·) a).trans (smul_zero _)

omit [CharZero F] in
private theorem common_level (q : (sourceChart M).almost.Q) :
    ∃ K : CompactOpenSubgroup (rationalPoints M.G), ∀ π : Unitary.{u} M,
      fixedVectors π.ρ K.toSubgroup = ⊥ → π.coefficients q = 0 := by
  obtain ⟨φ, rfl⟩ := (sourceChart M).almost.kernel.mkQ_surjective q
  let D := twistedHeight M.α
  obtain ⟨K, hK⟩ := D.uniform_cut φ
  refine ⟨K, fun π hπ => ?_⟩
  funext x
  let ψ := D.slice x φ
  have hi := (hK (HeightChart.point x)).2
  have hψ : ψ ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := by
    constructor
    · intro a g
      change D.cut (HeightChart.point x) φ.val (a.val * g) = D.cut (HeightChart.point x) φ.val g
      simpa only [mul_one] using hi a.val a.property 1 K.toSubgroup.one_mem g
    · intro a g
      change D.cut (HeightChart.point x) φ.val (g * a.val) = D.cut (HeightChart.point x) φ.val g
      simpa only [one_mul] using hi 1 K.toSubgroup.one_mem a.val a.property g
  have hr : ((Hecke.integratedAction M.D.dg π.ρ π.admissible.1 ψ).comp
      π.A.toLinearEquiv.toLinearMap).range ≤ (⊥ : Submodule ℂ π.V) := by
    rw [← hπ]
    rintro _ ⟨v, rfl⟩
    exact Hecke.integratedAction_mem_fixedVectors M.D.dg π.ρ π.admissible.1 hψ (π.A v)
  change ‖twistedDistribution M.D.dg π.ρ π.admissible π.A.toLinearEquiv.toLinearMap ψ‖ = 0
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ (⊥ : Submodule ℂ π.V) hr]
  have hz (t : Module.End ℂ (⊥ : Submodule ℂ π.V)) : ‖LinearMap.trace ℂ _ t‖ = 0 := by
    rw [Subsingleton.elim t 0, map_zero, norm_zero]
  exact hz _

omit [CharZero F] in
private theorem estimate (π : Unitary.{u} M) (q : (sourceChart M).almost.Q)
    (h : Summable (π.coefficients q)) (s : RealTorus (HeightImage M.α)) :
    ‖π.almost q s‖ ≤ ∑' x, π.coefficients q x := by
  let a := Schwartz.classCoefficient (sourceChart M) π.trace q
  have hn : (fun x => ‖phase x s * a x‖) = π.coefficients q := by
    funext x
    have hone : ‖phase x s‖ = 1 := by simp [phase, Complex.norm_exp]
    rw [norm_mul, hone, one_mul]
    rfl
  have hs : Summable (fun x => ‖phase x s * a x‖) := hn.symm ▸ h
  exact (norm_tsum_le_tsum_norm hs).trans_eq (congrArg tsum hn)

theorem epsilonBound : Statement.{u} := by
  intro F _ _ _ _ _ M
  refine ⟨summable_height M, ?_⟩
  intro G t L C Z _ B f laws A U Ω E q hq hred hSch
  obtain ⟨hU, hrep, hfin⟩ := hred
  obtain ⟨K, hK⟩ := common_level.{u} q
  let R := ⋃ χ ∈ U, {ρ ∈ E | Acts A χ ρ ∧ fixedVectors ρ.ρ K.toSubgroup ≠ ⊥}
  have hR : R.Finite := hU.biUnion fun χ hχ => hfin χ hχ K
  let coeff := fun π : Unitary.{u} M => π.coefficients q
  have he (π : Unitary.{u} M) (hπ : π ∈ Ω) :
      ∃ χ ∈ U, ∃ ρ ∈ E, Acts A χ ρ ∧ coeff π = coeff ρ := by
    obtain ⟨χ, hχ, _, ρ, hρ, hact, z, hz, hdiff⟩ := hrep π hπ
    refine ⟨χ, hχ, ρ, hρ, hact, ?_⟩
    funext x
    let a : M.tests.Q := (sourceChart M).component x q
    have heq : π.trace a - z * ρ.trace a = 0 := annihilate laws hq hdiff x
    change ‖π.trace a‖ = ‖ρ.trace a‖
    rw [sub_eq_zero.mp heq, norm_mul, hz, one_mul]
  have hs (π : Unitary.{u} M) (hπ : π ∈ Ω) : Summable (coeff π) := by
    obtain ⟨_, _, ρ, hρ, _, heq⟩ := he π hπ
    rw [heq]
    exact summable_height M _ (hSch ρ.trace ⟨ρ, hρ, rfl⟩)
  have hf : (coeff '' Ω).Finite := by
    apply ((hR.image coeff).insert 0).subset
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨χ, hχ, ρ, hρ, hact, heq⟩ := he π hπ
    rw [heq]
    by_cases hfix : fixedVectors ρ.ρ K.toSubgroup = ⊥
    · exact Or.inl (hK ρ hfix)
    · exact Or.inr ⟨ρ, Set.mem_biUnion hχ ⟨hρ, hact, hfix⟩, rfl⟩
  obtain ⟨c, hc⟩ := (hf.image (fun d => ∑' x, d x)).bddAbove
  refine ⟨hs, hf, max 0 c, le_max_left _ _, ?_⟩
  intro π hπ s
  exact (estimate π q (hs π hπ) s).trans
    (le_max_of_le_right (hc ⟨coeff π, ⟨π, hπ, rfl⟩, rfl⟩))

end Langlands.Stabilization.Local.EpsilonBound
