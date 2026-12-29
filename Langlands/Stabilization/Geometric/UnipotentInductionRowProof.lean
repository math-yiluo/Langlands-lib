import Langlands.Stabilization.Geometric.UnipotentInductionRow
import Langlands.Stabilization.Geometric.UnipotentLabelEquivalenceProof
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinatesProof
import Langlands.Stabilization.Geometric.UnipotentInductionProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Recognition of the measured induction matrix on constant terms -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

section LinearAlgebra

variable {B : Type t} [Fintype B] {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem tuple_row (ψ : (B → ℂ) →ₗ[ℂ] ℂ) :
    ∃ b : B → ℂ, ∀ c, ψ c = ∑ x, b x * c x := by
  refine ⟨fun x => ψ (fun y => if x = y then 1 else 0), fun c => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]

/-- If only the zero row annihilates the image, all tuples can be interpolated linearly. -/
private theorem section_of_unique_zero_row (R : V →ₗ[ℂ] B → ℂ)
    (h : ∀ b : B → ℂ, (∀ f, 0 = ∑ x, b x * R f x) → ∀ x, b x = 0) :
    ∃ L : (B → ℂ) →ₗ[ℂ] V, ∀ c, R (L c) = c := by
  have hs : Function.Surjective R := by
    apply LinearMap.dualMap_injective_iff.mp
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ψ hψ
    obtain ⟨b, hb⟩ := tuple_row ψ
    have hz := h b fun f => (DFunLike.congr_fun hψ f).symm.trans (hb (R f))
    exact LinearMap.ext fun c => by simp [hb, hz]
  obtain ⟨L, hL⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨L, LinearMap.congr_fun hL⟩

/-- Subtract an interpolant to obtain a test in the common kernel. -/
private theorem test_of_no_row (R : V →ₗ[ℂ] B → ℂ) (L : (B → ℂ) →ₗ[ℂ] V)
    (hL : ∀ c, R (L c) = c) (φ : V →ₗ[ℂ] ℂ)
    (h : ¬ ∃ b : B → ℂ, ∀ f, φ f = ∑ x, b x * R f x) :
    ∃ f, R f = 0 ∧ φ f = 1 := by
  have hf : ¬ ∀ f, φ f = φ (L (R f)) := by
    intro he
    obtain ⟨b, hb⟩ := tuple_row (φ.comp L)
    exact h ⟨b, fun f => (he f).trans (hb (R f))⟩
  obtain ⟨f, hf⟩ := not_forall.mp hf
  let d := f - L (R f)
  have hd : φ d ≠ 0 := by simpa [d, sub_ne_zero] using hf
  refine ⟨(φ d)⁻¹ • d, ?_, ?_⟩
  · rw [map_smul, show R d = 0 by simp [d, hL], smul_zero]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hd]

end LinearAlgebra

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B)

omit [Fintype B] in
/-- The measured labels realize the inverse of the rational label equivalence. -/
private theorem label_range (K : ∀ i, Levels (A.G.component i).G)
    (hK : ∀ i, HyperspecialOutside A.V (K i))
    (E : B ≃ ↥(A.G.rationalUnipotentLabels A.V))
    (hE : ∀ x, (E x).val = (P.rep x).unipotentFactorClass) :
    Function.Injective (fun x => A.D.orbital (P.rep x).orbitalClass) ∧
    ∀ e ∈ A.D.Γunip, (∃ x, A.D.orbital (P.rep x).orbitalClass = e) ↔ e ∈ A.D.Γell := by
  obtain ⟨U, hU⟩ := (unipotentLabelEquivalence A.D).2 K hK
  let e : B ≃ ↥A.D.ΓellUnip := E.trans U.symm
  have he (x : B) : A.D.orbital (P.rep x).orbitalClass = (e x).val := by
    have hell := (unipotentClass A.D K hK _ (P.unip x)).2.1
    let j : ↥A.D.ΓellUnip := ⟨_, hell, P.unip x⟩
    have hj : U j = E x := Subtype.ext (((hU j).2 (P.rep x) rfl).trans (hE x).symm)
    exact congrArg Subtype.val (U.eq_symm_apply.mpr hj)
  constructor
  · intro x y h
    exact e.injective (Subtype.ext ((he x).symm.trans (h.trans (he y))))
  intro j hj
  constructor
  · rintro ⟨x, rfl⟩
    rw [he]
    exact (e x).property.1
  · intro hell
    obtain ⟨x, hx⟩ := e.surjective ⟨j, hell, hj⟩
    exact ⟨x, (he x).trans (congrArg Subtype.val hx)⟩

/-- A measured row has one summand at each elliptic unipotent label and none elsewhere. -/
private theorem coordinates_iff
    (hi : Function.Injective fun x => A.D.orbital (P.rep x).orbitalClass)
    (hr : ∀ e ∈ A.D.Γunip, (∃ x, A.D.orbital (P.rep x).orbitalClass = e) ↔ e ∈ A.D.Γell)
    (b : B → ℂ) (d : A.D.Γ → ℂ) :
    (∀ e ∈ A.D.Γunip, d e = ∑ x, b x * P.coord e x) ↔
      (∀ e ∈ A.D.Γunip, e ∉ A.D.Γell → d e = 0) ∧
      ∀ x, b x = d (A.D.orbital (P.rep x).orbitalClass) / (P.ratio x : ℂ) := by
  have heq (x : B) : (∑ y, b y * P.coord (A.D.orbital (P.rep x).orbitalClass) y) =
      b x * (P.ratio x : ℂ) := by
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp [DistributionBasis.UnipotentLifts.coord]
    · intro y _ h
      have hn : A.D.orbital (P.rep y).orbitalClass ≠ A.D.orbital (P.rep x).orbitalClass :=
        fun he => h (hi he)
      simp [DistributionBasis.UnipotentLifts.coord, hn]
  have hz (e) (he : e ∈ A.D.Γunip) (hn : e ∉ A.D.Γell) : (∑ x, b x * P.coord e x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : A.D.orbital (P.rep x).orbitalClass ≠ e := fun h => hn ((hr e he).mp ⟨x, h⟩)
    simp [DistributionBasis.UnipotentLifts.coord, hx]
  constructor
  · intro h
    refine ⟨fun e he hn => (h e he).trans (hz e he hn), fun x => ?_⟩
    exact (eq_div_iff (P.ratio x).ne_zero).mpr ((h _ (P.unip x)).trans (heq x)).symm
  · rintro ⟨h, hc⟩ e he
    by_cases hell : e ∈ A.D.Γell
    · obtain ⟨x, rfl⟩ := (hr e he).mpr hell
      exact ((eq_div_iff (P.ratio x).ne_zero).mp (hc x)).symm.trans (heq x).symm
    · exact (h e he hell).trans (hz _ he hell).symm

/-- Compare a distribution on the identity part with a row of measured evaluations. -/
private theorem expansion_iff
    (hi : Function.Injective fun x => A.D.orbital (P.rep x).orbitalClass)
    (hr : ∀ e ∈ A.D.Γunip, (∃ x, A.D.orbital (P.rep x).orbitalClass = e) ↔ e ∈ A.D.Γell)
    (p : A.ζ.Part A.V) (hp : A.ζ.IsUnipotentPart A.V p) (d : A.D.U p)
    (c : A.D.Γ → ℂ) (hc : ∀ j, (A.D.A p).repr d j = c ⟨p, j⟩) (b : B → ℂ) :
    (∀ f, d.val f = ∑ x, b x * OrbitalLift.value (P.measure x) f) ↔
      (∀ e ∈ A.D.Γunip, e ∉ A.D.Γell → c e = 0) ∧
      ∀ x, b x = c (A.D.orbital (P.rep x).orbitalClass) / (P.ratio x : ℂ) := by
  rw [(unipotentMeasureCoordinates.{u,v,w,r,t} P b p hp).1 d, ← coordinates_iff P hi hr b c]
  constructor
  · rintro h ⟨q, j⟩ he
    have eq : q = p := ((A.D.mem_Γunip_iff_part _).mp he).unique hp
    subst q
    exact (hc j).symm.trans (h j)
  · exact fun h j => (hc j).trans (h ⟨p, j⟩ ((A.D.mem_Γunip_iff_part _).mpr hp))

/-- Pass between the projection of induction to the identity part and evaluation on all constant terms. -/
private theorem row_iff
    (hi : Function.Injective fun x => A.D.orbital (P.rep x).orbitalClass)
    (hr : ∀ e ∈ A.D.Γunip, (∃ x, A.D.orbital (P.rep x).orbitalClass = e) ↔ e ∈ A.D.Γell)
    (I : LeviInduction A) (μ : I.M.D.Γ) (z : ℂ)
    (p : A.ζ.Part A.V) (hp : A.ζ.IsUnipotentPart A.V p)
    (heval : ∀ f g, I.constantTerm f g → (z • I.indΓ μ p).val f = z * I.M.D.invariant μ g)
    (b : B → ℂ) :
    (∀ f g, I.constantTerm f g → z * I.M.D.invariant μ g =
        ∑ x, b x * OrbitalLift.value (P.measure x) f) ↔
      (∀ e ∈ A.D.Γunip, e ∉ A.D.Γell → z * I.resΓ e μ = 0) ∧
      ∀ x, b x = z * I.resΓ (A.D.orbital (P.rep x).orbitalClass) μ / (P.ratio x : ℂ) := by
  have h := expansion_iff P hi hr p hp (z • I.indΓ μ p) (fun e => z * I.resΓ e μ)
    (fun j => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, LeviInduction.resΓ]) b
  rw [← h]
  constructor
  · intro hb f
    obtain ⟨g, hg⟩ := I.exists_term f
    exact (heval f g hg).trans (hb f g hg)
  · exact fun hb f g hg => (heval f g hg).symm.trans (hb f)

/-- Linear interpolation, support and the measured matrix of unipotent induction. -/
theorem unipotentInductionRow : UnipotentInductionRowStatement.{u,v,w,r,t} := by
  intro F _ _ A K hK B _ P E hE
  obtain ⟨hi, hr⟩ := label_range P K hK E hE
  obtain ⟨p, hp⟩ := (unipotentInduction (A := A)).1.exists
  let R : A.T.space →ₗ[ℂ] B → ℂ :=
    LinearMap.pi (fun x => (P.ratio x : ℂ) • A.D.invariant (A.D.orbital (P.rep x).orbitalClass))
  have hR (f : A.T.space) (x : B) : R f x = OrbitalLift.value (P.measure x) f :=
    ((P.realizes x).value_eq f).symm
  have uniq (b : B → ℂ) (hb : ∀ f, 0 = ∑ x, b x * R f x) : ∀ x, b x = 0 := by
    simp only [hR] at hb
    have h := expansion_iff P hi hr p hp 0 (fun _ => 0) (fun j => by simp) b
    simpa only [zero_div] using (h.mp hb).2
  obtain ⟨L, hL⟩ := section_of_unique_zero_row R uniq
  refine ⟨⟨L, fun c x => (hR (L c) x).symm.trans (congrFun (hL c) x)⟩, ?_⟩
  intro I hI
  have eval (μ : I.M.D.Γ) (hu : μ ∈ I.M.D.Γunip) (z : ℂ) (f g) (hg : I.constantTerm f g) :
      (z • I.indΓ μ p).val f = z * I.M.D.invariant μ g := by
    rw [← I.evaluates f g hg μ, finsum_eq_single _ p]
    · rfl
    · intro q hq
      have hz : I.indΓ μ q = 0 := by
        by_contra hn
        exact hq (((hI μ q hn).unipotent_iff.mp ((I.M.D.mem_Γunip_iff_part μ).mp hu)).unique hp)
      rw [hz]
      rfl
  constructor
  · intro μ hu z
    let d := z • I.indΓ μ p
    have he := eval μ hu z
    have rows := row_iff P hi hr I μ z p hp he
    let supp := ∀ e ∈ A.D.Γunip, e ∉ A.D.Γell → z * I.resΓ e μ = 0
    have witness (hn : ¬supp) : ∃ f : A.T.space,
        (∀ x, OrbitalLift.value (P.measure x) f = 0) ∧
        ∀ g, I.constantTerm f g → z * I.M.D.invariant μ g = 1 := by
      have hn' : ¬ ∃ b : B → ℂ, ∀ f, d.val f = ∑ x, b x * R f x := by
        rintro ⟨b, hb⟩
        apply hn
        refine ((rows b).mp ?_).1
        intro f g hg
        rw [← he f g hg]
        simpa only [hR] using hb f
      obtain ⟨f, hf, hd⟩ := test_of_no_row R L hL d.val hn'
      exact ⟨f, fun x => (hR f x).symm.trans (congrFun hf x),
        fun g hg => (he f g hg).symm.trans hd⟩
    refine ⟨rows, ⟨?_, ?_⟩, witness⟩
    · intro hs f g hg hf
      let b := fun x => z * I.resΓ (A.D.orbital (P.rep x).orbitalClass) μ / (P.ratio x : ℂ)
      rw [(rows b).mpr ⟨hs, fun _ => rfl⟩ f g hg]
      simp [hf]
    · intro h
      by_contra hn
      obtain ⟨f, hf, h1⟩ := witness hn
      obtain ⟨g, hg⟩ := I.exists_term f
      exact zero_ne_one ((h f g hg hf).symm.trans (h1 g hg))
  · intro H Q a
    have rows (y : H) := row_iff P hi hr I _ _ p hp
      (eval _ (Q.unip y) (Q.ratio y : ℂ)) (a y)
    constructor
    · intro ha
      have h (y : H) := (rows y).mp fun f g hg =>
        ((Q.realizes y).value_eq g).symm.trans (ha f g hg y).symm
      exact ⟨fun y e he hn => (mul_eq_zero.mp ((h y).1 e he hn)).resolve_left (Q.ratio y).ne_zero,
        fun y => (h y).2⟩
    · rintro ⟨hs, hc⟩ f g hg y
      rw [(Q.realizes y).value_eq]
      exact ((rows y).mpr ⟨fun e he hn => by rw [hs y e he hn, mul_zero], hc y⟩ f g hg).symm

end Langlands.Stabilization.Geometric
