import Langlands.Stabilization.Elliptic.SL2.LabesseLanglands
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

/-! # The regular elliptic sum for SL₂ in determinant coordinates -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Coefficient Endoscopy.EllipticSL2

set_option autoImplicit false

namespace LabesseLanglandsProof

variable {F : Type} [Field F] [NumberField F]

/-! ### One geometric class -/

section Class

variable (W : Weights F) {b : GeometricClass F (group F)}

/-- The rational sum is the adelic sum restricted to the image of localization. -/
theorem rationalMass_eq_indicator (hinj : Function.Injective (localize F (group F) b)) :
    rationalMass W b =
      ∑' a, (Set.range (localize F (group F) b)).indicator (W b) a := by
  unfold rationalMass
  rw [← hinj.tsum_eq (f := (Set.range (localize F (group F) b)).indicator (W b))
    Set.support_indicator_subset]
  exact tsum_congr fun c => (Set.indicator_of_mem (Set.mem_range_self c) _).symm

/-- The two-term identity at one geometric class, for any sign whose average with one
is the indicator of the image of localization. -/
theorem signed_eq (hinj : Function.Injective (localize F (group F) b))
    (s : AdelicClasses F (group F) b → ℂ)
    (hs : ∀ a, (1 + s a) / 2 = (Set.range (localize F (group F) b)).indicator (fun _ => 1) a)
    (hW : Summable (W b)) :
    Summable (fun a => s a * W b a) ∧
      ∑' a, s a * W b a = 2 * rationalMass W b - stableMass W b := by
  have hind : Summable ((Set.range (localize F (group F) b)).indicator (W b)) :=
    hW.indicator _
  have hsW : ∀ a, 2 * (Set.range (localize F (group F) b)).indicator (W b) a - W b a =
      s a * W b a := by
    intro a
    have h := hs a
    by_cases ha : a ∈ Set.range (localize F (group F) b)
    · rw [Set.indicator_of_mem ha] at h
      rw [Set.indicator_of_mem ha]
      have : s a = 1 := by linear_combination 2 * h
      rw [this]
      ring
    · rw [Set.indicator_of_notMem ha] at h
      rw [Set.indicator_of_notMem ha]
      have : s a = -1 := by linear_combination 2 * h
      rw [this]
      ring
  have hsum := (hind.mul_left 2).sub hW
  refine ⟨hsum.congr hsW, ?_⟩
  rw [← tsum_congr hsW, (hind.mul_left 2).tsum_sub hW, tsum_mul_left,
    rationalMass_eq_indicator W hinj, stableMass]

/-- At a regular torus point the determinant classification gives labels, injective
localization and the signed sum `2R - S`. -/
theorem point {d : F} [Fact (¬ IsSquare d)]
    (z : Torus d) (hz : z.val.val.im ≠ 0) (hW : Summable (W (geometric z))) :
    Nonempty (Labels z) ∧ Function.Injective (localize F (group F) (geometric z)) ∧
      ∀ L : Labels z, ∑' a, sign d (L.adelic a) * W (geometric z) a =
        2 * rationalMass W (geometric z) - stableMass W (geometric z) := by
  have h := (determinant.{0} F d).2.2.2 z hz
  exact ⟨h.1, h.2.2.1, fun L =>
    (signed_eq W h.2.2.1 (fun a => sign d (L.adelic a)) (h.2.2.2 L).2.2.2 hW).2⟩

end Class

set_option maxHeartbeats 4000000 in
/-- `HasTorusTerms` with the instance of the square root coordinate written out. The
heartbeat limit is raised because the two sides differ in their nested proof terms. -/
theorem hasTorusTerms_iff {p : ∀ E : Quadratics F, Presentation E} (W : Weights F)
    (U : TorusPoints p → ℂ) :
    HasTorusTerms W U ↔ ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
      letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
      ∀ L : Labels z.val,
        U ⟨E, z⟩ = ∑' a, sign (p E).d (L.adelic a) * W (geometric z.val) a :=
  Iff.rfl

end LabesseLanglandsProof

open LabesseLanglandsProof in
/-- The regular terms of Labesse–Langlands (5.9): the signed torus terms, the summability
of the trace sums and the rearrangement with coefficient `1/4`. -/
theorem labesseLanglands : LabesseLanglandsStatement := by
  intro F _ _ p I W hW
  have hW' : Summable (fun v : Σ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) =>
      W (I.cl v.1) v.2) := hW
  have transport : ∀ {b b' : GeometricClass F (group F)}, b = b' →
      Summable (W b) → Summable (W b') := by
    rintro b b' rfl h
    exact h
  -- the determinant classification at each regular torus point
  have hpt := fun (E : Quadratics F) (z : RegularPoints (p E).d) =>
    @point F _ _ W (p E).d ⟨(p E).nonsquare⟩ z.val z.property
      (transport (I.cl_spec E z) (hW'.sigma_factor (I.tr ⟨E, z⟩)))
  -- every nonsplit trace has torus points above it
  have hfin : ∀ t, Finite {v // I.tr v = t} := fun t =>
    Nat.finite_of_card_ne_zero (by rw [I.card t]; norm_num)
  have hsurj : ∀ t, ∃ v, I.tr v = t := by
    intro t
    have h : 0 < Nat.card {v // I.tr v = t} := by rw [I.card t]; norm_num
    obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.1 h).1
    exact ⟨v, hv⟩
  have hinj : ∀ t, Function.Injective (localize F (group F) (I.cl t)) := by
    intro t
    obtain ⟨⟨E, z⟩, rfl⟩ := hsurj t
    have key : ∀ {b b' : GeometricClass F (group F)}, b = b' →
        Function.Injective (localize F (group F) b) →
          Function.Injective (localize F (group F) b') := by
      rintro b b' rfl h
      exact h
    exact key (I.cl_spec E z).symm (hpt E z).2.1
  -- the common value of the signed sums over a trace
  obtain ⟨g, hg⟩ : ∃ g : EllipticTrace F → ℂ,
      ∀ t, g t = 2 * rationalMass W (I.cl t) - stableMass W (I.cl t) := ⟨_, fun _ => rfl⟩
  have hgz : ∀ (E : Quadratics F) (z : RegularPoints (p E).d), g (I.tr ⟨E, z⟩) =
      2 * rationalMass W (geometric z.val) - stableMass W (geometric z.val) := fun E z =>
    (hg _).trans (congrArg (fun b => 2 * rationalMass W b - stableMass W b) (I.cl_spec E z))
  have hUg : ∀ U : TorusPoints p → ℂ, HasTorusTerms W U → ∀ v, U v = g (I.tr v) := by
    intro U hU
    have hU2 := (hasTorusTerms_iff W U).1 hU
    rintro ⟨E, z⟩
    obtain ⟨L⟩ := (hpt E z).1
    exact (hU2 E z L).trans (((hpt E z).2.2 L).trans (hgz E z).symm)
  have hex : HasTorusTerms W (fun v => g (I.tr v)) :=
    (hasTorusTerms_iff W _).2 fun E z L => (hgz E z).trans ((hpt E z).2.2 L).symm
  refine ⟨⟨fun v => g (I.tr v), hex, fun U hU => funext (hUg U hU)⟩, ?_, ?_⟩
  · exact ⟨fun E => ⟨(sl2Coefficient E.val E.property).1.choose,
      (sl2Coefficient E.val E.property).1.choose_spec⟩⟩
  intro U hU
  have hU' := hUg U hU
  -- summability of the two trace sums
  have hS : Summable (fun t => stableMass W (I.cl t)) := hW'.sigma
  let S : Set (Σ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t)) :=
    {x | x.2 ∈ Set.range (localize F (group F) (I.cl x.1))}
  have hR : Summable (fun t => rationalMass W (I.cl t)) := by
    refine (hW'.indicator S).sigma.congr fun t => ?_
    rw [rationalMass_eq_indicator W (hinj t)]
    rfl
  have hgs : Summable g := ((hR.mul_left 2).sub hS).congr fun t => (hg t).symm
  -- the torus points as a disjoint union of the trace fibres
  let e := Equiv.sigmaFiberEquiv I.tr
  have hUe : ∀ x, U (e x) = g x.1 := by
    rintro ⟨t, v, hv⟩
    change U v = g t
    rw [hU' v, hv]
  have hh : Summable (fun x : Σ t, {v // I.tr v = t} => g x.1) := by
    refine Summable.of_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun t => Summable.of_finite, ?_⟩)
    refine ((summable_norm_iff.2 hgs).mul_left 2).congr fun t => ?_
    change 2 * ‖g t‖ = ∑' _ : {v // I.tr v = t}, ‖g t‖
    rw [tsum_const, I.card t, nsmul_eq_mul]
    norm_num
  have hUs : Summable U := e.summable_iff.1 (hh.congr fun x => (hUe x).symm)
  have hsumU : ∑' v, U v = ∑' t, 2 * g t := by
    rw [← e.tsum_eq, tsum_congr hUe, hh.tsum_sigma]
    refine tsum_congr fun t => ?_
    change ∑' _ : {v // I.tr v = t}, g t = 2 * g t
    rw [tsum_const, I.card t, nsmul_eq_mul]
    norm_num
  refine ⟨hUs, hR, hS, fun v => ?_, fun D => ?_⟩
  · rw [hU' v, hg]
    ring
  have hiota : ∀ E, (D E).iota = 1 / 4 ∧ (D E).iota = labesseLanglandsFactor := by
    intro E
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2⟩ :=
      (sl2Coefficient E.val E.property).2 (D E).data (D E).coordinates
    exact ⟨h1, h2⟩
  have hc : ∀ E, ((D E).iota : ℂ) = 1 / 4 := fun E => by
    rw [(hiota E).1]
    norm_num
  simp only [hc]
  refine ⟨hiota, hUs.sigma.mul_left _, ?_⟩
  rw [tsum_mul_left, ← hUs.tsum_sigma, hsumU, tsum_mul_left, tsum_congr hg,
    (hR.mul_left 2).tsum_sub hS, tsum_mul_left]
  ring

end Langlands.Stabilization.Elliptic.SL2
