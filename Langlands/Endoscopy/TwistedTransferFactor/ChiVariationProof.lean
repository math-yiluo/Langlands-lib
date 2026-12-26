import Langlands.Endoscopy.TwistedTransferFactor.ChiVariation
import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRootsProof

/-! # Cancellation of the endpoint character quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Principal SimultaneousTransfer TorusComplex

universe u v

section ParameterPairing

variable {W T : Type u} [Group W] [TopologicalSpace W] [CommGroup T]
  [TopologicalSpace T] [IsTopologicalGroup T]

private def parametersSubmonoid (b : W →* MulAut T) : Submonoid ((W → T) × PUnit.{1}) where
  carrier := {x | (parameters b).IsCycle x}
  one_mem' := by
    refine ⟨continuous_const, fun σ τ => ?_, fun _ => Subsingleton.elim _ _⟩
    change (1 : T) = 1 * b σ 1
    rw [map_one, one_mul]
  mul_mem' {x y} hx hy := by
    refine ⟨Continuous.mul hx.1 hy.1, fun σ τ => ?_, fun _ => Subsingleton.elim _ _⟩
    change x.1 (σ * τ) * y.1 (σ * τ) = x.1 σ * y.1 σ * b σ (x.1 τ * y.1 τ)
    rw [hx.2.1, hy.2.1, map_mul, mul_mul_mul_comm]
    rfl

variable {Γ B : Type u} {A : Type v} [Group Γ] [CommGroup A] [CommGroup B]
  {X : TorusComplex Γ A B} {b : W →* MulAut T}

private def pairParameters (Q : Pairing X (parameters b))
    {x} (hx : X.IsCycle x) : parametersSubmonoid b →* ℂˣ where
  toFun y := Q.pair x y.val
  map_one' := by
    have h1 := (parametersSubmonoid b).one_mem
    have he := Q.mul_right x 1 1 hx h1 h1 ((parametersSubmonoid b).mul_mem h1 h1)
    rw [one_mul] at he
    exact mul_eq_left.mp he.symm
  map_mul' y z := Q.mul_right _ _ _ hx y.property z.property
    ((parametersSubmonoid b).mul_mem y.property z.property)

end ParameterPairing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : PairingTerm F} {c d : ChiChange F}

private theorem endpoint_value (E : Endpoint p c) :
    p.Y.IsCycle E.push ∧ p.pairing.pair p.geometric E.push = c.multiplier := by
  classical
  let y : {O // c.P O} → parametersSubmonoid E.dualAction :=
    fun i => ⟨(E.parameter i, 1), E.cycle i⟩
  let e := fun i : {O // c.P O} =>
    normExponent (c.roots.b (c.roots.rep i)) (c.roots.s (c.roots.rep i))
  let Y := ∏ i, y i ^ e i
  have hY : Y.val = E.total := by
    change (parametersSubmonoid E.dualAction).subtype Y = _
    simp only [Y, map_prod, map_pow]
    rfl
  have hy : (parameters E.dualAction).IsCycle E.total := hY ▸
    (show (parameters E.dualAction).IsCycle Y.val from Y.property)
  refine ⟨E.includeDual.cycle hy, (E.natural _ _ p.geometric_cycle hy).trans ?_⟩
  have hx := E.project.cycle p.geometric_cycle
  let z := E.project.f₁ p.geometric.2
  have hz : ∀ σ, E.action σ z = z := by
    intro σ
    have h := hx.2.2 σ
    change (1 : E.T) = z⁻¹ * E.action σ z at h
    exact (inv_mul_eq_one.mp h.symm).symm
  have hproj : E.project.push p.geometric = (1, z) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [← hY]
  change (pairParameters E.pairing hx) Y = _
  simp only [Y, map_prod, map_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hchar : (pairParameters E.pairing hx) (y i) =
      c.χ' (c.roots.rep i) (c.t i) / c.χ (c.roots.rep i) (c.t i) := by
    change E.pairing.pair (E.project.push p.geometric) (E.parameter i, 1) = _
    rw [hproj]
    apply E.character i z hz
    dsimp only [z]
    rw [E.norm_value]
    exact c.lifts i
  rw [hchar]

private theorem change_III (A : ParameterChange p c d) :
    p.pairing.pair p.geometric A.dual / p.pairing.pair p.geometric p.dual =
    c.multiplier / d.multiplier := by
  obtain ⟨hl, vl⟩ := endpoint_value A.left
  obtain ⟨hr, vr⟩ := endpoint_value A.right
  have hb : p.Y.IsCycle (p.dual * A.left.push * p.Y.boundary A.u) := A.compare ▸ A.right_cycle
  have h := p.pairing.change_right _ _ A.u p.geometric_cycle A.left_cycle hb
  rw [← A.compare, p.pairing.mul_right _ _ _ p.geometric_cycle A.dual_cycle hr A.right_cycle,
    p.pairing.mul_right _ _ _ p.geometric_cycle p.dual_cycle hl A.left_cycle, vl, vr] at h
  exact div_eq_div_iff_mul_eq_mul.mpr (h.trans (mul_comm _ _))

section Signs

private theorem signs (i a b x y r : ℂˣ) (hb : b / a = r) (hy : y / x = r) :
    (i * y)⁻¹ * b = (i * x)⁻¹ * a ∧ i * b⁻¹ * y = i * a⁻¹ * x := by
  have h : b * x = a * y := div_eq_div_iff_mul_eq_mul.mp (hb.trans hy.symm) |>.trans
    (mul_comm y a)
  constructor
  · rw [mul_comm, mul_comm _ a, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff_mul_eq_mul, mul_left_comm, h, mul_left_comm]
  · rw [mul_assoc, mul_assoc, mul_right_inj, inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff_mul_eq_mul, mul_comm y a, ← h, mul_comm]

end Signs

/-- Comparison of the corrected and uncorrected exponents. -/
theorem chiVariation : ChiVariationStatement.{u,v} := by
  intro F _ _ _ _ _ X s C B A
  let R := initialTerms s C B
  let S := finalTerms s C B A
  have hII (x : X) : S.II x / R.II x = (C x).multiplier :=
    ((restrictedRoots (C x).roots).2.2.2 (C x).initial).2 (C x).final
      (C x).selects (C x).lifts
  have hIII (x y : X) : S.III x y / R.III x y = (C x).multiplier / (C y).multiplier :=
    change_III (A x y)
  have hrel (x y : X) : (S.II x / S.II y) / (R.II x / R.II y) =
      (C x).multiplier / (C y).multiplier := by
    rw [div_div_div_comm, hII, hII]
  have hunc (k : X → X → ℂˣ) (x y : X) : uncorrected S k x y / uncorrected R k x y =
      ((C x).multiplier / (C y).multiplier) ^ 2 := by
    rw [uncorrected, uncorrected, mul_div_mul_comm, mul_div_mul_left_eq_div,
      hrel, hIII, sq]
  refine ⟨hII, hIII, fun n => ?_, hunc, fun k => ?_⟩
  · have hn : S.relative n = R.relative n := by
      funext x y
      have h := signs ((s x).value / (s y).value) _ _ _ _ _ (hrel x y) (hIII x y)
      cases n with
      | prime => exact h.1
      | renormalized => exact h.2
    refine ⟨hn, fun iv => ?_, fun Δ => ?_⟩
    · change S.rawRelative n iv = R.rawRelative n iv
      funext x y
      rw [RelativeTerms.rawRelative, RelativeTerms.rawRelative, hn]
    · change IsAbsolute S n Δ ↔ IsAbsolute R n Δ
      rw [IsAbsolute, IsAbsolute, hn]
  · change uncorrected S k = uncorrected R k ↔ _
    rw [funext_iff]
    refine forall_congr' fun x => ?_
    rw [funext_iff]
    exact forall_congr' fun y => by rw [← hunc k x y, div_eq_one]

end Langlands.Endoscopy.TwistedTransferFactor
