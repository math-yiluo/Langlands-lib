import Langlands.Endoscopy.GeometricTransfer.KFixedDual
import Langlands.Endoscopy.GeometricTransfer.KWeilCosets

/-! # Torus corrections in the matrix model of a real L-group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {E : EndoscopicDatum L α}

/-- A torus in the dual group on which the twisting matrix induces the
specified twisting difference on cocharacters. -/
structure MatrixTorus (X : P.Difference) (L : TwistedMatrixLGroup RealWeil) where
  θ : M →* M
  difference : ∀ m, (X.q m).val = m / θ m
  u : ComplexDual M →* ComplexGL L.n
  inj : Function.Injective u
  dual : ∀ x, u x ∈ L.dual
  continuous : ∀ f : RealWeil → ComplexDual M, (∀ q, Continuous fun w => f w q) →
    Continuous fun w => u (f w)
  twist : ∀ x, L.twist * u x = u (dualMap θ x) * L.twist

namespace MatrixTorus
variable (T : X.MatrixTorus L)

/-- Restrict the matrix realization to the torus of fixed cocharacters. -/
def fixed : ComplexDual X.q.ker →* ComplexGL L.n := T.u.comp (dualMap X.q.ker.subtype)

theorem fixed_commute (x : ComplexDual X.q.ker) (y : ComplexDual M) :
    T.fixed x * T.u y = T.u y * T.fixed x := by
  unfold fixed
  simp only [MonoidHom.comp_apply, ← map_mul, mul_comm _ y]

theorem fixed_twist (x : ComplexDual X.q.ker) : L.twist * T.fixed x = T.fixed x * L.twist := by
  rw [fixed, MonoidHom.comp_apply, T.twist, X.fixed_image T.θ T.difference]

theorem continuous_fixed (f : ℂˣ → ComplexDual X.q.ker) (h : ∀ q, Continuous fun z => f z q) :
    Continuous fun z => T.fixed (f z) := by
  have hc := T.continuous (fun w => dualMap X.q.ker.subtype (f w.complexPart))
    (fun q => (h (q.comp X.q.ker.subtype)).comp RealWeil.continuous_complexPart)
  exact hc.comp RealWeil.ofComplex.continuous

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

theorem fixed_range (g : ComplexGL L.n) : g ∈ T.fixed.range ↔
    ∃ x, T.u x = g ∧ dualMap X.q x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl, (X.fixed_range _).mp ⟨y, rfl⟩⟩
  rintro ⟨x, rfl, hx⟩
  obtain ⟨y, rfl⟩ := (X.fixed_range x).mpr hx
  exact ⟨y, rfl⟩

/-- If the twisted datum acts on the ambient torus by the prescribed twist,
all points of the smaller torus belong to the connected centralizer. -/
theorem fixed_mem (he : ∀ y, E.s * T.u y = T.u (dualMap T.θ y) * E.s)
    (x : ComplexDual X.q.ker) : T.fixed x ∈ E.dual := by
  obtain ⟨hf, hn⟩ := X.fixed_lattice
  have hc : ∀ q : ZForm (ZForm X.q.ker), ∀ z : ℂˣ, T.fixed ((zPower z).comp q) ∈ E.dual := by
    intro q z
    have h := T.continuous_fixed (fun t => (zPower t).comp q)
      (fun r => continuous_id.zpow (q r).toAdd)
    change T.fixed ((zPower z).comp q) ∈ {g | MonoidHom.inl (ComplexGL L.n) RealWeil g ∈ E.group}
    rw [E.dual_eq]
    have h1 : (zPower (1 : ℂˣ)).comp q = 1 := MonoidHom.ext fun r => one_zpow _
    refine (isPreconnected_range h).subset_connectedComponentIn ⟨1, by simp only [h1, map_one]⟩ ?_ ⟨z, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨T.dual _, by simp only [fixed, MonoidHom.comp_apply, he, X.fixed_image T.θ T.difference]⟩
  change x ∈ E.dual.comap T.fixed
  rw [← Contraction.expand x]
  exact (E.dual.comap T.fixed).prod_mem fun _ _ => hc _ _

/-- Lift the given generators while preserving a multiplicatively closed condition
on their graph, and prescribing conjugation on the entire ambient torus. -/
theorem lift (a : ℂˣ →* ComplexGL L.n) (j : ComplexGL L.n) (hc : Continuous a)
    (ha : ∀ z x, a z * T.u x = T.u x * a z)
    (hj : ∀ x, j * T.u x = T.u (dualMap P.source.τ x) * j)
    (hs : ∀ z, j * a z = a (star z) * j) (hq : j * j * (a (-1))⁻¹ ∈ T.fixed.range)
    (Q : RealWeil → ComplexGL L.n → Prop)
    (hm : ∀ w v g h, Q w g → Q v h → Q (w * v) (g * h))
    (hu : ∀ x, Q 1 (T.fixed x)) (he : ∀ z, Q (ι z) (a z)) (ho : Q ω j) :
    ∃ n : RealWeil →* ComplexGL L.n, Continuous n ∧ (∀ w, Q w (n w)) ∧
      ∀ w x, n w * T.u x = T.u (P.source.dualAction w x) * n w := by
  let S : WeilCosets X.fixedForms (ComplexGL L.n) := {
    u := T.fixed
    inj := T.inj.comp X.fixed_injective
    continuous := T.continuous_fixed
    a := a
    continuous_a := hc
    j := j
    commute := fun z _ => ha z _
    action := fun _ => hj _
    swap := hs
    square := hq }
  obtain ⟨hf, -⟩ := X.fixed_lattice
  obtain ⟨V⟩ := S.nonempty
  refine ⟨V.c, V.continuous, V.induction Q hm hu he ho, ?_⟩
  refine V.induction (fun w g => ∀ x, g * T.u x = T.u (P.source.dualAction w x) * g) ?_ ?_ ?_ ?_
  · intro w v g h hg hh x
    rw [mul_assoc, hh, ← mul_assoc, hg, map_mul, mul_assoc]; rfl
  · intro y x; rw [map_one]; exact T.fixed_commute y x
  · intro z x; rw [Characters.dualAction_complex]; exact ha z x
  · intro x; rw [Characters.dualAction_j]; exact hj x

end MatrixTorus
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference
