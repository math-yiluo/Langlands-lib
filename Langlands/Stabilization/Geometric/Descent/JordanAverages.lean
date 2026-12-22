import Langlands.Stabilization.Geometric.Descent.OrbitDistributions

/-! # Normalized local Jordan orbits on matched tests -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Stabilization.Geometric.Descent

section

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Equality of evaluations on every pair of matched ambient and descendant tests. -/
def AgreesOn (M : V → W → Prop) (A : V →ₗ[ℂ] ℂ) (B : W →ₗ[ℂ] ℂ) : Prop :=
  ∀ f t, M f t → A f = B t

theorem AgreesOn.unique {M : V → W → Prop} {A : V →ₗ[ℂ] ℂ} {B C : W →ₗ[ℂ] ℂ}
    (h : AgreesOn M A B) (h' : AgreesOn M A C) (hM : ∀ t, ∃ f, M f t) : B = C := by
  ext t
  obtain ⟨f, hf⟩ := hM t
  exact (h f t hf).symm.trans (h' f t hf)

theorem AgreesOn.unique_ambient {M : V → W → Prop} {A A' : V →ₗ[ℂ] ℂ} {B : W →ₗ[ℂ] ℂ}
    (h : AgreesOn M A B) (h' : AgreesOn M A' B) (hM : ∀ f, ∃ t, M f t) : A = A' := by
  ext f
  obtain ⟨t, ht⟩ := hM f
  exact (h f t ht).trans (h' f t ht).symm

end

private theorem inv_card_ne_zero {I : Type v} {s : Finset I} (hs : s.Nonempty) :
    (s.card : ℂ)⁻¹ ≠ 0 := by
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne')

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {A : V →ₗ[ℂ] ℂ} {M : V → T.space → Prop}

namespace LocalDescendant

variable (d : LocalDescendant q x k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- Uniform average on the distinct local rational translates of a unipotent label. -/
def invariantAverage (a : ↥(D.ΓunipAt k)) : T.space →ₗ[ℂ] ℂ :=
  ((d.invariantOrbit_finite h a).toFinset.card : ℂ)⁻¹ • d.invariantOrbitForm h a

private theorem invariantFactor_ne_zero (a : ↥(D.ΓunipAt k)) :
    ((d.invariantOrbit_finite h a).toFinset.card : ℂ)⁻¹ ≠ 0 :=
  inv_card_ne_zero ((d.invariantOrbit_finite h a).toFinset_nonempty.mpr
    ⟨a, (d.invariantOrbit_eq_iff h a a).mp rfl⟩)

theorem invariantAverage_ne_zero (a : ↥(D.ΓunipAt k)) : d.invariantAverage h a ≠ 0 :=
  smul_ne_zero (d.invariantFactor_ne_zero h a) (d.invariantOrbitForm_ne_zero h a)

theorem invariantAverage_eq_iff (a b : ↥(D.ΓunipAt k)) :
    d.invariantAverage h a = d.invariantAverage h b ↔ a ∈ d.invariantOrbit D b := by
  rw [← d.invariantOrbit_eq_iff h a b]
  constructor
  · intro he
    exact Set.Finite.toFinset_inj.mp (orbit_support_eq (D.independent_invariantUnipAt k)
      (s := (d.invariantOrbit_finite h a).toFinset) (t := (d.invariantOrbit_finite h b).toFinset)
      (d.invariantFactor_ne_zero h a) (d.invariantFactor_ne_zero h b) he)
  · intro he
    unfold invariantAverage invariantOrbitForm
    rw [Set.Finite.toFinset_inj.mpr he]

theorem invariantAverage_unique {a b : ↥(D.ΓunipAt k)} (hM : ∀ t, ∃ f, M f t)
    (ha : AgreesOn M A (d.invariantAverage h a)) (hb : AgreesOn M A (d.invariantAverage h b)) :
    a ∈ d.invariantOrbit D b :=
  (d.invariantAverage_eq_iff h a b).mp (ha.unique hb hM)

end LocalDescendant

namespace StableCompatible

variable {d : LocalDescendant q x k} (h : StableCompatible d D)
    (hs : Function.Surjective d.stableProjection)

/-- Uniform average on the distinct local stable translates of a unipotent label. -/
def localAverage (a : ↥D.Δunip) : T.space →ₗ[ℂ] ℂ :=
  ((h.localOrbit_finite hs a).toFinset.card : ℂ)⁻¹ • h.localOrbitForm hs a

private theorem localFactor_ne_zero (a : ↥D.Δunip) :
    ((h.localOrbit_finite hs a).toFinset.card : ℂ)⁻¹ ≠ 0 :=
  inv_card_ne_zero ((h.localOrbit_finite hs a).toFinset_nonempty.mpr
    ⟨a, (h.localOrbit_eq_iff hs a a).mp rfl⟩)

theorem localAverage_ne_zero (a : ↥D.Δunip) : h.localAverage hs a ≠ 0 :=
  smul_ne_zero (h.localFactor_ne_zero hs a) (h.localOrbitForm_ne_zero hs a)

theorem localAverage_eq_iff (a b : ↥D.Δunip) :
    h.localAverage hs a = h.localAverage hs b ↔ a ∈ h.localOrbit hs b := by
  rw [← h.localOrbit_eq_iff hs a b]
  constructor
  · intro he
    exact Set.Finite.toFinset_inj.mp (orbit_support_eq D.independent_stableUnip
      (s := (h.localOrbit_finite hs a).toFinset) (t := (h.localOrbit_finite hs b).toFinset)
      (h.localFactor_ne_zero hs a) (h.localFactor_ne_zero hs b) he)
  · intro he
    unfold localAverage localOrbitForm
    rw [Set.Finite.toFinset_inj.mpr he]

theorem localAverage_unique {a b : ↥D.Δunip} (hM : ∀ t, ∃ f, M f t)
    (ha : AgreesOn M A (h.localAverage hs a)) (hb : AgreesOn M A (h.localAverage hs b)) :
    a ∈ h.localOrbit hs b :=
  (h.localAverage_eq_iff hs a b).mp (ha.unique hb hM)

end StableCompatible
end Langlands.Stabilization.Geometric.Descent
