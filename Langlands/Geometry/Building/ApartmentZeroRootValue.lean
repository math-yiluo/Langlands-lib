import Langlands.Geometry.Building.IntegerOmegaApartmentRigidity
import Langlands.Geometry.Building.KPBuilding

/-! # Root-group points of value zero at an apartment point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]
    {ω : kˣ → ℝ} (D : KPApartmentData i ω)

/-- The point `x` admits a rational point of the root group of `a` whose value at `x` is
zero. -/
def HasZeroRootValue (x : D.Apartment) (a : characterLattice S) : Prop :=
  ∃ g ∈ rootGroupPoints i a, x.val a g = 0

variable {D}

/-- A zero value at `a` forces `a` to be a relative root. -/
theorem HasZeroRootValue.mem_relativeRoots {x : D.Apartment} {a : characterLattice S}
    (h : D.HasZeroRootValue x a) : a ∈ relativeRoots i := by
  by_contra ha
  obtain ⟨g, hg, h0⟩ := h
  rw [x.isValuation.eq_top_of_not_mem_roots a ha g] at h0
  exact WithTop.top_ne_coe h0

/-- A point of value zero is not the identity. -/
theorem HasZeroRootValue.exists_ne_one {x : D.Apartment} {a : characterLattice S}
    (h : D.HasZeroRootValue x a) :
    ∃ g ∈ rootGroupPoints i a, g ≠ 1 ∧ x.val a g = 0 := by
  have ha := h.mem_relativeRoots
  obtain ⟨g, hg, h0⟩ := h
  refine ⟨g, hg, fun h1 => ?_, h0⟩
  have htop : x.val a g = ⊤ := (x.isValuation.eq_top_iff a ha g hg).mpr h1
  rw [h0] at htop
  exact WithTop.coe_ne_top htop

/-- **Transport by a normalizing point fixing the point.** -/
theorem HasZeroRootValue.weylAction {x : D.Apartment} {a : characterLattice S}
    (h : D.HasZeroRootValue x a) (n : normalizerPoints i) (hn : n • x = x) :
    D.HasZeroRootValue x (Langlands.GroupScheme.weylAction i n a) := by
  obtain ⟨g, hg, h0⟩ := h
  refine ⟨(n : rationalPoints G) * g * (n : rationalPoints G)⁻¹,
    conj_mem_rootGroupPoints n hg, ?_⟩
  conv_lhs => rw [← hn]
  rw [KPApartmentData.val_smul, RootFunctionFamily.smul_apply,
    weylAction_inv_apply_apply]
  simpa only [InvMemClass.coe_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one,
    inv_mul_cancel_left] using h0

/-- **The reflection of a zero value.** If `x` has a root point of value zero at the
relative root `a`, the product of an opposite factor pair of that point is a normalizing
point fixing `x` that acts on characters by the reflection along `a`. -/
theorem HasZeroRootValue.exists_reflection (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hE : RelativeRoot.HasOppositeFactorPairs i)
    {x : D.Apartment} {a : characterLattice S} (h : D.HasZeroRootValue x a) :
    ∃ (n : normalizerPoints i) (ν : cocharacterLattice S), n • x = x ∧
      latticePairing S a ν = 2 ∧
      ∀ χ, Langlands.GroupScheme.weylAction i n χ = χ - latticePairing S χ ν • a := by
  have hS : IsSplitTorus S.toGrp := hi.isSplitSubtorus.1
  have ha := h.mem_relativeRoots
  obtain ⟨g, hg, hg1, h0⟩ := h.exists_ne_one
  obtain ⟨p, hp⟩ := hE a ha g hg hg1
  obtain ⟨hν, hr⟩ := hp.coroot_spec i hS ha.1 hg hg1
  refine ⟨⟨p.1 * g * p.2, hp.2.2⟩, hp.coroot i hS ha.1 hg hg1, ?_, hν, hr⟩
  exact D.oppositeFactorPair_smul_eq_self hG hi (α := ⟨a, ha⟩) hg hg1 hp x h0

/-- **The reflection of a zero value at the double.** A zero value at `2 • a` gives a
normalizing point fixing `x` that acts by the reflection along `a`. -/
theorem HasZeroRootValue.exists_reflection_of_two_smul (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hE : RelativeRoot.HasOppositeFactorPairs i)
    {x : D.Apartment} {a : characterLattice S} (h : D.HasZeroRootValue x (2 • a)) :
    ∃ (n : normalizerPoints i) (ν : cocharacterLattice S), n • x = x ∧
      latticePairing S a ν = 2 ∧
      ∀ χ, Langlands.GroupScheme.weylAction i n χ = χ - latticePairing S χ ν • a := by
  obtain ⟨n, ν, hn, hν, hr⟩ := h.exists_reflection hG hi hE
  refine ⟨n, 2 • ν, hn, ?_, fun χ => ?_⟩
  · have h2 : latticePairing S (2 • a) ν = latticePairing S a (2 • ν) := by
      rw [map_nsmul, map_nsmul, LinearMap.smul_apply]
    rw [← h2, hν]
  · rw [hr χ, map_nsmul, smul_assoc, smul_comm]

end KPApartmentData

end Langlands.Geometry.Building
