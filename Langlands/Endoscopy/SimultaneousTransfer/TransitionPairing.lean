import Langlands.Endoscopy.SimultaneousTransfer.WeilDual
import Langlands.Endoscopy.SimultaneousTransfer.FactorVariation
import Langlands.GroupScheme.GaloisPointRational

/-! # Comparison of bifactors via the common torus complex -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Weighted Principal
open private RootTerm.transported PairingTerm.transported
  from Langlands.Endoscopy.SimultaneousTransfer.FactorVariation

universe u v w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]

/-- The root orbits are identified, with the field, type, norm, a-data and
χ-data transported on each orbit. -/
def RootProduct.Identified (r s : RootProduct F) : Prop :=
  ∃ e : r.Orbit ≃ s.Orbit, ∀ i, Bifactor.Transport (r.term i) (s.term (e i))

theorem RootProduct.Identified.delta {r s : RootProduct F} (h : r.Identified s) :
    r.deltaII = s.deltaII := by
  obtain ⟨e, he⟩ := h
  exact Fintype.prod_equiv e _ _ (fun i => RootTerm.transported (he i))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "base" => Spec (CommRingCat.of F)

namespace TransitionPairing

/-- Galois complex concentrated on geometric points of the comparison torus. -/
abbrev points (A : CommGroupScheme (base)) :=
  TorusComplex.points (MulDistribMulAction.toMulAut (GaloisSide F)
    (affinePoints A.toGrp (CommAlgCat.of F K)))

/-- Pointwise convergence on the cocharacter lattice. -/
local instance dualTopology (A : CommGroupScheme (base)) :
    TopologicalSpace (geometricDual F K A) :=
  TopologicalSpace.induced (fun χ : geometricDual F K A => fun x => χ x) inferInstance

/-- Weil complex for continuous cocycles on the dual torus. -/
abbrev parameters (A : CommGroupScheme (base)) :=
  TorusComplex.parameters (torusWeilAction A)

abbrev extend (A : CommGroupScheme (base)) (x : rationalPoints A.toGrp) :=
  GaloisPoint.extend F K A.toGrp (GaloisPointComparison.rationalCoeffEquiv F A.toGrp x)

variable {P : Type z} [Group P] (χ : P →* ℂˣ)

/-- The character on the doubled group restricts to the torus pairing and
pulls back to the product of the two characters on ordinary points. -/
structure CharacterModel (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (χ : P →* ℂˣ) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus A.toGrp
  Z : GroupScheme (Spec (CommRingCat.of F))
  j : A.toGrp ⟶ Z
  maximal : IsMaximalTorus j
  product : P × P →* rationalPoints Z
  ω : rationalPoints Z →* ℂˣ
  pullback : ∀ g h, ω (product (g, h)) = χ g * χ h
  Q : TorusComplex.Pairing (points A) (parameters A)
  ζ : WeilSide F → geometricDual F (AlgebraicClosure F) A
  cycle : (parameters A).IsCycle (ζ, 1)
  evaluate : ∀ x, Q.pair (1, extend A x) (ζ, 1) = ω (rationalPoints.map j x)

variable {χ}

/-- Decomposition into a displacement in the first copy and a point of a
subtorus in the character kernel, as for the anti-diagonal in the doubled group. -/
def CharacterModel.Decomposes (C : CharacterModel F χ) (x : rationalPoints C.A.toGrp)
    (g : P) : Prop :=
  ∃ (R : CommGroupScheme (base)) (i : R.toGrp ⟶ C.Z), IsTorus R.toGrp ∧
    IsClosedSubgroup i ∧ (∀ y, C.ω (rationalPoints.map i y) = 1) ∧
    ∃ y, rationalPoints.map C.j x = C.product (g, 1) * rationalPoints.map i y

theorem CharacterModel.Decomposes.value {C : CharacterModel F χ} {x : rationalPoints C.A.toGrp}
    {g : P} (h : C.Decomposes x g) : C.Q.pair (1, extend C.A x) (C.ζ, 1) = χ g := by
  obtain ⟨R, i, _, _, trivial, y, hy⟩ := h
  rw [C.evaluate, hy, map_mul, C.pullback, trivial, map_one, mul_one, mul_one]

/-- The common geometric cycle maps to both geometric classes. Its dual
represents the second pulled-back dual class. Multiplying by the included
parameter gives the first pulled-back dual class, up to a boundary. -/
structure Comparison (p q : PairingTerm F) (χ : P →* ℂˣ) (g : P) where
  C : CharacterModel F χ
  common : PairingTerm F
  right : Bifactor.PairingRestriction common q
  forget : common.X.Map p.X
  back : p.Y.Map common.Y
  adjoint : TorusComplex.Natural forget back common.pairing p.pairing
  geometric : ∃ u, forget.push common.geometric = p.geometric * p.X.boundary u
  project : common.X.Map (points C.A)
  includeDual : (parameters C.A).Map common.Y
  projection : TorusComplex.Natural project includeDual common.pairing C.Q
  point : rationalPoints C.A.toGrp
  projected : project.push common.geometric = (1, extend C.A point)
  decompose : C.Decomposes point g
  closed : common.Y.IsCycle (common.dual * includeDual.push (C.ζ, 1))
  difference : ∃ v, common.dual * includeDual.push (C.ζ, 1) =
    back.push p.dual * common.Y.boundary v

namespace Comparison
variable {p q : PairingTerm F} {g : P} (M : Comparison p q χ g)

include M in
theorem delta : q.deltaImp = χ g * p.deltaImp := by
  obtain ⟨u, hu⟩ := M.geometric
  obtain ⟨v, hv⟩ := M.difference
  have hp := M.adjoint _ _ M.common.geometric_cycle p.dual_cycle
  rw [hu, p.pairing.change_left _ _ _ p.geometric_cycle p.dual_cycle
    (hu ▸ M.forget.cycle M.common.geometric_cycle)] at hp
  have hζ := M.projection _ _ M.common.geometric_cycle M.C.cycle
  rw [M.projected, M.decompose.value] at hζ
  have hm := M.common.pairing.mul_right _ _ _ M.common.geometric_cycle M.common.dual_cycle
    (M.includeDual.cycle M.C.cycle) M.closed
  rw [hv, M.common.pairing.change_right _ _ _ M.common.geometric_cycle
    (M.back.cycle p.dual_cycle) (hv ▸ M.closed), hp, hζ] at hm
  rw [← PairingTerm.transported M.right]
  unfold PairingTerm.deltaImp
  rw [hm, mul_inv, mul_left_comm, mul_inv_cancel, mul_one]

end Comparison

variable {D : Type v} {D' : Type w} {b : Bifactor F D} {b' : Bifactor F D'}

/-- Relative factor comparison for two pairs of linked rows. -/
theorem relative {x r : D} {y s : D'} {g : P}
    (h : (b.roots x).Identified (b'.roots y)) (h' : (b.roots r).Identified (b'.roots s))
    (M : Comparison (b.cycles x r) (b'.cycles y s) χ g) :
    b'.relative y s = χ g * b.relative x r := by
  rw [Bifactor.relative, Bifactor.relative, M.delta, h.delta, h'.delta, mul_left_comm]

end TransitionPairing
end Langlands.Endoscopy.SimultaneousTransfer
