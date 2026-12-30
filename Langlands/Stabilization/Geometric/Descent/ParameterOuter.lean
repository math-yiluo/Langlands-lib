import Langlands.Stabilization.Geometric.Descent.ParameterTransport
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof

/-! # The outer automorphism number of the descendant datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.DualRealization StandardModel

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L} {A : GaloisEllipticTriple F L}
  {t : centreRep (Elliptic.torusAction a)}
local notation "K" => AlgebraicClosure F

omit [NumberField F] in
private theorem dual_in_kernel (D : ExtensionDatum L) : D.dual ≤ D.outKernel := by
  intro y hy
  have hc : y ∈ connectedComponentIn {g | g ∈ L.dual ∧ D.s * g = g * D.s} 1 := by
    rw [← D.dual_eq]
    exact hy
  have he : D.s * y = y * D.s := (connectedComponentIn_subset _ _ hc).2
  refine ⟨⟨D.le hy, ?_, 1, (Langlands.Endoscopy.Data.center L).one_mem, ?_⟩,
    y, hy, fun _ _ => rfl⟩
  · exact Subgroup.conjAct_pointwise_smul_eq_self (D.group.le_normalizer hy)
  · rw [← he, mul_inv_cancel_right, one_mul]

/-- Correction by an element of the connected endoscopic dual group
 gives an automorphism normalizing the specified torus in each outer class. -/
theorem Realizes.normalizer (h : Realizes a M t A.toGaloisEllipticDatum) (q : A.D.Out) :
    ∃ x : A.D.aut, (x : A.D.Out) = q ∧ x.val ∈ Subgroup.normalizer (M.embed a).range := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have halg : Algebraic A.D.dual := by rw [← A.dual_eq]; exact A.model.algebraic
  have hconn : IsConnected (A.D.dual : Set (ComplexGL L.n)) := by
    rw [← A.dual_eq]; exact A.connected
  have hj := M.isDual a
  have hcent : A.D.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set _) =
      (M.embed a).range := by
    have hle : A.D.dual ≤ L.dual := fun _ hy => A.D.le hy
    exact le_antisymm ((inf_le_inf_right _ hle).trans hj.2.2.2.1.le)
      (le_inf h.2.1 (hj.2.2.2.1.ge.trans inf_le_right))
  have hx (g) : g ∈ A.D.dual ↔ x.val * g * x.val⁻¹ ∈ A.D.dual :=
    DualRealization.mem_conj_iff x.property.2.1 g 1
  obtain ⟨p, w, hp⟩ := hj.2.2.1
  have hs := isSplitTorus_algebraicClosure a.torus a.isMaximal.1
  have : Module.Free ℤ (a.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs).1
  have : Module.Finite ℤ (a.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs).2
  let b := Module.finBasis ℤ (a.lattice K)
  have hS : IsMaximalMatrixTorus A.D.dual (conjEmbed x.val (M.embed a)).range :=
    isMaximalMatrixTorus_of_centralizer
      (isMatrixTorus_range b _ _ _ (conjEmbed_diag x.val _ p w hp))
      (conjEmbed_centralizer x.val _ hx hcent)
  have hS' : IsMaximalMatrixTorus A.D.dual (M.embed a).range :=
    isMaximalMatrixTorus_of_centralizer (isMatrixTorus_range b _ p w hp) hcent
  obtain ⟨y, hy, hnorm⟩ := matrixMaximalTorusConjugacy _ halg hconn _ _ hS hS'
  let z : A.D.aut := ⟨y, (dual_in_kernel A.D hy).1⟩
  refine ⟨z * x, ?_, ?_⟩
  · have hz : (z : A.D.Out) = 1 := (QuotientGroup.eq_one_iff z).mpr (dual_in_kernel A.D hy)
    rw [QuotientGroup.mk_mul, hz, one_mul]
  · rw [Subgroup.mem_normalizer_iff]
    intro g
    change g ∈ (M.embed a).range ↔ y * x.val * g * (y * x.val)⁻¹ ∈ (M.embed a).range
    rw [show y * x.val * g * (y * x.val)⁻¹ = y * (x.val * g * x.val⁻¹) * y⁻¹ by group,
      ← hnorm]
    constructor
    · rintro ⟨b', rfl⟩
      exact ⟨b', rfl⟩
    · rintro ⟨b', hb⟩
      rw [conjEmbed_apply] at hb
      exact ⟨b', mul_left_cancel (mul_right_cancel hb)⟩

variable {W : Type} [Group W] [DistribMulAction W (centreRep (Elliptic.torusAction a))]

/-- The acting transformations are precisely the actions of elements of the
 full matrix normalizer in the ambient dual. -/
structure FullWeyl (M : DualModel F G L) (a : Choice F G) (W : Type) [Group W]
    [DistribMulAction W (centreRep (Elliptic.torusAction a))] : Prop where
  lift : ∀ w : W, ∃ x, Represents (a := a) M w x
  cover : ∀ x ∈ L.dual, x ∈ Subgroup.normalizer (M.embed a).range →
    ∃ w : W, Represents (a := a) M w x

namespace WeylData

variable {hG : IsConnectedReductive G} {P : WeylData (centreInTorus hG a) W}

/-- A full Weyl presentation of the given datum, with the inner subgroup
 determined by the connected centralizer of the parameter. -/
structure Models (P : WeylData (centreInTorus hG a) W) (M : DualModel F G L)
    (A : GaloisEllipticTriple F L) : Prop where
  full : FullWeyl M a W
  realizes : Realizes a M P.s A.toGaloisEllipticDatum
  inner : P.connected = innerWeyl M a A.toGaloisEllipticDatum W

namespace Models

variable (H : P.Models M A)
include H

theorem aut_iff {w : W} {x : ComplexGL L.n} (hx : Represents (a := a) M w x) :
    x ∈ A.D.aut ↔ w ∈ P.representatives := by
  rw [show x ∈ A.D.aut ↔ A.toGaloisEllipticDatum.IsIso A.toGaloisEllipticDatum x from Iff.rfl,
    H.realizes.iso_iff hG H.realizes hx P.gal (fun σ => P.compatible σ w)]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨⟨?_, fun σ => H.inner.symm ▸ hf σ⟩, hs⟩
    rw [H.inner, Subgroup.mem_normalizer_iff]
    intro v
    obtain ⟨y, hy⟩ := H.full.lift v
    rw [H.realizes.inner_iff hy, H.realizes.inner_iff ((hx.mul hy).mul hx.inv)]
    have ha : x ∈ A.D.aut := (H.realizes.iso_iff hG H.realizes hx P.gal
      (fun σ => P.compatible σ w)).mpr ⟨hs, hf⟩
    exact DualRealization.mem_conj_iff ha.2.1 y 1
  · intro hw
    exact ⟨hw.2, fun σ => H.inner ▸ hw.1.2 σ⟩

theorem exists_aut (w : P.representatives) :
    ∃ x : A.D.aut, Represents (a := a) M w.val x.val := by
  obtain ⟨x, hx⟩ := H.full.lift w.val
  exact ⟨⟨x, (H.aut_iff hx).mpr w.property⟩, hx⟩

theorem same_class {w : W} {x y : A.D.aut} (hx : Represents (a := a) M w x.val)
    (hy : Represents (a := a) M w y.val) : (x : A.D.Out) = (y : A.D.Out) := by
  rw [QuotientGroup.eq]
  change x.val⁻¹ * y.val ∈ A.D.outKernel
  rw [H.realizes.outKernel_iff (A.D.aut.mul_mem (A.D.aut.inv_mem x.property) y.property),
    ← H.realizes.inner_iff (hx.inv.mul hy), inv_mul_cancel]
  exact Subgroup.one_mem _

/-- The class of any matrix lift of the Weyl representative. -/
noncomputable def outer : P.representatives →* A.D.Out where
  toFun w := ((H.exists_aut w).choose : A.D.Out)
  map_one' := by
    have he : Represents (a := a) M (1 : W) 1 := ⟨L.dual.one_mem, by simp⟩
    exact H.same_class (y := 1) (H.exists_aut 1).choose_spec he
  map_mul' w v := by
    change ((H.exists_aut (w * v)).choose : A.D.Out) =
      ((H.exists_aut w).choose : A.D.Out) * ((H.exists_aut v).choose : A.D.Out)
    rw [← QuotientGroup.mk_mul]
    exact H.same_class (H.exists_aut (w * v)).choose_spec
      ((H.exists_aut w).choose_spec.mul (H.exists_aut v).choose_spec)

theorem kernel : H.outer.ker = P.neutral := by
  ext w
  let x := (H.exists_aut w).choose
  change (x : A.D.Out) = 1 ↔ w.val ∈ P.connected
  rw [QuotientGroup.eq_one_iff]
  change x.val ∈ A.D.outKernel ↔ _
  rw [H.realizes.outKernel_iff x.property, H.inner,
    H.realizes.inner_iff (H.exists_aut w).choose_spec]

theorem surjective : Function.Surjective H.outer := by
  intro q
  obtain ⟨x, rfl, hx⟩ := H.realizes.normalizer q
  obtain ⟨w, hw⟩ := H.full.cover x.val x.property.1 hx
  let v : P.representatives := ⟨w, (H.aut_iff hw).mp x.property⟩
  exact ⟨v, H.same_class (H.exists_aut v).choose_spec hw⟩

/-- The Weyl cosets on p. 41 compute the actual outer automorphism number. -/
noncomputable def outerEquiv : P.descendantOuter ≃ A.D.Out :=
  (Subgroup.quotientEquivOfEq H.kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective H.outer H.surjective).toEquiv

theorem order : Nat.card P.descendantOuter = Nat.card A.D.Out := Nat.card_congr H.outerEquiv

end Models
end WeylData
end Langlands.Stabilization.Geometric.Descent.Parameter
