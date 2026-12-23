import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # Transport of rational classes under a Levi isomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction RationalLie StableOrbit
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {M N : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]

/-- Correspondence of the geometric orbits under an isomorphism. The
transporter goes from the second base vector to the image of the first. -/
def Correspond (i : M ≅ N) (x : Space M) (y : Space N) : Prop :=
  ∃ a : Points K N, a • (extend K N y).val = (extend K N (Lie.targetMapLinear i.hom F x)).val

namespace Correspond
variable {K} {i : M ≅ N} {x : Space M} {y : Space N} (h : Correspond K i x y)

theorem map_smul (f : M ⟶ N) {x z : Space M} (g : Points K M)
    (hg : g • (extend K M x).val = (extend K M z).val) :
    (show Points K N from g ≫ f.hom.hom) • (extend K N (Lie.targetMapLinear f F x)).val =
      (extend K N (Lie.targetMapLinear f F z)).val := by
  have hmap (u : Space M) : (extend K N (Lie.targetMapLinear f F u)).val =
      Lie.targetMapLinear f K (extend K M u).val :=
    (lieKernelHomLinear_map f (Algebra.ofId F K) u).symm
  rw [hmap, hmap, ← hg]
  exact (lieKernelHomLinear_adjoint f g _).symm

include h in
theorem symm : Correspond K i.symm y x := by
  obtain ⟨a, ha⟩ := h
  have he := map_smul i.inv a ha
  rw [Lie.targetMapLinear_hom_inv] at he
  exact ⟨(show Points K M from a ≫ i.inv.hom.hom)⁻¹, inv_smul_eq_iff.mpr he.symm⟩

variable [IsGalois F K] [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (A : LieClassPoints (Points K M) (extend K M x))
    (B : LieClassPoints (Points K N) (extend K N y))

include h in
/-- Map a transporter to an endpoint without choosing a new representative. -/
theorem exists_transport (g : Transporter (Points K M) (extend K M x)) :
    ∃ t : Transporter (Points K N) (extend K N y),
      endpoint K N y t = Lie.targetMapLinear i.hom F (endpoint K M x g) := by
  obtain ⟨a, ha⟩ := h
  let b : Points K N := g.val ≫ i.hom.hom.hom
  let z := Lie.targetMapLinear i.hom F (endpoint K M x g)
  have he : (b * a) • (extend K N y).val = (extend K N z).val := by
    rw [mul_smul, ha]
    exact map_smul i.hom g.val (extend_endpoint K M x g).symm
  let t : Transporter (Points K N) (extend K N y) := ⟨b * a, he.symm ▸ (extend K N z).property⟩
  refine ⟨t, (fixedEquiv K N).injective (Subtype.ext ?_)⟩
  exact (extend_endpoint K N y t).trans he

/-- The rational class of the transported endpoint. -/
def classMap (c : RationalClasses (Points K M) (extend K M x)) :
    RationalClasses (Points K N) (extend K N y) :=
  rationalClass _ _ (h.exists_transport (A.repr c)).choose

variable [IsAffine N.X.left]

theorem correction (c : RationalClasses (Points K M) (extend K M x)) :
    ∃ n : rationalPoints N, n • Lie.targetMapLinear i.hom F (endpoint K M x (A.repr c)) =
      endpoint K N y (B.repr (h.classMap A c)) := by
  let t := (h.exists_transport (A.repr c)).choose
  obtain ⟨n, hn⟩ := (rationalClass_eq_iff K N y (B.repr (h.classMap A c)) t).mp
    (B.class_repr _)
  exact ⟨n, by rw [← (h.exists_transport (A.repr c)).choose_spec]; exact hn⟩

variable [IsAffine M.X.left]

theorem leftInverse : Function.LeftInverse (h.symm.classMap B) (h.classMap A) := by
  intro c
  obtain ⟨n, hn⟩ := h.correction A B c
  obtain ⟨m, hm⟩ := h.symm.correction B A (h.classMap A c)
  rw [← hn, target_smul, Iso.symm_hom, Lie.targetMapLinear_hom_inv, ← mul_smul] at hm
  exact (A.class_repr _).symm.trans (((rationalClass_eq_iff K M x _ _).mpr ⟨_, hm⟩).trans
    (A.class_repr c))

/-- The map is bijective by applying the inverse isomorphism to endpoints. -/
def equiv : RationalClasses (Points K M) (extend K M x) ≃
    RationalClasses (Points K N) (extend K N y) where
  toFun := h.classMap A
  invFun := h.symm.classMap B
  left_inv := h.leftInverse A B
  right_inv := h.symm.leftInverse B A

end Correspond
end Langlands.Endoscopy.Weighted.GeometricLie
