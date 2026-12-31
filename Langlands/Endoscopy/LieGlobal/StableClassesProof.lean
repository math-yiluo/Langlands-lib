import Langlands.Endoscopy.LieGlobal.StableClasses
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Proof of the rational transversal inside geometric Lie classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted Weighted.GeometricLie StableOrbit

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

local notation "V" => Additive (lieKernel G k)

/-- Equivalence over the chosen extension. -/
def geometricLieOrbits (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    Setoid (Additive (lieKernel G k)) where
  r X Y := Y ∈ LieKernel.stable G K X
  iseqv := {
    refl := fun X => ⟨1, one_smul (Points K G) (extend K G X).val⟩
    symm := by
      rintro X Y ⟨a, ha⟩
      exact ⟨a⁻¹, by rw [← ha]; exact inv_smul_smul a (extend K G X).val⟩
    trans := by
      rintro X Y Z ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨b * a, (mul_smul b a (extend K G X).val).trans
        ((congrArg (adjoint G K b) ha).trans hb)⟩ }

theorem exists_stableBases [Countable (V)] (P : Set (V)) :
    ∃ (I : Type u) (_ : Countable I) (r : I → V), StableBases K P r := by
  let B := Quotient (geometricLieOrbits K G)
  let q : V → B := Quotient.mk (geometricLieOrbits K G)
  let I := {b : B // ∃ X : V, q X = b ∧ X ∈ P}
  let r (i : I) : V := i.property.choose
  have hr (i : I) : q (r i) = i.val ∧ r i ∈ P := i.property.choose_spec
  refine ⟨I, inferInstance, r, fun i => (hr i).2, ?_, ?_⟩
  · intro i j hij
    exact Subtype.ext ((hr i).1.symm.trans ((Quotient.sound hij).trans (hr j).1))
  · intro Y hY
    let i : I := ⟨q Y, Y, rfl, hY⟩
    exact ⟨i, Quotient.exact (hr i).1⟩

theorem stable_of_adjoint {X Y : V} (a : Points k G) (h : adjoint G k a X = Y) :
    Y ∈ LieKernel.stable G K X :=
  ⟨GaloisPoint.extend k K G a, by
    rw [← h]
    exact (adjoint_naturality G (Algebra.ofId k K) a X).symm⟩

variable [IsGalois k K] [LocallyOfFiniteType G.X.hom]

theorem classVector_stable (X : V) (c : LieClasses K X) :
    classVector K X c ∈ LieKernel.stable G K X :=
  ⟨(classTransporter _ _ c).val, (extend_endpoint K G X _).symm⟩

theorem classVector_unique (X : V) (c d : LieClasses K X) (a : Points k G)
    (ha : adjoint G k a (classVector K X c) = classVector K X d) : c = d := by
  have h := (rationalClass_eq_iff K G X (classTransporter _ _ d)
    (classTransporter _ _ c)).mpr ⟨(AffineWeil.sectionsCoeffEquiv k G).symm a, by
      change adjoint G k (AffineWeil.sectionsCoeffEquiv k G _) _ = _
      rw [MulEquiv.apply_symm_apply]
      exact ha⟩
  rw [rationalClass_classTransporter, rationalClass_classTransporter] at h
  exact h.symm

theorem classVector_covers {X Y : V} (hY : Y ∈ LieKernel.stable G K X) :
    ∃ c : LieClasses K X, ∃ a : Points k G, adjoint G k a (classVector K X c) = Y := by
  obtain ⟨g, hg⟩ := hY
  let t : Transporter (Points K G) (extend K G X) := ⟨g, by
    change adjoint G K g (extend K G X).val ∈ _
    rw [hg]
    exact (extend K G Y).property⟩
  have he : endpoint K G X t = Y := by
    apply Lie.lieKernelMapLinear_base_injective k K G
    exact (extend_endpoint K G X t).trans hg
  let c := rationalClass _ _ t
  obtain ⟨m, hm⟩ := (rationalClass_eq_iff K G X t (classTransporter _ _ c)).mp
    (rationalClass_classTransporter c).symm
  exact ⟨c, AffineWeil.sectionsCoeffEquiv k G m, hm.trans he⟩

theorem stableClasses : StableClassesStatement.{u} := by
  intro k _ K _ _ _ G _ _ _ P
  refine ⟨exists_stableBases K P, ?_⟩
  intro I r hr D v
  refine ⟨fun d => classVector_stable K _ _, ?_, fun i Y h => classVector_covers K h⟩
  rintro ⟨i,c⟩ ⟨j,d⟩ ⟨a, ha⟩
  let R := geometricLieOrbits K G
  have h : i = j := hr.2.1 i j (R.trans (R.trans (classVector_stable K (r i) c)
    (stable_of_adjoint K a ha)) (R.symm (classVector_stable K (r j) d)))
  subst j
  exact congrArg (Sigma.mk i) (classVector_unique K (r i) c d a ha)

end Langlands.Endoscopy.LieGlobal
