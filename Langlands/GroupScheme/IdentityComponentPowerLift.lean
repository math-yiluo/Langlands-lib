import Langlands.GroupScheme.QuasiCompactComponentPowers
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.SemidirectProduct
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # A single power through the identity component on all test schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IdentityComponent

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- Uniform power with a scheme lift. No commutativity is needed to ask
for the lift as a morphism of schemes over the field. -/
structure PowerLift where
  exponent : ℕ
  pos : 0 < exponent
  lift : G.X ⟶ (identityComponent G).X
  fac : lift ≫ (identityComponentι G).hom.hom = (𝟙 G.X) ^ exponent

set_option maxHeartbeats 700000 in
/-- Use the finite component quotient over an algebraic closure and
descend the factorization through the closed identity component. -/
theorem exists_powerLift : Nonempty (PowerLift G) := by
  let L := AlgebraicClosure k
  let b := specMap (algebraMap k L)
  let B := GroupScheme.baseChange b
  let j := identityComponentι G
  have : Smooth (B.obj G).X.hom := smooth_baseChange G (algebraMap k L)
  have : IsAffineHom (B.obj G).X.hom := by
    exact inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b))
  have : IsOpenImmersion (B.map j).hom.hom.left := by
    change IsOpenImmersion ((GroupScheme.baseChange (specMap (algebraMap k L))).map
      (identityComponentι G)).hom.hom.left
    infer_instance
  obtain ⟨e,he,h⟩ := exists_pos_pow_lift_of_isOpenImmersion (B.obj G) (B.map j)
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  have hf : ∀ x : SplitExistence.extPoint L ⟶ G.X, ∃ y : SplitExistence.extPoint L ⟶
      (identityComponent G).X, y ≫ j.hom.hom = x ≫ (𝟙 G.X) ^ e := by
    intro x
    obtain ⟨y,hy⟩ := h ((baseChangeBasePointsEquiv b G).symm x)
    refine ⟨baseChangeBasePointsEquiv b _ y,?_⟩
    rw [← baseChangeBasePointsEquiv_comp b j,hy,map_pow,MulEquiv.apply_symm_apply,
      MonObj.comp_pow,Category.comp_id]
  obtain ⟨l,hl⟩ := SplitExistence.exists_factor_of_extPoints L ((𝟙 G.X) ^ e) j.hom.hom hf
  exact ⟨⟨e,he,l,hl⟩⟩

namespace PowerLift

variable {G} (P : PowerLift G)

/-- The same exponent works functorially on every test scheme. -/
theorem lift_point {U : Over (Spec (CommRingCat.of k))} (x : U ⟶ G.X) :
    (x ≫ P.lift) ≫ (identityComponentι G).hom.hom = x ^ P.exponent := by
  rw [Category.assoc,P.fac,MonObj.comp_pow,Category.comp_id]

/-- Restriction to the connected subgroup is ordinary powering. -/
theorem inclusion_lift : (identityComponentι G).hom.hom ≫ P.lift =
    (𝟙 (identityComponent G).X) ^ P.exponent := by
  apply (cancel_mono (identityComponentι G).hom.hom).mp
  rw [P.lift_point,MonObj.pow_comp,Category.id_comp]

variable [IsCommMonObj G.X]

theorem isMonHom_lift : IsMonHom P.lift := by
  refine Semidirect.isMonHom_of_mul_comp _ fun {U} x y => ?_
  apply (cancel_mono (identityComponentι G).hom.hom).mp
  rw [P.lift_point,MonObj.mul_comp,P.lift_point,P.lift_point,mul_pow]

/-- The power lift as a group-scheme morphism in the commutative case. -/
def hom : G ⟶ identityComponent G :=
  have := P.isMonHom_lift
  Grp.homMk P.lift

@[simp] theorem hom_hom : P.hom.hom.hom = P.lift := rfl

end PowerLift

end Langlands.GroupScheme.IdentityComponent
