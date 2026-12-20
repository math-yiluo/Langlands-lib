import Langlands.Endoscopy.Classification.LeviSignedAction
import Langlands.Endoscopy.Classification.SignedTensorProof
import Langlands.Representation.Smooth.Schur.Proof

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open scoped TensorProduct Classical
open Induction.BinaryTensor
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}

namespace GeneralLinear.Twists
variable {L : B.GeneralLinear} (U : L.Twists p)

theorem signed_mul (w w' : p.Weyl) (v : L.tensor p) :
    U.signed (w * w') v = U.signed w (U.signed w' v) :=
  ((SignedTensor.signedTensor.{_,_,g,_} p.gl U.T U.square).2 w.perm w.preserves w.flip).1
    w'.perm w'.preserves w'.flip v

theorem signed_intertwine (w : p.Weyl) (m : L.Levi p) (v : L.tensor p) :
    U.signed w (L.product p m.1 v) = L.product p (U.conjugate w m).1 (U.signed w v) :=
  ((SignedTensor.signedTensor p.gl U.T U.square).2 w.perm w.preserves w.flip).2
    (fun b => (L.factor b).representation) (fun b => ⇑(U.θ b)) U.intertwine m.1 v

theorem levi_mul (w w' : p.Weyl) (c : p.Class) (v) :
    U.levi (w * w') c v = U.levi w c (U.levi w' c v) := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp only [levi, TensorProduct.congr_tmul, signed_mul, LinearEquiv.refl_apply]

theorem levi_one (c : p.Class) (v) : U.levi 1 c v = v := by
  apply (U.levi 1 c).injective
  rw [← U.levi_mul, one_mul]

theorem levi_intertwine (w : p.Weyl) (c : p.Class) (m : L.Levi p) (v) :
    U.levi w c (L.inducing p c m v) = L.inducing p c (U.conjugate w m) (U.levi w c v) := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [levi, inducing, external_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    exact congrArg (fun y => y ⊗ₜ[ℂ] ((B.group p.residual).model c.val).representation m.2 b)
      (U.signed_intertwine w m a)

end GeneralLinear.Twists

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators} {U : R.linear.Twists p}

/-- At the identity Weyl element the comparison scalar acts on the full inducing space. -/
theorem ScalarAt.one_apply {b : (B.P p.residual).family.Full} {c : p.Class} {z : ℂ}
    (h : R.ScalarAt p U 1 b c z) (v) :
    (R.extension p 1 b c).toLinearEquiv v = z • v := by
  have e := LinearMap.congr_fun h v
  change (R.extension p 1 b c).toLinearEquiv v = z • U.levi 1 c v at e
  rwa [U.levi_one] at e

private theorem scalar_comparison {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (ha : IsAdmissible π) (hi : π.IsIrreducible) (θ : G ≃ₜ* G)
    (E : Representation.Equiv (π.comp θ.symm.toMonoidHom) π)
    (T : V ≃ₗ[ℂ] V) (ht : ∀ m v, T (π m v) = π (θ m) (T v)) :
    ∃ z : ℂ, E.toLinearMap = z • T.toLinearMap := by
  let F : Representation.Equiv (π.comp θ.symm.toMonoidHom) π :=
    { toLinearEquiv := T
      isIntertwining' := fun m => LinearMap.ext fun v => by
        change T (π (θ.symm m) v) = π m (T v)
        rw [ht, θ.apply_symm_apply] }
  obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism π ha hi
    (E.toIntertwiningMap.comp F.symm.toIntertwiningMap)
  refine ⟨z, LinearMap.ext fun v => ?_⟩
  have e := congrArg (fun A : π.IntertwiningMap π => A (F v)) hz
  change E (F.symm (F v)) = z • F v at e
  rw [F.symm_apply_apply] at e
  exact e

theorem changeCancels (R : D.Operators) (p : B.Presentation x) (c : p.Class) :
    R.ChangeCancels p c := by
  intro w a l v
  have e := LinearMap.congr_fun ((R.extension p w a c).toIntertwiningMap.isIntertwining' l⁻¹) v
  change R.extension p w a c (R.translate p w c l⁻¹ v) =
    R.linear.inducing p c l⁻¹ (R.extension p w a c v) at e
  rw [e, (R.linear.inducing p c).self_inv_apply]

private theorem of_scalar {c : p.Class} {k : (B.packet p.residual).Occ}
    (h : ∀ w a, R.ScalarAt p U w a c ((B.packet p.residual).pairing k a)) :
    R.ResidualFormula p U c k ∧ R.ExtensionMultiplicative p c := by
  have eq (w a v) : (R.extension p w a c).toLinearEquiv v =
      (B.packet p.residual).pairing k a • U.levi w c v := LinearMap.congr_fun (h w a) v
  constructor
  · intro w a ε v
    change R.linear.inducing p c (1, ε) ((R.extension p w a c).toLinearEquiv v) = _
    rw [eq, map_smul]
    congr 1
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [GeneralLinear.inducing, GeneralLinear.Twists.levi, TensorProduct.congr_tmul,
        external_tmul, LinearEquiv.refl_apply, map_one, Module.End.one_apply,
        TensorProduct.map_tmul, LinearEquiv.coe_coe]
  · intro a b w w' v
    rw [eq, eq, eq, AddChar.map_add_eq_mul, mul_smul, map_smul, U.levi_mul]

theorem leviSigned : LeviSignedStatement := by
  intro W _ _ K B D R x p U hl c ha hi
  have ht (w m v) : U.levi w c (R.linear.inducing p c m v) =
      R.linear.inducing p c ((R.lift p w).act m) (U.levi w c v) := by
    rw [hl w m, U.levi_intertwine]
  exact ⟨ht, fun w a => scalar_comparison _ ha hi (R.lift p w).act (R.extension p w a c)
    (U.levi w c) (ht w), R.changeCancels p c, fun _ _ => of_scalar⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
