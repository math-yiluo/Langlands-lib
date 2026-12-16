import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.Local.TameFactorization
import Langlands.Ngo.ToralWeylAction
import Langlands.CommutativeAlgebra.NormalizedCover

/-! # Normalized cameral cover of a geometric disc and its pointed branch -/

set_option autoImplicit false
noncomputable section

universe u v z t

open scoped TensorProduct
open Langlands.CommutativeAlgebra

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

/-- The coordinate ring of the pullback of the toral quotient along the arc. -/
abbrev cameralAlgebra :=
  letI := a.toRingHom.toAlgebra
  PowerSeries K ⊗[toralInvariants K P] toralAlgebra K X

/-- The value of a polynomial function on the pulled-back cover. -/
def cameralFunction (f : toralAlgebra K X) : cameralAlgebra a :=
  letI := a.toRingHom.toAlgebra
  1 ⊗ₜ[toralInvariants K P] f

/-- The Weyl action on functions on the pulled-back cover. -/
def cameralAction : P.weylGroup →* (cameralAlgebra a →ₐ[PowerSeries K] cameralAlgebra a) := by
  letI := a.toRingHom.toAlgebra
  exact {
    toFun w := Algebra.TensorProduct.lTensor (S := PowerSeries K) (PowerSeries K)
      (toralInvariantAction K P w)
    map_one' := by rw [map_one]; exact Algebra.TensorProduct.map_id
    map_mul' g h := by
      rw [map_mul]
      exact Algebra.TensorProduct.map_id_comp (toralInvariantAction K P g)
        (toralInvariantAction K P h) }

@[simp] theorem cameralAction_function (w : P.weylGroup) (f : toralAlgebra K X) :
    cameralAction a w (cameralFunction a f) = cameralFunction a (toralAction K P w f) := rfl

/-- The integral closure inside the generic fibre of the cameral algebra. -/
abbrev normalizedCameral :=
  NormalizedCover.algebra (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)

/-- Pullback of functions to the normalized cover. -/
abbrev normalizationMap [Module.Finite (PowerSeries K) (cameralAlgebra a)] :=
  NormalizedCover.pullback (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)

/-- Weyl action on the normalized cover, on coordinate rings. -/
abbrev normalizedAction := NormalizedCover.action (LaurentSeries K) (cameralAction a)

@[simp] theorem normalizedAction_map [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (w : P.weylGroup) (z : cameralAlgebra a) :
    normalizedAction a w (normalizationMap a z) = normalizationMap a (cameralAction a w z) :=
  NormalizedCover.action_pullback _ _ _ _

/-- The closed point of the geometric disc. -/
abbrev discResidue (k : Type u) [Field k] : Algebra (PowerSeries k) k :=
  PowerSeries.constantCoeff.toAlgebra

/-- The integers in the intermediate field cut out by the monodromy. -/
abbrev branchIntegers {W : Type t} [Group W] (π : Inertia K →* W) :=
  integralClosure (PowerSeries K) (monodromyField π)

/-- View a branch integer as an element of the chosen geometric generic field. -/
abbrev branchValue {W : Type t} [Group W] {π : Inertia K →* W}
    (z : branchIntegers π) : GeometricClosure K := z.val.val

/-- The projection to the branch over the given lift, and descent from its Weyl translates. -/
def IsCameralBranch [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x)
    (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers (cameralMonodromy P x h)) : Prop :=
  let π := cameralMonodromy P x h
  Function.Surjective r ∧
  (∀ f, branchValue (r (normalizationMap a (cameralFunction a f))) = x f) ∧
  (∀ (σ : Inertia K) z, σ (branchValue (r z)) = branchValue (r (normalizedAction a (π σ) z))) ∧
  ∀ Φ : P.weylGroup → branchIntegers π,
    (∀ (σ : Inertia K) w, σ (branchValue (Φ w)) = branchValue (Φ (π σ * w))) →
    ∃! z : normalizedCameral a, ∀ w, r (normalizedAction a w z) = Φ w

/-- Values at all translates of one branch separate normalized functions. -/
theorem IsCameralBranch.ext {a : toralInvariants K P →ₐ[K] PowerSeries K}
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    {x : toralAlgebra K X →ₐ[K] GeometricClosure K}
    {h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x}
    {r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers (cameralMonodromy P x h)}
    (hr : IsCameralBranch a x h r) {z z' : normalizedCameral a}
    (he : ∀ w, r (normalizedAction a w z) = r (normalizedAction a w z')) : z = z' := by
  apply (hr.2.2.2 (fun w => r (normalizedAction a w z)) ?_).unique
  · exact fun _ => rfl
  · exact fun w => (he w).symm
  · intro σ w
    exact (hr.2.2.1 σ (normalizedAction a w z)).trans
      (congrArg (fun f : normalizedCameral a →ₐ[PowerSeries K] normalizedCameral a =>
        branchValue (r (f z))) (map_mul (normalizedAction a) (cameralMonodromy P x h σ) w).symm)

/-- The pullback is finite free and generically étale. Its normalization is the
algebra of integral equivariant functions on the orbit, and the chosen closed
point has stabilizer equal to the image of inertia. -/
def CameralNormalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (ι : Type v) [Finite ι]
    (X : Type u) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    ∃ _ : Module.Finite (PowerSeries K) (cameralAlgebra a),
    Module.Free (PowerSeries K) (cameralAlgebra a) ∧
    Module.finrank (PowerSeries K) (cameralAlgebra a) = Nat.card P.weylGroup ∧
    Algebra.Etale (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a) ∧
    ∀ x, IsCameralLift a x → ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
      let π := cameralMonodromy P x h
      letI := discResidue K
      ∃ (r : normalizedCameral a →ₐ[PowerSeries K] branchIntegers π)
        (s : branchIntegers π →ₐ[PowerSeries K] K),
        IsCameralBranch a x h r ∧ Function.Surjective s ∧
        (∀ w, (∀ z, s (r (normalizedAction a w z)) = s (r z)) ↔ w ∈ π.range) ∧
        (∀ q : normalizedCameral a →ₐ[PowerSeries K] K,
          ∃ w, ∀ z, q z = s (r (normalizedAction a w z)))

end Langlands.Ngo.Local
