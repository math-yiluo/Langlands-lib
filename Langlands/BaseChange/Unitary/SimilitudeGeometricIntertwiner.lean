import Langlands.BaseChange.Unitary.SimilitudeIntertwinerDescent
import Langlands.BaseChange.Unitary.SimilitudeSplitIntertwiner
import Langlands.Shimura.Unitary.Adelic

/-! # Geometric intertwining on similitude points -/

noncomputable section

open scoped TensorProduct
open NumberField Langlands.Shimura
open Langlands.Shimura.AlgebraInvolution (Points changeCoefficients)

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

variable {k K Ω S T B : Type} [Field k] [Field K] [Algebra k K]
  [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  [CommRing S] [Algebra k S] [Algebra K S] [IsScalarTower k K S]
  [CommRing T] [Algebra k T] [Ring B] [Algebra k B]

/-- The extension of the ambient algebra along a base change of test algebras. -/
def similitudeAmbientExtension (B : Type) [Ring B] [Algebra k B]
    (e : (Ω ⊗[K] S) ≃ₐ[k] T) : Ω ⊗[K] (S ⊗[k] B) ≃+* T ⊗[k] B :=
  (Algebra.TensorProduct.assoc k K Ω Ω S B).symm.toRingEquiv.trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : B ≃ₐ[k] B)).toRingEquiv

theorem similitudeAmbientExtension_one_tmul (e : (Ω ⊗[K] S) ≃ₐ[k] T) (f : S →ₐ[k] T)
    (he : ∀ a : S, e ((1 : Ω) ⊗ₜ[K] a) = f a) (x : S ⊗[k] B) :
    similitudeAmbientExtension B e ((1 : Ω) ⊗ₜ[K] x) = changeCoefficients f x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change e ((1 : Ω) ⊗ₜ[K] a) ⊗ₜ[k] b = f a ⊗ₜ[k] b
    rw [he]
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]

variable {M : Type} [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Algebra M B] [IsScalarTower k M B] [FiniteDimensional k B]
  [FiniteDimensional K S] [IsAlgClosed Ω]
  (s : SecondKindInvolution k M B)

local notation "σ" => s.involution
local notation "unitS" => ((σ).baseChange S).underlyingUnit
local notation "multS" => Points.multiplier σ S
local notation "unitT" => ((σ).baseChange T).underlyingUnit
local notation "multT" => Points.multiplier σ T

/-- Over a geometric extension, a family of similitudes is intertwined by one
similitude exactly when the multipliers agree and one ambient unit intertwines
the underlying units over the original test algebra. -/
theorem exists_geometricIntertwiner_iff (e : (Ω ⊗[K] S) ≃ₐ[k] T) (f : S →ₐ[k] T)
    (he : ∀ a : S, e ((1 : Ω) ⊗ₜ[K] a) = f a)
    {ι : Type*} (x y : ι → (σ).Points S) :
    (∃ c : (σ).Points T, ∀ i, c * (σ).pointsMap f (x i) = (σ).pointsMap f (y i) * c) ↔
    ∃ u : (S ⊗[k] B)ˣ, ∀ i, multS (x i) = multS (y i) ∧
      u * unitS (x i) = unitS (y i) * u := by
  let j := changeCoefficients (A := B) f
  let a := similitudeAmbientExtension B e
  let t := (σ).pointsMap f
  have hu (z : (σ).Points S) : (unitT (t z) : T ⊗[k] B) = j (unitS z) := rfl
  constructor
  · rintro ⟨c, hc⟩
    have hf : Function.Injective f := by
      intro b d h
      apply Algebra.TensorProduct.includeRight_injective (B := S) (algebraMap K Ω).injective
      apply e.injective
      exact (he b).trans (h.trans (he d).symm)
    have hm (i) : multS (x i) = multS (y i) := by
      have h := congrArg (multT) (hc i)
      rw [map_mul, map_mul, mul_comm, mul_left_inj] at h
      exact Units.ext (hf (congrArg Units.val h))
    let w := Units.map a.symm.toMonoidHom (unitT c)
    have hw (i) : (w : Ω ⊗[K] (S ⊗[k] B)) * ((1 : Ω) ⊗ₜ[K] (unitS (x i) : S ⊗[k] B)) =
        ((1 : Ω) ⊗ₜ[K] (unitS (y i) : S ⊗[k] B)) * w := by
      have h : unitT c * unitT (t (x i)) = unitT (t (y i)) * unitT c :=
        congrArg (unitT) (hc i)
      have h' := congrArg Units.val h
      rw [Units.val_mul, Units.val_mul, hu, hu] at h'
      apply a.injective
      have ha (z : S ⊗[k] B) : a ((1 : Ω) ⊗ₜ[K] z) = j z :=
        similitudeAmbientExtension_one_tmul e f he z
      have hw' : a w = (unitT c : T ⊗[k] B) := a.apply_symm_apply _
      rw [map_mul, map_mul, ha, ha, hw']
      exact h'
    let : CharZero K := Algebra.charZero_of_charZero k _
    let : FiniteDimensional K (S ⊗[k] B) := Module.Finite.trans S _
    obtain ⟨u, h⟩ := exists_simultaneous_intertwiner (fun i => (unitS (x i) : S ⊗[k] B))
      (fun i => (unitS (y i) : S ⊗[k] B)) w hw
    exact ⟨u, fun i => ⟨hm i, Units.ext (h i)⟩⟩
  · rintro ⟨u, h⟩
    let P := geometricSimilitudeExchange s (e.toAlgHom.comp
      ((Algebra.TensorProduct.includeLeft : Ω →ₐ[K] Ω ⊗[K] S).restrictScalars k))
    let w := Units.map j.toMonoidHom u
    refine ⟨P.correction w, fun i => P.correction_intertwines w _ _ ?_ ?_⟩
    · exact congrArg (Units.map f.toMonoidHom) (h i).1
    · have h' := congrArg (Units.map j.toMonoidHom) (h i).2
      rw [map_mul, map_mul] at h'
      exact h'

end Langlands.BaseChange.Unitary
