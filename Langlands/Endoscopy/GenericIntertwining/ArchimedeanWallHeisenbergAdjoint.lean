import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointCompact
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergBracket

/-! # The bracket on two weights of the unitary adjoint parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot
open ClassicalAdjoint
open ArchimedeanClassical (component)
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open scoped _root_.Matrix Classical

namespace SmoothModel.Wall.Heisenberg

private def singleEquiv (b : RealBlock) :
    FiniteRepresentation.Equiv b.representation.val (realModel [b]).val :=
  Representation.Equiv.mk
    { toFun := fun v => (v, 0)
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℂ) _ _)
      map_smul' := fun _ _ => Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℂ) _ _) }
    (fun _ => rfl)

private def singleton {V : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil}
    (A : RealPresentation V) {b : RealBlock} (h : A.blocks = [b]) :
    FiniteRepresentation.Equiv b.representation.val V.val := by
  rcases A with ⟨bs,e⟩
  change bs = [b] at h
  subst bs
  exact (singleEquiv b).trans e

variable {n : ℕ} {L : Levi .linear n} (ht : Twist.unitary.Fits L)
  (φ : ClassicalAdjoint.Parameter L .unitary component)

local notation "m" => ClassicalAdjoint.size Kind.linear n
local notation "ξ" => fun i => restrict L (ClassicalAdjoint.weight Kind.linear n i)
local notation "V" => fun β => WeilDeligneRepresentation.toFiniteRepresentation (constituent component_square ht φ β)
local notation "readM" => constituentRead component_square ht φ

private theorem supported_product {T : Type} [AddCommGroup T] {f : Fin n → T}
    {β : T} {X Y : Mat n} (hX : Supported f β X) (hY : Supported f β Y) :
    Supported f (β + β) (X * Y) := by
  intro i j h
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hx : X i k = 0
  · rw [hx, zero_mul]
  by_cases hy : Y k j = 0
  · rw [hy, mul_zero]
  exact False.elim (hn (by rw [← sub_add_sub_cancel (f i) (f k) (f j), hX i k hx, hY k j hy]))

private theorem supported_commutator {T : Type} [AddCommGroup T] {f : Fin n → T}
    {β : T} {X Y : Mat n} (hX : Supported f β X) (hY : Supported f β Y) :
    Supported f (β + β) (X * Y - Y * X) := by
  intro i j h
  by_cases hx : (X * Y) i j = 0
  · exact supported_product hY hX i j (fun hy => h (by simp [hx, hy]))
  exact supported_product hX hY i j hx

private theorem unitary_commutator (X Y : Mat n) :
    PinnedRoot.unitary (X * Y - Y * X) =
      PinnedRoot.unitary X * PinnedRoot.unitary Y - PinnedRoot.unitary Y * PinnedRoot.unitary X := by
  simp only [unitary_eq, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub, Matrix.mul_assoc,
    unitaryGramInv_mul_cancel]

/-- The diagram action in the unitary adjoint cocycle preserves commutators. -/
theorem adjoint_commutator (g : RealWeil) (X Y : Mat m) :
    adjoint φ g (X * Y - Y * X) =
      adjoint φ g X * adjoint φ g Y - adjoint φ g Y * adjoint φ g X := by
  have hc (A : Mat m) : (φ.toFun g)⁻¹.val * ((φ.toFun g).val * A) = A := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  unfold adjoint
  split_ifs <;> simp only [twistLie, unitary_commutator, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, hc]

private theorem read_surjective (β : Weight n) {X : Mat m} (hX : Supported ξ β X) :
    ∃ v : V β, readM β v = X := by
  have hLie : X ∈ lie .linear n := fun hn => False.elim (hn rfl)
  obtain ⟨x,hx⟩ := (adjointLiftEquiv component_square ht φ).surjective ⟨X,hLie⟩
  have e : adjointRead component_square ht φ x = X := congrArg Subtype.val hx
  exact ⟨⟨x, show Supported ξ β (adjointRead component_square ht φ x) from e.symm ▸ hX⟩, e⟩

private theorem read_action (β : Weight n) (g : RealWeil) (v : V β) :
    readM β ((V β).representation g v) = adjoint φ g (readM β v) :=
  adjointRead_rep component_square ht φ g v.val

private def entryBracket (P : ℂ × ℂ →ₗ[ℂ] Mat n) (i k : Fin n) :
    ℂ × ℂ →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v w => (P v * P w - P w * P v) i k)
    (by intros; simp [Matrix.mul_add, Matrix.add_mul]; ring)
    (by intros; simp; ring)
    (by intros; simp [Matrix.mul_add, Matrix.add_mul]; ring)
    (by intros; simp; ring)

private theorem alternating_nonzero (B : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ)
    (ha : ∀ v, B v v = 0) {u v : ℂ × ℂ} (h : B u v ≠ 0) : B (1, 0) (0, 1) ≠ 0 := by
  intro he
  have hf := ha ((1, 0) + (0, 1))
  simp only [map_add, LinearMap.add_apply, ha, he, add_zero, zero_add] at hf
  have decomp (x : ℂ × ℂ) : x = x.1 • ((1, 0) : ℂ × ℂ) + x.2 • ((0, 1) : ℂ × ℂ) := by
    ext <;> simp
  apply h
  rw [decomp u, decomp v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ha, he, hf,
    smul_zero, add_zero]

variable {χ : ComplexCharacterData} {η : RealCharacterData} {β : Weight n}

private theorem center_scalar (e : FiniteRepresentation.Equiv η.representation.val (V β))
    (g : RealWeil) {X : Mat m} (hX : Supported ξ β X) :
    adjoint φ g X = (η.character (RealWeil.abelianCoordinate g) : ℂ) • X := by
  obtain ⟨v,rfl⟩ := read_surjective ht φ β hX
  obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective v
  rw [← read_action]
  have he : (V β).representation g (e.toLinearEquiv z) =
      e.toLinearEquiv ((η.character (RealWeil.abelianCoordinate g) : ℂ) • z) :=
    (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g z).symm
  rw [he, map_smul, map_smul]

private theorem supported_single {i j : Fin m} (hij : ξ i - ξ j = β) :
    Supported ξ β (Matrix.single i j 1) := by
  intro a b h
  by_cases hi : i = a
  · by_cases hj : j = b
    · subst a b
      exact hij
    · exact False.elim (h (by simp [hj]))
  exact False.elim (h (by simp [hi]))

/-- For two consecutive matrix units in one weight, the endpoint entry of the
commutator gives the alternating form in any Weil coordinates on that weight. -/
def WeilBracket.ofAdjoint
    (e : FiniteRepresentation.Equiv χ.realInducedRepresentation.val (V β))
    (d : FiniteRepresentation.Equiv η.representation.val (V (β + β)))
    {i j k : Fin m} (hij : ξ i - ξ j = β) (hjk : ξ j - ξ k = β) (hik : i ≠ k) :
    WeilBracket χ η := by
  let P : ℂ × ℂ →ₗ[ℂ] Mat m := (readM β).comp e.toLinearEquiv.toLinearMap
  have hs (x : ℂ × ℂ) : Supported ξ β (P x) := (e.toLinearEquiv x).property
  have hp (g : RealWeil) (x : ℂ × ℂ) :
      P (χ.realInducedRepresentation.val.representation g x) = adjoint φ g (P x) := by
    rw [show P x = readM β (e.toLinearEquiv x) from rfl, ← read_action]
    exact congrArg (readM β) (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x)
  have hsurj (X : Mat m) (hX : Supported ξ β X) : ∃ v : ℂ × ℂ, P v = X := by
    obtain ⟨v,rfl⟩ := read_surjective ht φ β hX
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective v
    exact ⟨x,rfl⟩
  have ha (v : ℂ × ℂ) : entryBracket P i k v v = 0 := by
    change (P v * P v - P v * P v) i k = 0
    rw [sub_self, Matrix.zero_apply]
  refine ⟨entryBracket P i k, ha, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := hsurj _ (supported_single hij)
    obtain ⟨w,hw⟩ := hsurj _ (supported_single hjk)
    apply alternating_nonzero _ ha (u := v) (v := w)
    change (P v * P w - P w * P v) i k ≠ 0
    rw [hv, hw, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
      sub_zero, one_mul]
    simp
  · intro g v w
    let A := χ.realInducedRepresentation.val.representation g
    change (P (A v) * P (A w) - P (A w) * P (A v)) i k =
      (η.character (RealWeil.abelianCoordinate g) : ℂ) * (P v * P w - P w * P v) i k
    dsimp only [A]
    rw [hp, hp, ← adjoint_commutator, center_scalar ht φ d g (supported_commutator (hs v) (hs w)),
      Matrix.smul_apply, smul_eq_mul]

/-- The same construction using singleton lists of blocks for the two actual
weight representations of the classical parameter. -/
def WeilBracket.ofPresentations {U W : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil}
    (A : RealPresentation U) (C : RealPresentation W)
    (hA : A.blocks = [.induced χ]) (hC : C.blocks = [.character η])
    (hu : U.val = V β) (hw : W.val = V (β + β))
    {i j k : Fin m} (hij : ξ i - ξ j = β) (hjk : ξ j - ξ k = β) (hik : i ≠ k) :
    WeilBracket χ η :=
  WeilBracket.ofAdjoint ht φ (β := β) (χ := χ) (η := η)
    (hu ▸ singleton A hA) (hw ▸ singleton C hC) hij hjk hik

end SmoothModel.Wall.Heisenberg
end Langlands.Endoscopy.GenericIntertwining
