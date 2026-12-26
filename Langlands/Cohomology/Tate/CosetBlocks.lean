import Langlands.Cohomology.Tate.ZeroProof
import Langlands.ClassFieldTheory.Global.IdeleSemilocal

/-! # Coset sums of subgroup-equivariant endomorphisms on invariant tensors -/

noncomputable section

universe u

open CategoryTheory
open scoped MonoidalCategory

namespace Langlands.Tate

variable {R G : Type u} [CommRing R] [Group G]
  (M X : Rep.{u} R G) (H : Subgroup G) [Fintype (G ⧸ H)]

/-- The coset sum `∑_{r ∈ G/H} r ∘ Q ∘ r⁻¹` of an endomorphism, using the chosen coset
representatives. -/
def cosetConj (Q : M →ₗ[R] M) : M →ₗ[R] M :=
  ∑ r : G ⧸ H, M.ρ r.out ∘ₗ Q ∘ₗ M.ρ r.out⁻¹

theorem cosetConj_apply (Q : M →ₗ[R] M) (m : M) :
    cosetConj M H Q m = ∑ r : G ⧸ H, M.ρ r.out (Q (M.ρ r.out⁻¹ m)) := by
  simp [cosetConj, LinearMap.sum_apply]

variable {M X H}

/-- The tensor of an endomorphism of the first factor with the identity, on the underlying
module of the tensor representation. -/
abbrev tensorLeftMap (Q : M →ₗ[R] M) : (M ⊗ X : Rep R G) →ₗ[R] (M ⊗ X : Rep R G) :=
  TensorProduct.map Q (LinearMap.id : X →ₗ[R] X)

omit [Fintype (G ⧸ H)] in
theorem tensorLeftMap_conj (Q : M →ₗ[R] M) (g : G) (s : (M ⊗ X : Rep R G)) :
    tensorLeftMap (X := X) (M.ρ g ∘ₗ Q ∘ₗ M.ρ g⁻¹) s =
      (M ⊗ X : Rep R G).ρ g (tensorLeftMap (X := X) Q ((M ⊗ X : Rep R G).ρ g⁻¹ s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m x =>
    change TensorProduct.tmul R (M.ρ g (Q (M.ρ g⁻¹ m))) x =
      TensorProduct.map (M.ρ g) (X.ρ g) (TensorProduct.map Q LinearMap.id
        (TensorProduct.map (M.ρ g⁻¹) (X.ρ g⁻¹) (TensorProduct.tmul R m x)))
    have hx : X.ρ g (X.ρ g⁻¹ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hx]
  | add s s' hs hs' => simp only [map_add, hs, hs']

omit [Fintype (G ⧸ H)] in
theorem tensorLeftMap_comm (Q : M →ₗ[R] M) {g : G} (hQ : ∀ m, Q (M.ρ g m) = M.ρ g (Q m))
    (s : (M ⊗ X : Rep R G)) :
    (M ⊗ X : Rep R G).ρ g (tensorLeftMap (X := X) Q s) =
      tensorLeftMap (X := X) Q ((M ⊗ X : Rep R G).ρ g s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m x =>
    change TensorProduct.map (M.ρ g) (X.ρ g) (TensorProduct.tmul R (Q m) x) =
      TensorProduct.map Q LinearMap.id (TensorProduct.map (M.ρ g) (X.ρ g) (TensorProduct.tmul R m x))
    simp [hQ]
  | add s s' hs hs' => simp only [map_add, hs, hs']

omit [Fintype (G ⧸ H)] in
/-- The invariant tensor obtained from an `H`-equivariant endomorphism. -/
def tensorInvariant (Q : M →ₗ[R] M) (hQ : ∀ h ∈ H, ∀ m, Q (M.ρ h m) = M.ρ h (Q m))
    (t : (M ⊗ X : Rep R G).ρ.invariants) : (Rep.res H.subtype (M ⊗ X)).ρ.invariants :=
  ⟨tensorLeftMap Q t.1, fun h => by
    change (M ⊗ X : Rep R G).ρ (h : G) (tensorLeftMap Q t.1) = tensorLeftMap Q t.1
    rw [tensorLeftMap_comm Q (hQ h h.2), t.2 (h : G)]⟩

/-- On `G`-invariant tensors, the coset sum of an `H`-equivariant endomorphism is the coset norm
of the tensor of the endomorphism. -/
theorem cosetConj_tensor [Fintype G] [Fintype H] (Q : M →ₗ[R] M) (hQ : ∀ h ∈ H, ∀ m, Q (M.ρ h m) = M.ρ h (Q m))
    (t : (M ⊗ X : Rep R G).ρ.invariants) :
    tensorLeftMap (X := X) (cosetConj M H Q) t.1 =
      (cosetNorm H (M ⊗ X) (tensorInvariant Q hQ t)).1 := by
  have hsum : ∀ s : (M ⊗ X : Rep R G), tensorLeftMap (X := X) (cosetConj M H Q) s =
      ∑ r : G ⧸ H, tensorLeftMap (X := X) (M.ρ r.out ∘ₗ Q ∘ₗ M.ρ r.out⁻¹) s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      change TensorProduct.tmul R (cosetConj M H Q m) x = _
      rw [cosetConj, LinearMap.sum_apply, TensorProduct.sum_tmul]
      rfl
    | add s s' hs hs' => simp only [map_add, hs, hs', Finset.sum_add_distrib]
  rw [hsum]
  simp only [tensorLeftMap_conj, t.2 _]
  change _ = ∑ q : G ⧸ H, cosetAction H (M ⊗ X) (tensorInvariant Q hQ t) q
  simp only [cosetAction_out]
  rfl

section Semilocal

variable {H' : Type u} [Group H'] (φ : H' →* G) {A : Rep.{u} R H'} {B : Rep.{u} R G}
  [Fintype (G ⧸ φ.range)]

/-- The coset sum of a local embedding after the morphism adjoint to a local projection is the
coset sum of their composite. -/
theorem coindSum_comp_hom (ι : A ⟶ Rep.res φ B) (π : Rep.res φ B ⟶ A) (b : B) :
    (Shapiro.coindSum φ ι).hom ((Rep.resCoindToHom φ B A π).hom b) =
      cosetConj B φ.range (ι.hom.toLinearMap ∘ₗ π.hom.toLinearMap) b := by
  rw [Shapiro.coindSum_hom_apply, cosetConj_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [← Quotient.out_eq' c]
  rfl

omit [Fintype (G ⧸ φ.range)] in
/-- The composite of a local projection and a local embedding commutes with the image of the
local group. -/
theorem localComposite_comm (ι : A ⟶ Rep.res φ B) (π : Rep.res φ B ⟶ A) (g : G)
    (hg : g ∈ φ.range) (b : B) :
    (ι.hom.toLinearMap ∘ₗ π.hom.toLinearMap) (B.ρ g b) =
      B.ρ g ((ι.hom.toLinearMap ∘ₗ π.hom.toLinearMap) b) := by
  obtain ⟨h, rfl⟩ := hg
  change ι.hom (π.hom ((Rep.res φ B).ρ h b)) = (Rep.res φ B).ρ h (ι.hom (π.hom b))
  rw [Rep.hom_comm_apply π h b, Rep.hom_comm_apply ι h (π.hom b)]

end Semilocal

end Langlands.Tate
