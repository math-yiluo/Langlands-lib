import Langlands.Geometry.FormalGroup.FiniteDieudonnePointFinite

/-! # The Hopf algebra of covector-valued points -/

noncomputable section

namespace Langlands.FiniteDieudonneModule

open TensorProduct Algebra.TensorProduct
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (M : FiniteDieudonneModule p k) {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

local notation "A" => M.PointRing
local notation "ι₁" => (includeLeft : A →ₐ[k] A ⊗[k] A)
local notation "ι₂" => (includeRight : A →ₐ[k] A ⊗[k] A)

/-- The zero point. -/
def pointCounit : A →ₐ[k] k := specialize (0 : M.points k)

/-- Negation of the universal point. -/
def pointNeg : A →ₐ[k] A := specialize (-M.universalPoint)

private local instance tensorChar : CharP (A ⊗[k] A) p :=
  let _ := (productMap M.pointCounit M.pointCounit).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k _).injective p

/-- The sum of the two universal points. -/
def pointComul : A →ₐ[k] A ⊗[k] A :=
  specialize (B := A ⊗[k] A) (M.mapPoint ι₁ M.universalPoint + M.mapPoint ι₂ M.universalPoint)

local notation "Δ" => M.pointComul
local notation "ε" => M.pointCounit

theorem pointEquiv_comp_comul (h : A ⊗[k] A →ₐ[k] B) {f g : A →ₐ[k] B}
    (hf : h.comp ι₁ = f) (hg : h.comp ι₂ = g) :
    M.pointEquiv (h.comp Δ) = M.pointEquiv f + M.pointEquiv g := by
  subst f g
  change M.mapPoint _ _ = M.mapPoint _ _ + M.mapPoint _ _
  rw [mapPoint_comp (C := A ⊗[k] A), pointComul, mapPoint_specialize, map_add]
  rfl

theorem pointEquiv_convolution (f g : A →ₐ[k] B) :
    M.pointEquiv ((productMap f g).comp Δ) = M.pointEquiv f + M.pointEquiv g :=
  M.pointEquiv_comp_comul _ (productMap_left f g) (productMap_right f g)

theorem pointEquiv_comp_counit (h : k →ₐ[k] B) : M.pointEquiv (h.comp ε) = 0 := by
  change M.mapPoint _ _ = _
  rw [mapPoint_comp, pointCounit, mapPoint_specialize, map_zero]

private theorem pointCoassoc :
    (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (.id k A)).comp Δ) =
      (Algebra.TensorProduct.map (.id k A) Δ).comp Δ := by
  let _ : CommRing (A ⊗[k] (A ⊗[k] A)) :=
    Algebra.TensorProduct.instCommRing (R := k) («A» := A) (B := A ⊗[k] A)
  let _ : Algebra k (A ⊗[k] (A ⊗[k] A)) :=
    Algebra.TensorProduct.instAlgebra (R := k) («A» := A) (B := A ⊗[k] A)
  let _ := (productMap ε (productMap ε ε)).toRingHom.domain_nontrivial
  have : CharP (A ⊗[k] (A ⊗[k] A)) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have h1 : Δ 1 = (1 : A ⊗[k] A) := M.pointComul.map_one'
  apply (M.pointEquiv (B := A ⊗[k] (A ⊗[k] A))).injective
  rw [← AlgHom.comp_assoc,
    M.pointEquiv_comp_comul _
      (f := ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp includeLeft).comp Δ)
      (g := includeRight.comp ι₂)
      (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp; rw [h1]; rfl),
    M.pointEquiv_comp_comul _ (f := includeLeft (R := k) (S := k) («A» := A) (B := A ⊗[k] A)) (g := includeRight.comp ι₁)
      (AlgHom.ext fun x => by simp [Algebra.TensorProduct.one_def]) (AlgHom.ext fun x => by simp),
    M.pointEquiv_comp_comul _ (f := includeLeft (R := k) (S := k) («A» := A) (B := A ⊗[k] A)) (g := includeRight.comp Δ)
      (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp),
    M.pointEquiv_comp_comul (includeRight (R := k) («A» := A) (B := A ⊗[k] A)) rfl rfl,
    add_assoc]

private theorem pointRightUnit : (Algebra.TensorProduct.map ε (.id k A)).comp Δ =
    (Algebra.TensorProduct.lid k A).symm := by
  let _ := (Algebra.TensorProduct.lid k A).toAlgHom.toRingHom.domain_nontrivial
  have : CharP (k ⊗[k] A) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  apply (M.pointEquiv (B := k ⊗[k] A)).injective
  rw [M.pointEquiv_comp_comul _ (f := includeLeft.comp ε) (g := includeRight)
    (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp), M.pointEquiv_comp_counit, zero_add]
  rfl

private theorem pointLeftUnit : (Algebra.TensorProduct.map (.id k A) ε).comp Δ =
    (Algebra.TensorProduct.rid k k A).symm := by
  let _ := (Algebra.TensorProduct.rid k k A).toAlgHom.toRingHom.domain_nontrivial
  have : CharP (A ⊗[k] k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  apply (M.pointEquiv (B := A ⊗[k] k)).injective
  rw [M.pointEquiv_comp_comul _ (f := includeLeft) (g := includeRight.comp ε)
    (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp), M.pointEquiv_comp_counit, add_zero]
  rfl

/-- The bialgebra of the commutative monoid of points. -/
abbrev pointBialgebra : Bialgebra k A :=
  Bialgebra.ofAlgHom Δ ε M.pointCoassoc M.pointRightUnit M.pointLeftUnit

private theorem pointInverse :
    (productMap M.pointNeg (.id k A)).comp Δ = (Algebra.ofId k A).comp ε ∧
    (productMap (.id k A) M.pointNeg).comp Δ = (Algebra.ofId k A).comp ε := by
  have hn : M.pointEquiv M.pointNeg = -M.universalPoint := mapPoint_specialize _
  have hi : M.pointEquiv (.id k A) = M.universalPoint := mapPoint_id _
  constructor <;> apply M.pointEquiv.injective <;>
    rw [M.pointEquiv_convolution, M.pointEquiv_comp_counit, hn, hi] <;> simp

instance pointHopf : HopfAlgebra k A where
  toBialgebra := M.pointBialgebra
  antipode := M.pointNeg.toLinearMap
  mul_antipode_rTensor_comul := by
    have he : LinearMap.mul' k A ∘ₗ M.pointNeg.toLinearMap.rTensor A =
        (productMap M.pointNeg (.id k A)).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp
    rw [← LinearMap.comp_assoc, he]
    exact congrArg AlgHom.toLinearMap M.pointInverse.1
  mul_antipode_lTensor_comul := by
    have he : LinearMap.mul' k A ∘ₗ M.pointNeg.toLinearMap.lTensor A =
        (productMap (.id k A) M.pointNeg).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      simp
    rw [← LinearMap.comp_assoc, he]
    exact congrArg AlgHom.toLinearMap M.pointInverse.2

instance pointCocomm : Coalgebra.IsCocomm k A where
  comm_comp_comul := by
    have he : (Algebra.TensorProduct.comm k A A).toAlgHom.comp Δ = Δ := by
      apply (M.pointEquiv (B := A ⊗[k] A)).injective
      rw [M.pointEquiv_comp_comul _ (f := ι₂) (g := ι₁)
        (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp), add_comm]
      exact (mapPoint_specialize _).symm
    exact congrArg AlgHom.toLinearMap he

/-- The universal covectors are primitive for the point coproduct. -/
theorem universal_primitive (x : M.X) :
    M.universalPoint.val x ∈ DieudonneCovectors.primitives p k A := by
  apply (DieudonneCovectors.mem_primitives_iff p k A).mpr
  have he : M.mapPoint (C := A ⊗[k] A) Δ M.universalPoint =
      M.mapPoint (C := A ⊗[k] A) ι₁ M.universalPoint + M.mapPoint (C := A ⊗[k] A) ι₂ M.universalPoint := by
    unfold pointComul
    exact mapPoint_specialize (B := A ⊗[k] A) _
  exact congrArg (fun g : M.points (A ⊗[k] A) => g.val x) he

/-- A power killing the module kills the corresponding convolution points. -/
theorem conv_killed {n : ℕ} (hn : ∀ x : M.X, p^n • x = 0) (f : WithConv (A →ₐ[k] B)) :
    f^(p^n) = 1 := by
  have hp (m : ℕ) : M.pointEquiv (f^m).ofConv = m • M.pointEquiv f.ofConv := by
    induction m with
    | zero =>
      rw [pow_zero, zero_smul]
      exact M.pointEquiv_comp_counit (Algebra.ofId k B)
    | succ m ih =>
      rw [pow_succ, succ_nsmul, ← ih]
      have he := M.pointEquiv_convolution (f^m).ofConv f.ofConv
      rw [productMap_eq_comp_map] at he
      exact he
  apply WithConv.ofConv_injective
  apply (M.pointEquiv (B := B)).injective
  rw [hp, show M.pointEquiv (1 : WithConv (A →ₐ[k] B)).ofConv = 0 from
    M.pointEquiv_comp_counit (Algebra.ofId k B)]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (p^n • (M.pointEquiv f.ofConv).val) x = 0
  rw [LinearMap.smul_apply, ← map_nsmul, hn, map_zero]

end Langlands.FiniteDieudonneModule
