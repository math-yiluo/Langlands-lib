import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Commutators of tangent vectors in two independent infinitesimal directions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

open AffineCoordinates

/-- In an algebra over a commutative ring with two square-zero scalars `δ` and `ε`, the
elements `1 + δ a` and `1 + ε b` commute up to the factor `1 + ε δ (b a - a b)`. -/
theorem one_add_smul_commutator {S W : Type*} [CommRing S] [Ring W] [Algebra S W]
    (δ ε : S) (hδ : δ * δ = 0) (hε : ε * ε = 0) (a b : W) :
    (1 + δ • a) * (1 + (ε * δ) • (b * a - a * b)) * (1 + ε • b) =
      (1 + ε • b) * (1 + δ • a) := by
  have hδ' : ∀ x : S, δ * (δ * x) = 0 := fun x => by rw [← mul_assoc, hδ, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_sub, sub_mul, smul_sub, smul_add]
  simp only [mul_assoc, mul_comm, mul_left_comm, hε, hδ', zero_smul, mul_zero, add_zero, sub_zero]
  abel

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  {A : Type u} [CommRing A] [Algebra R A]

private local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- The Hopf coordinates of a point, as an element of the convolution algebra. -/
def hopfConv {S : Type u} [CommRing S] [Algebra R S] (x : AffinePoints G S) :
    WithConv (hopfAlgebra G →ₗ[R] S) :=
  toConv (((pointEquiv G (CommAlgCat.of R S)).symm x).hom.toLinearMap :
    hopfAlgebra G →ₗ[R] S)

theorem hopfConv_injective {S : Type u} [CommRing S] [Algebra R S] :
    Function.Injective (hopfConv G (S := S)) := by
  intro x y h
  apply (pointEquiv G (CommAlgCat.of R S)).symm.injective
  apply CommAlgCat.hom_ext
  apply AlgHom.toLinearMap_injective
  exact toConv_injective h

theorem hopfConv_affineMap {S T : Type u} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] (f : S →ₐ[R] T) (x : AffinePoints G S) :
    hopfConv G (affineMap G f x) = toConv (f.toLinearMap ∘ₗ (hopfConv G x).ofConv) := by
  obtain ⟨φ, rfl⟩ := (pointEquiv G (CommAlgCat.of R S)).surjective x
  rw [affineMap_apply, ← pointEquiv_comp]
  simp only [hopfConv, Equiv.symm_apply_apply]
  rfl

theorem hopfConv_mul {S : Type u} [CommRing S] [Algebra R S] (x y : AffinePoints G S) :
    hopfConv G (x * y) = hopfConv G x * hopfConv G y := by
  obtain ⟨φ, rfl⟩ := (pointEquiv G (CommAlgCat.of R S)).surjective x
  obtain ⟨ψ, rfl⟩ := (pointEquiv G (CommAlgCat.of R S)).surjective y
  have h : (pointEquiv G (CommAlgCat.of R S)) φ * (pointEquiv G (CommAlgCat.of R S)) ψ =
      pointEquiv G (CommAlgCat.of R S) (CommAlgCat.ofHom
        ((Algebra.TensorProduct.productMap φ.hom ψ.hom).comp
          (Bialgebra.comulAlgHom R (hopfAlgebra G)))) :=
    (pointEquiv_hopf_mul G φ.hom ψ.hom).symm
  rw [h]
  simp only [hopfConv, Equiv.symm_apply_apply, CommAlgCat.hom_ofHom]
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  exact DFunLike.congr_fun (Algebra.TensorProduct.productMap_eq_comp_map φ.hom ψ.hom) _

theorem hopfConv_one {S : Type u} [CommRing S] [Algebra R S] :
    hopfConv G (1 : AffinePoints G S) = 1 := by
  have h1 : (1 : AffinePoints G S) = affineMap G (Algebra.ofId R S)
      (pointEquiv G (CommAlgCat.of R R)
        (CommAlgCat.ofHom (Bialgebra.counitAlgHom R (hopfAlgebra G)))) := by
    rw [pointEquiv_hopf_counit, map_one]
  rw [h1, hopfConv_affineMap, hopfConv, Equiv.symm_apply_apply]
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  rfl

/-- A dual-number kernel point, pushed forward along an algebra map, has Hopf coordinates
`1` plus the image of its counit derivation. -/
theorem hopfConv_affineMap_lieKernel {S : Type u} [CommRing S] [Algebra R S]
    (f : DualNumber A →ₐ[R] S) (x : lieKernel G A) :
    hopfConv G (affineMap G f x.val) = 1 + toConv ((f.toLinearMap ∘ₗ
      (TrivSqZeroExt.inrHom A A).restrictScalars R) ∘ₗ
        (kernelCounitDerivationLinearEquiv G (Additive.ofMul x)).val.ofConv) := by
  have hred : hopfConv G (affineMap G (TrivSqZeroExt.fstHom R A A) x.val) = 1 := by
    have hx : reduction G x.val = 1 := x.property
    rw [reduction] at hx
    rw [hx, hopfConv_one]
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  have h1 : ((hopfConv G x.val).ofConv b).fst = algebraMap R A (Coalgebra.counit b) := by
    have h := congrArg (fun φ => φ.ofConv b) hred
    simp only [hopfConv_affineMap] at h
    exact h
  have h2 : ((hopfConv G x.val).ofConv b).snd =
      (kernelCounitDerivationLinearEquiv G (Additive.ofMul x)).val.ofConv b :=
    (kernelCounitDerivationLinearEquiv_eq_snd (G := G) (Additive.ofMul x) b).symm
  rw [hopfConv_affineMap]
  change f ((hopfConv G x.val).ofConv b) = algebraMap R S (Coalgebra.counit b) +
    f (TrivSqZeroExt.inr ((kernelCounitDerivationLinearEquiv G (Additive.ofMul x)).val.ofConv b))
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq ((hopfConv G x.val).ofConv b), map_add, h1, h2,
    ← TrivSqZeroExt.algebraMap_eq_inl, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]

variable (R) in
/-- For a commutative `R`-algebra `S` with an algebra map `incl : A → S` and an element `s` of
square zero, the algebra map `A[ε] → S` that is `incl` on `A` and sends `ε` to `s`. -/
def dualLift {S : Type u} [CommRing S] [Algebra R S] (incl : A →ₐ[R] S) (s : S) (hs : s * s = 0) :
    DualNumber A →ₐ[R] S :=
  DualNumber.lift ⟨(incl, s), hs, fun _ => Commute.all _ _⟩

theorem dualLift_inr {S : Type u} [CommRing S] [Algebra R S] (incl : A →ₐ[R] S) (s : S)
    (hs : s * s = 0) (a : A) :
    dualLift R incl s hs (TrivSqZeroExt.inr a) = s * incl a := by
  rw [dualLift, DualNumber.lift_apply_apply, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    map_zero, zero_add, mul_comm]

/-- A dual-number kernel point, pushed forward along `ε ↦ s`, has Hopf coordinates `1 + s D`,
where `D` is its counit derivation composed with `incl`. -/
theorem hopfConv_dualLift {S : Type u} [CommRing S] [Algebra R S] (incl : A →ₐ[R] S) (s : S)
    (hs : s * s = 0) (x : lieKernel G A) :
    hopfConv G (affineMap G (dualLift R incl s hs) x.val) =
      1 + s • AlgHom.convPostcomp incl
        (kernelCounitDerivationLinearEquiv G (Additive.ofMul x)).val := by
  rw [hopfConv_affineMap_lieKernel]
  congr 1
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  change dualLift R incl s hs (TrivSqZeroExt.inr _) = s • incl _
  rw [dualLift_inr, smul_eq_mul]

/-- The group commutator of a tangent vector `x` placed in a square-zero direction `δ` and a
tangent vector `z` placed in a square-zero direction `ε` is the bracket `⁅z, x⁆` placed in the
direction `ε δ`: `x_δ⁻¹ z_ε x_δ z_ε⁻¹ = ⁅z, x⁆_{εδ}`. -/
theorem commutator_dualLift {S : Type u} [CommRing S] [Algebra R S] (incl : A →ₐ[R] S)
    (δ ε : S) (hδ : δ * δ = 0) (hε : ε * ε = 0) (hεδ : (ε * δ) * (ε * δ) = 0)
    (x z : lieKernel G A) :
    (affineMap G (dualLift R incl δ hδ) x.val)⁻¹ * affineMap G (dualLift R incl ε hε) z.val *
        affineMap G (dualLift R incl δ hδ) x.val * (affineMap G (dualLift R incl ε hε) z.val)⁻¹ =
      affineMap G (dualLift R incl (ε * δ) hεδ)
        (Additive.toMul ⁅Additive.ofMul z, Additive.ofMul x⁆).val := by
  set X := affineMap G (dualLift R incl δ hδ) x.val
  set Z := affineMap G (dualLift R incl ε hε) z.val
  set K := affineMap G (dualLift R incl (ε * δ) hεδ)
    (Additive.toMul ⁅Additive.ofMul z, Additive.ofMul x⁆).val
  have h : X * K * Z = Z * X := by
    apply hopfConv_injective G
    rw [hopfConv_mul, hopfConv_mul, hopfConv_mul, hopfConv_dualLift, hopfConv_dualLift,
      hopfConv_dualLift, ofMul_toMul, kernelCounitDerivationLinearEquiv_lie, map_sub,
      map_mul, map_mul]
    exact one_add_smul_commutator _ _ hδ hε _ _
  calc X⁻¹ * Z * X * Z⁻¹ = X⁻¹ * (Z * X) * Z⁻¹ := by group
    _ = X⁻¹ * (X * K * Z) * Z⁻¹ := by rw [h]
    _ = K := by group

end Langlands.GroupScheme.Lie
