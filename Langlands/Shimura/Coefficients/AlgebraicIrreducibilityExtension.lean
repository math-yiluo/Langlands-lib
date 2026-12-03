import Langlands.LinearAlgebra.IrreducibleRepresentationSpan
import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Shimura.Coefficients.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Irreducibility of algebraic coefficient actions after field extension -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

open scoped TensorProduct MonoidAlgebra

variable {k A W : Type} [Field k] [Ring A] [Algebra k A] [AddCommGroup W] [Module k W]
  {σ : AlgebraInvolution k A} (ρ : σ.AlgebraicRepresentation W)

/-- The linear representation of the `S`-point group underlying the algebraic action. -/
abbrev pointRepresentation (S : Type) [CommRing S] [Algebra k S] :
    Representation S (σ.Points S) (S ⊗[k] W) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act S)

variable {S T : Type} [Field S] [Field T] [Algebra k S] [Algebra k T]

private theorem basisCoord_map {J : Type} (b : Module.Basis J k W) (f : S →ₐ[k] T)
    (x : S ⊗[k] W) (i : J) :
    (b.baseChange T).repr (f.toLinearMap.rTensor W x) i = f ((b.baseChange S).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, Module.Basis.baseChange_repr_tmul, map_smul]
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]

private theorem actionMatrix_map {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J k W)
    (f : S →ₐ[k] T) (g : σ.Points S) :
    (LinearMap.toMatrixAlgEquiv (b.baseChange S) (ρ.pointRepresentation S g)).map f =
      LinearMap.toMatrixAlgEquiv (b.baseChange T) (ρ.pointRepresentation T (σ.pointsMap f g)) := by
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply,
    Module.Basis.baseChange_apply]
  have huv := ρ.naturality f g ((1 : S) ⊗ₜ[k] b j)
  change (ρ.act T (σ.pointsMap f g)) (f.toLinearMap.rTensor W (1 ⊗ₜ[k] b j)) = _ at huv
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, _root_.map_one] at huv
  change f ((b.baseChange S).repr (ρ.act S g (1 ⊗ₜ[k] b j)) i) =
    (b.baseChange T).repr (ρ.act T (σ.pointsMap f g) (1 ⊗ₜ[k] b j)) i
  rw [huv, basisCoord_map b]

/-- For a finite-dimensional coefficient space, irreducibility of the `S`-point action
over an algebraically closed field `S` carries to the `T`-point action along a `k`-algebra
embedding `S → T`. -/
theorem isIrreducible_pointRepresentation_of_extension [FiniteDimensional k W] [IsAlgClosed S]
    (f : S →ₐ[k] T) (hirr : (ρ.pointRepresentation S).IsIrreducible) :
    (ρ.pointRepresentation T).IsIrreducible := by
  classical
  let : (ρ.pointRepresentation S).IsIrreducible := hirr
  let b := Module.finBasis k W
  let J := Fin (Module.finrank k W)
  let ψS : S[σ.Points S] →ₐ[S] Matrix J J S :=
    (LinearMap.toMatrixAlgEquiv (b.baseChange S)).toAlgHom.comp (ρ.pointRepresentation S).asAlgebraHom
  let ψT : T[σ.Points T] →ₐ[T] Matrix J J T :=
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).toAlgHom.comp (ρ.pointRepresentation T).asAlgebraHom
  let P := ψT.range.toSubmodule
  have hψS : Function.Surjective ψS :=
    (LinearMap.toMatrixAlgEquiv (b.baseChange S)).surjective.comp
      (Langlands.LinearAlgebra.asAlgebraHom_surjective_of_irreducible (ρ.pointRepresentation S))
  have hImg (a : S[σ.Points S]) : (ψS a).map f ∈ P := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨MonoidAlgebra.of T _ (σ.pointsMap f g), ?_⟩
      change ψT (MonoidAlgebra.of T _ (σ.pointsMap f g)) = _
      simpa only [ψS, ψT, AlgHom.comp_apply, Representation.asAlgebraHom_of, AlgEquiv.coe_toAlgHom]
        using (actionMatrix_map ρ b f g).symm
    | add a a' ha ha' =>
      have hadd : (ψS a + ψS a').map f = (ψS a).map f + (ψS a').map f := by
        ext i j
        exact map_add f _ _
      rw [map_add, hadd]
      exact P.add_mem ha ha'
    | smul c a ha =>
      have hsmul (M : Matrix J J S) : (c • M).map f = f c • M.map f := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_mul]
      rw [map_smul, hsmul]
      exact P.smul_mem (f c) ha
  have hP (i j : J) : Matrix.single i j (1 : T) ∈ P := by
    obtain ⟨a, ha⟩ := hψS (Matrix.single i j 1)
    have h := hImg a
    rw [ha, Matrix.map_single _ _ _ f, _root_.map_one] at h
    exact h
  have hψ (M : Matrix J J T) : M ∈ P := by
    rw [Matrix.matrix_eq_sum_single M]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    have hs := P.smul_mem (M i j) (hP i j)
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using hs
  have hT : Function.Surjective (ρ.pointRepresentation T).asAlgebraHom := by
    intro F
    obtain ⟨a, ha⟩ := hψ ((LinearMap.toMatrixAlgEquiv (b.baseChange T)) F)
    exact ⟨a, (LinearMap.toMatrixAlgEquiv (b.baseChange T)).injective ha⟩
  have hW : Nontrivial W := by
    by_contra hn
    have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hn
    exact not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (S ⊗[k] W))
      (IsSimpleModule.nontrivial S[σ.Points S] (ρ.pointRepresentation S).asModule)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hTw : (1 : T) ⊗ₜ[k] w ≠ 0 := Langlands.TensorMultiplicity.tmul_ne_zero one_ne_zero hw
  have hNT : Nontrivial (T ⊗[k] W) := ⟨⟨_, 0, hTw⟩⟩
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hNT, fun x hx y => ?_⟩
  let e := (ρ.pointRepresentation T).asModuleEquiv
  have hv : e x ≠ 0 := by simpa only [ne_eq, e.map_eq_zero_iff] using hx
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero T hv
  let D : Module.End T (T ⊗[k] W) := (LinearMap.toSpanSingleton T _ ((ℓ (e x))⁻¹ • e y)).comp ℓ
  have hd : D (e x) = e y := by
    change ℓ (e x) • ((ℓ (e x))⁻¹ • e y) = e y
    rw [smul_smul, mul_inv_cancel₀ hℓ, one_smul]
  obtain ⟨a, ha⟩ := hT D
  refine ⟨a, e.injective ?_⟩
  change e (a • x) = e y
  rw [Representation.asModuleEquiv_map_smul]
  exact (congrArg (fun L : Module.End T (T ⊗[k] W) => L (e x)) ha).trans hd

/-- For a finite-dimensional coefficient space, absolute irreducibility gives an irreducible
point representation over any algebraically closed extension of the coefficient field. -/
theorem isIrreducible_pointRepresentation_of_absolute [FiniteDimensional k W] [IsAlgClosed T]
    (hirr : (ρ.pointRepresentation (AlgebraicClosure k)).IsIrreducible) :
    (ρ.pointRepresentation T).IsIrreducible :=
  ρ.isIrreducible_pointRepresentation_of_extension (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] T) hirr

end Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation
