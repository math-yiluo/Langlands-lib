import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateFieldAction
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCoordinatesProof

/-! # The regular representation over the field of twisted Frobenius -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Polynomial IntermediateField

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem matrixAction {M : Type} [Field M] [NumberField M] (g : M)
    {R : Type} [Ring R] [Algebra ℚ R] (x : R) (h : minpoly ℚ x = minpoly ℚ g) :
    let I := Fin (Module.finrank ℚ⟮g⟯ M)
    ∃ ρ : M →ₐ[ℚ] Matrix I I R, ρ g = Matrix.scalar I x := by
  let F := ℚ⟮g⟯
  let I := Fin (Module.finrank F M)
  let z := AdjoinSimple.gen ℚ g
  let e := adjoinRootEquivAdjoin ℚ (IsIntegral.of_finite ℚ g)
  let ψ : AdjoinRoot (minpoly ℚ g) →ₐ[ℚ] R :=
    Ideal.Quotient.liftₐ (Ideal.span {minpoly ℚ g}) (aeval x) (by
      intro f hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, ← h, minpoly.aeval, zero_mul])
  let σ : F →ₐ[ℚ] R := ψ.comp e.symm.toAlgHom
  have hz : σ z = x := by
    change ψ (e.symm z) = x
    rw [show z = e (AdjoinRoot.root _) from (adjoinRootEquivAdjoin_apply_root ℚ _).symm,
      e.symm_apply_apply]
    change aeval x (X : ℚ[X]) = x
    exact aeval_X x
  let b := Module.finBasis F M
  let L := Algebra.leftMulMatrix b
  let ρ := (σ.toRingHom.mapMatrix (m := I)).comp L.toRingHom
  refine ⟨ρ.toRatAlgHom, ?_⟩
  change σ.toRingHom.mapMatrix (L (algebraMap F M z)) = Matrix.scalar I x
  rw [L.commutes]
  change σ.toRingHom.mapMatrix (Matrix.scalar I z) = _
  ext i j
  change σ (Matrix.scalar I z i j) = _
  by_cases hij : i = j <;> simp only [Matrix.scalar_apply, Matrix.diagonal_apply, hij,
    ite_true, ite_false, hz, map_zero]

private theorem powerTwist (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) (m : ℕ) :
    ∃ (P : AbelianScheme (Spec (.of k))) (w : (EndP p P)ˣ)
      (e : End0 P ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 A)),
      e (endPToEnd0 p P w * endToEnd0 P (fieldFrobenius P)) =
        Matrix.scalar _ (endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)) := by
  obtain ⟨P, ι, π, _, _, H⟩ := virtualPowerCoordinates A m
  obtain ⟨eP, hP⟩ := H (PrimeLocalIntegers p) (PrimeToPCategory p _)
    (CoefficientExtension.inclusion (PrimeLocalIntegers p))
  obtain ⟨e, h⟩ := H ℚ (RationalCategory _) Rationalization.inclusion
  change EndP p P ≃ₐ[PrimeLocalIntegers p] Matrix (Fin m) (Fin m) (EndP p A) at eP
  change End0 P ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 A) at e
  change ∀ (f : EndP p P) i j, (eP f i j).asHom = compP p A P A (homToHomP p (ι j))
    (compP p P P A f.asHom (homToHomP p (π i))) at hP
  change ∀ (f : End0 P) i j, (e f i j).asHom = comp0 A P A (homToHom0 (ι j))
    (comp0 P P A f.asHom (homToHom0 (π i))) at h
  let w := Units.map eP.symm.toMonoidHom (Units.map (Matrix.scalar (Fin m)).toMonoidHom u)
  have hw : eP w = Matrix.scalar _ u.val := eP.apply_symm_apply _
  refine ⟨P, w, e, ?_⟩
  apply Matrix.ext
  intro i j
  have hentry : e (endPToEnd0 p P w) i j = endPToEnd0 p A (eP w i j) := by
    apply End.ext
    rw [h]
    change comp0 A P A (homToHom0 (ι j))
        (comp0 P P A (homPToHom0 p P P w.val.asHom) (homToHom0 (π i))) =
      homPToHom0 p A A (eP w i j).asHom
    rw [hP]
    rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP, homPToHom0_homToHomP]
  rw [hw] at hentry
  have ht : Matrix.scalar (Fin m) (endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)) i j =
      e (endPToEnd0 p P w) i j * endToEnd0 A (fieldFrobenius A) := by
    rw [hentry]
    by_cases hij : i = j <;> 
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, hij, ite_true, ite_false, map_zero, zero_mul]
  rw [ht]
  apply End.ext
  rw [End.mul_asHom, h, h, End.mul_asHom]
  change comp0 A P A (homToHom0 (ι j)) (comp0 P P A
      (comp0 P P P (homToHom0 (fieldFrobenius P).asHom) (endPToEnd0 p P w).asHom)
      (homToHom0 (π i))) = comp0 A A A (homToHom0 (fieldFrobenius A).asHom)
      (comp0 A P A (homToHom0 (ι j))
        (comp0 P P A (endPToEnd0 p P w).asHom (homToHom0 (π i))))
  rw [comp0_assoc, ← comp0_assoc, comp0_homToHom0, ← fieldFrobenius_naturality,
    ← comp0_homToHom0, comp0_assoc]

theorem virtualFiniteFieldAction (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) {M : Type} [Field M] [NumberField M]
    (g : M) : VirtualFiniteFieldActionStatement p A u g := by
  intro hA hx
  let I := Fin (Module.finrank ℚ⟮g⟯ M)
  let : Nonempty I := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨ρ, hρ⟩ := matrixAction g _ hx
  obtain ⟨B, w, e, he⟩ := powerTwist p A u (Module.finrank ℚ⟮g⟯ M)
  refine ⟨B, w, e, e.symm.toAlgHom.comp ρ, e.symm.injective.comp ρ.injective, ?_, ?_⟩
  · apply e.injective
    exact (e.apply_symm_apply _).trans (hρ.trans he.symm)
  · exact (e.apply_symm_apply _).trans hρ

end Langlands.Shimura.PEL.KottwitzPointCount
