import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.Clifford.TensorFactor
import Langlands.Shimura.Unitary.HarrisCompactProduct
import Langlands.Shimura.Unitary.HarrisDistinguishedModuleProjectionStatement
import Langlands.Shimura.Unitary.HarrisDistinguishedMultiplicity

/-! # The irreducible distinguished multiplicity constituent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (harrisKInfinity n I d) V)
  (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (α : Representation ℂ (harrisScalarAtDistinguished n I d) E)

local notation "H" => harrisScalarAtDistinguished n I d
local notation "K_d" => specialUnitaryCompact n (n - 1)

set_option maxHeartbeats 600000 in
private theorem exists_distinguishedType (hGK : (harrisPair n I d).IsGKModule ρ π)
    {v : V} (hv : v ≠ 0) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : FiniteDimensional ℂ E)
      (α : Representation ℂ H E), α.IsIrreducible ∧
      (∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun h : H => ℓ (α h e)) ∧
      Nontrivial (HarrisMultiplicity ρ α) := by
  let β := ρ.comp (Subgroup.subtype H)
  let B := FiniteVectors.orbitSubrepresentation β v
  have : FiniteDimensional ℂ B.toSubmodule := by
    change FiniteDimensional ℂ (FiniteVectors.orbitSpan β v)
    let : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hGK.1 v
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ v)
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ h.val v
  let vB : B.toSubmodule := ⟨v, FiniteVectors.self_mem_orbitSpan β v⟩
  have : Nontrivial B.toSubmodule := ⟨⟨vB, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have ht : (⊤ : Subrepresentation B.toRepresentation) ≠ ⊥ := by
    intro h
    exact (top_ne_bot : (⊤ : Submodule ℂ B.toSubmodule) ≠ ⊥)
      (congrArg Subrepresentation.toSubmodule h)
  obtain ⟨S, -, hS⟩ := Langlands.Clifford.exists_isAtom_le B.toRepresentation ht
  let j : HarrisMultiplicity ρ S.toRepresentation :=
    { toLinearMap := B.toSubmodule.subtype.comp S.toSubmodule.subtype
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hirr := Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S hS
  let : S.toRepresentation.IsIrreducible := hirr
  have : Nontrivial S.toSubmodule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) S.toRepresentation.asModule
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : S.toSubmodule)
  refine ⟨S.toSubmodule, inferInstance, inferInstance, inferInstance, S.toRepresentation, hirr,
    ?_, ⟨⟨j, 0, ?_⟩⟩⟩
  · intro e ℓ
    have hl := j.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)
    convert (hGK.2.1 (j e) (ℓ.comp j.toLinearMap.leftInverse)).comp
      (continuous_subtype_val : Continuous fun h : H => h.val) using 1
    funext h
    change ℓ (S.toRepresentation h e) = ℓ (j.toLinearMap.leftInverse (ρ h.val (j e)))
    have heq : j.toLinearMap (S.toRepresentation h e) = ρ h.val (j e) :=
      Representation.IntertwiningMap.isIntertwining S.toRepresentation β j h e
    exact congrArg ℓ ((hl (S.toRepresentation h e)).symm.trans
      (congrArg j.toLinearMap.leftInverse heq))
  · intro h
    apply he₀
    apply hj
    exact (congrArg (fun T : HarrisMultiplicity ρ S.toRepresentation => T e₀) h).trans (map_zero j)

private def evaluate (e : E) :
    (harrisMultiplicityRepresentation ρ α).IntertwiningMap (ρ.comp (harrisDistinguishedCompact d)) where
  toLinearMap :=
    { toFun := fun T => T e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' := fun _ => LinearMap.ext fun _ => rfl

private theorem multiplicityGKUnitary (hGK : (harrisPair n I d).IsGKModule ρ π)
    (hu : IsHarrisEssentiallyUnitarizable ρ π) [α.IsIrreducible] {e : E} (he : e ≠ 0) :
    IsSpecialUnitaryGKModule n (n - 1) (harrisMultiplicityRepresentation ρ α)
      (harrisMultiplicityLie ρ π α hGK) ∧
    IsSpecialUnitaryUnitarizable n (n - 1) (harrisMultiplicityRepresentation ρ α)
      (harrisMultiplicityLie ρ π α hGK) := by
  let j := evaluate ρ α e
  have hj : Function.Injective j := intertwiner_eval_injective α _ he
  have hl := j.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)
  have h := isSpecialUnitaryGKModule_restrict d hGK
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T
    exact (FiniteVectors.isFiniteVector_map_iff j hj T).mp (h.1 (j T))
  · intro T ℓ
    convert h.2.1 (j T) (ℓ.comp j.toLinearMap.leftInverse) using 1
    funext k
    change _ = ℓ (j.toLinearMap.leftInverse (j.toLinearMap (harrisMultiplicityRepresentation ρ α k T)))
    rw [hl]
  · intro γ Y hγ hY T ℓ
    have hd := h.2.2.1 γ Y hγ hY (j T) (ℓ.comp j.toLinearMap.leftInverse)
    have heq (D : Module.End ℂ (HarrisMultiplicity ρ α)) :
        ℓ (j.toLinearMap.leftInverse (j.toLinearMap (D T))) = ℓ (D T) := by rw [hl]
    change HasDerivAt
      (fun t => ℓ (j.toLinearMap.leftInverse (j.toLinearMap (harrisMultiplicityRepresentation ρ α (γ t) T))))
      (ℓ (j.toLinearMap.leftInverse (j.toLinearMap (harrisMultiplicityLie ρ π α hGK Y T)))) 0 at hd
    simpa only [heq] using hd
  · intro k X Y hY T
    apply hj
    exact h.2.2.2 k X Y hY (j T)
  · obtain ⟨b, hb⟩ := isSpecialUnitaryUnitarizable_restrict d hu
    exact ⟨b.comap j hj, fun X hX T S => hb X hX (j T) (j S)⟩

private theorem admissibleMultiplicity (hn : 0 < n) [FiniteDimensional ℂ E]
    [α.IsIrreducible] {e : E} (he : e ≠ 0) (hρ : IsAdmissibleGKModule ρ)
    (hα : ∀ (u : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun h : H => ℓ (α h u)) :
    IsAdmissibleGKModule (harrisMultiplicityRepresentation ρ α) := by
  classical
  intro m τ hτ
  let U := Fin m → ℂ
  let η : Representation ℂ K_d U :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Module.End ℂ U).toRingEquiv.toMonoidHom.comp τ
  let ξ := Representation.tprod (η.comp (MonoidHom.fst K_d H)) (α.comp (MonoidHom.snd K_d H))
  let β := ρ.comp (harrisCompactProduct (n := n) d)
  have hξ (u : U ⊗[ℂ] E) (ℓ : (U ⊗[ℂ] E) →ₗ[ℂ] ℂ) :
      Continuous fun p : K_d × H => ℓ (ξ p u) := by
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      let b := Module.finBasis ℂ E
      have hx : Continuous fun p : K_d × H => η p.1 x :=
        (hτ.comp continuous_fst).matrix_mulVec continuous_const
      have hy (p : K_d × H) : ℓ (ξ p (x ⊗ₜ[ℂ] y)) =
          ∑ i, b.repr (α p.2 y) i * ℓ (η p.1 x ⊗ₜ[ℂ] b i) := by
        change ℓ (η p.1 x ⊗ₜ[ℂ] α p.2 y) = _
        conv_lhs => rw [← b.sum_repr (α p.2 y)]
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul]
      simp_rw [hy]
      apply continuous_finsetSum
      intro i _
      exact ((hα y (b.coord i)).comp continuous_snd).mul
        ((ℓ.comp (TensorProduct.mk ℂ U E |>.flip (b i))).continuous_of_finiteDimensional.comp hx)
    | add x y hx hy =>
      convert hx.add hy using 1
      funext p
      exact (congrArg ℓ ((ξ p).map_add x y)).trans (ℓ.map_add _ _)
  let : FiniteDimensional ℂ (ξ.IntertwiningMap β) :=
    finiteDimensional_intertwiningMap_of_isQuotientMap _ (isQuotientMap_harrisCompactProduct d hn)
      ξ ρ hξ hρ
  let F : gkIntertwiners (harrisMultiplicityRepresentation ρ α) m τ →ₗ[ℂ] ξ.IntertwiningMap β :=
    { toFun := fun T =>
        { toLinearMap := (harrisMultiplicityEval ρ α).comp (TensorProduct.map T.val LinearMap.id)
          isIntertwining' := fun p => by
            apply TensorProduct.ext'
            intro x u
            change T.val (τ p.1 *ᵥ x) (α p.2 u) = ρ (harrisDistinguishedCompact d p.1 * p.2.val) (T.val x u)
            rw [T.property p.1 x, harrisMultiplicityRepresentation_apply, map_mul, Module.End.mul_apply]
            exact congrArg (ρ (harrisDistinguishedCompact d p.1))
              (Representation.IntertwiningMap.isIntertwining α _ (T.val x) p.2 u) }
      map_add' := fun T S => Representation.IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl
      map_smul' := fun c T => Representation.IntertwiningMap.ext <| TensorProduct.ext' fun _ _ => rfl }
  refine Module.Finite.of_injective F fun T S h => Subtype.ext (LinearMap.ext fun x => ?_)
  exact intertwiner_eval_injective α _ he
    (congrArg (fun Q : ξ.IntertwiningMap β => Q (x ⊗ₜ[ℂ] e)) h)

private theorem tensorCoordinateIntertwines {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} [DecidableEq J] (b : Module.Basis J ℂ E) (i : J) (A : Module.End ℂ M)
    (t : M ⊗[ℂ] E) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map A LinearMap.id t) i =
      A (TensorProduct.equivFinsuppOfBasisRight b t i) := by
  let L : M ⊗[ℂ] E →ₗ[ℂ] M := (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap
  have h : L.comp (TensorProduct.map A LinearMap.id) = A.comp L := by
    apply TensorProduct.ext'
    intro u e
    change TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map A LinearMap.id (u ⊗ₜ[ℂ] e)) i = _
    simp [L]
  exact LinearMap.congr_fun h t

private theorem evalInverseIntertwines (Q : (HarrisMultiplicity ρ α ⊗[ℂ] E) ≃ₗ[ℂ] V)
    (hQ : Q.toLinearMap = harrisMultiplicityEval ρ α)
    (A : Module.End ℂ (HarrisMultiplicity ρ α)) (B : Module.End ℂ V)
    (h : ∀ T u, (A T) u = B (T u)) (w : V) :
    Q.symm (B w) = TensorProduct.map A LinearMap.id (Q.symm w) := by
  have hcomp : Q.toLinearMap.comp (TensorProduct.map A LinearMap.id) = B.comp Q.toLinearMap := by
    rw [hQ]
    apply TensorProduct.ext'
    exact h
  apply Q.injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    (LinearMap.congr_fun hcomp (Q.symm w)).symm

/-- The irreducible admissible unitarizable distinguished constituent detects each nonzero vector. -/
theorem harrisDistinguishedModuleProjection : HarrisDistinguishedModuleProjectionStatement := by
  classical
  intro n hn I _ _ d V _ _ ρ π hGK hirr hadm hu v hv
  obtain ⟨E, _, _, _, α, hα, hαcont, hX⟩ := exists_distinguishedType ρ π hGK hv
  let : α.IsIrreducible := hα
  let : Nontrivial (HarrisMultiplicity ρ α) := hX
  have : Nontrivial E := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (harrisScalarAtDistinguished n I d)) α.asModule
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  let ρX := harrisMultiplicityRepresentation ρ α
  let πX := harrisMultiplicityLie ρ π α hGK
  obtain ⟨hXgk, hXu⟩ := multiplicityGKUnitary ρ π α hGK hu he
  refine ⟨HarrisMultiplicity ρ α, inferInstance, inferInstance, ρX, πX, hXgk,
    isIrreducibleGKModule_harrisMultiplicity ρ π α hn' hGK hirr he,
    admissibleMultiplicity ρ α hn' he hadm hαcont, hXu, ?_⟩
  let Q := LinearEquiv.ofBijective (harrisMultiplicityEval ρ α)
    (harrisMultiplicityEval_bijective ρ π α hn' hGK hirr he)
  have hqv : Q.symm v ≠ 0 := by simpa using hv
  obtain ⟨i, hi⟩ := TensorMultiplicity.exists_coefficient_ne_zero ρX hqv
  let b := Module.Free.chooseBasis ℂ E
  let T := (TensorMultiplicity.coefficient ρX b i).toLinearMap.comp Q.symm.toLinearMap
  refine ⟨T, hi, ?_, ?_⟩
  · intro k w
    change TensorProduct.equivFinsuppOfBasisRight b (Q.symm (ρ (harrisDistinguishedCompact d k) w)) i = _
    rw [evalInverseIntertwines ρ α Q rfl (ρX k) (ρ (harrisDistinguishedCompact d k))
      (fun _ _ => rfl) w]
    exact tensorCoordinateIntertwines b i (ρX k) (Q.symm w)
  · intro Y w
    change TensorProduct.equivFinsuppOfBasisRight b (Q.symm (π (harrisDistinguishedLie d Y) w)) i = _
    rw [evalInverseIntertwines ρ α Q rfl (πX Y) (π (harrisDistinguishedLie d Y))
      (fun _ _ => rfl) w]
    exact tensorCoordinateIntertwines b i (πX Y) (Q.symm w)

end Langlands.Shimura
