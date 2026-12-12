import Langlands.Representation.RealReductive.ComplexRegularUnitaryPrincipalSeriesProof
import Langlands.Representation.RealReductive.ComplexGroupTwist
import Langlands.Representation.RealReductive.ComplexRegularUnitaryStatement
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignTensor

/-!
# Uniqueness and `θ`-stability of the regular unitary representations of `GL_n(ℂ)`

For strictly decreasing `κ`:

* `exists_highestWeight_witness`: a finite-dimensional irreducible representation of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` of highest weight `(-w₀κ, κ)` exists (the Library's tensor model
  `UnitaryEulerPoincare.tensorLie` for `n ≥ 1`).
* `regularUnitary_unique`: two unitary irreducible representations with the infinitesimal
  character of `(-w₀κ, κ)` are unitarily equivalent.
* `regularUnitary_twist`: such a representation `P` is unitarily equivalent to `P ∘ θ` for
  `θ(g) = σ(g)⁻¹`, `σ(X) = J X* J`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean Langlands.Algebra
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## A finite-dimensional witness -/

/-- **A finite-dimensional irreducible representation of highest weight `(-w₀κ, κ)`.** -/
theorem exists_highestWeight_witness (κ : Fin n → ℤ) (hκ : StrictAnti κ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W),
      FiniteDimensional ℂ W ∧ IsIrreducibleLieRepresentation ρ ∧
        IsHarrisUnitaryHighestWeight ρ (baseChangeWeight κ) := by
  cases n with
  | zero =>
    refine ⟨ℂ, inferInstance, inferInstance, 0, inferInstance, ⟨inferInstance, fun W _ => ?_⟩,
      ⟨1, one_ne_zero, fun X _ => rfl, fun X _ => ?_⟩⟩
    · exact eq_bot_or_eq_top W
    · simp
  | succ m =>
    set κ' : Fin (m + 1) → ℤ := fun k => -κ k.rev with hκ'
    have hanti : Antitone κ' := by
      intro a b hab
      simp only [hκ', neg_le_neg_iff]
      exact hκ.antitone (Fin.rev_le_rev.mpr hab)
    have hwt : (fun b => baseChangeWeight κ' (!b)) = baseChangeWeight κ := by
      funext b k
      cases b <;> simp [baseChangeWeight, hκ', Fin.rev_rev]
    refine ⟨_, inferInstance, inferInstance, UnitaryEulerPoincare.tensorLie κ', inferInstance,
      UnitaryEulerPoincare.tensorLie_irreducible κ', ?_⟩
    rw [← hwt]
    exact UnitaryEulerPoincare.tensorLie_highestWeight κ' hanti

/-! ## Uniqueness -/

/-- The isomorphism of the `U(n)`-finite vectors of `P` with the principal series intertwines
`kRep P` and `gkLie P`. -/
theorem principalSeries_intertwines (P : ComplexGroupRepresentation n)
    (ds : List ComplexCharacterData)
    (S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) ≃ₗ[ℂ]
      (complexFinite n P.action).toSubmodule)
    (hK : ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (g : ComplexGroup n),
      (k : Matrix (Fin n) (Fin n) ℂ) = matrixOf g →
      ∀ x, (S (complexStandardRep n ds k x) : P.Space) = P.action g (S x : P.Space))
    (hL : ∀ (X : MatrixAlgebra n) x,
      S (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X ()) x) = P.lie (complexification X) (S x)) :
    (∀ k x, S (complexStandardRep n ds k x) = kRep P k (S x)) ∧
      ∀ Y x, S (complexStandardLie n ds Y x) = gkLie P Y (S x) := by
  refine ⟨fun k x => Subtype.ext ((hK k (unitaryUnit k) rfl x).trans (kRep_apply_coe P k _).symm),
    fun Y x => ?_⟩
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      gkLie_tmul, one_smul]
    exact congrArg (z • ·) (hL (fun _ => X) x)
  | add Y₁ Y₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]

/-- **Uniqueness.** Two unitary irreducible representations with the infinitesimal character of
`(-w₀κ, κ)` are unitarily equivalent. -/
theorem regularUnitary_unique (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (P P' : ComplexGroupRepresentation n)
    (hP : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ))
    (hP' : HasInfinitesimalCharacterOfWeight P'.lie (baseChangeWeight κ)) :
    ∃ U : P.Space ≃ₗᵢ[ℂ] P'.Space, ∀ (g : ComplexGroup n) (x : P.Space),
      U (P.action g x) = P'.action g (U x) := by
  obtain ⟨χ, hχe, hχw, S, hSK, hSL⟩ := complexRegularUnitaryPrincipalSeries n κ hκ P hP
  obtain ⟨χ', hχe', hχw', S', hSK', hSL'⟩ := complexRegularUnitaryPrincipalSeries n κ hκ P' hP'
  have hχχ : χ' = χ := funext fun i =>
    ComplexPermutation.eq_of_params (by rw [hχw, hχw']) (by rw [hχe, hχe'])
  subst hχχ
  obtain ⟨hK1, hL1⟩ := principalSeries_intertwines P _ S hSK hSL
  obtain ⟨hK2, hL2⟩ := principalSeries_intertwines P' _ S' hSK' hSL'
  refine exists_unitary_equiv_of_gk P P' (S.symm.trans S') (fun k x => ?_) (fun Y x => ?_)
  · have h : S.symm (kRep P k x) = complexStandardRep n (List.ofFn χ') k (S.symm x) := by
      apply S.injective
      rw [LinearEquiv.apply_symm_apply, hK1, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.trans_apply, h, hK2, LinearEquiv.trans_apply]
  · have h : S.symm (gkLie P Y x) = complexStandardLie n (List.ofFn χ') Y (S.symm x) := by
      apply S.injective
      rw [LinearEquiv.apply_symm_apply, hL1, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.trans_apply, h, hL2, LinearEquiv.trans_apply]

/-! ## `θ`-stability -/

theorem lift_comp_map {L L' V : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L']
    [LieAlgebra ℂ L'] [AddCommGroup V] [Module ℂ V] (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ψ : L' →ₗ⁅ℂ⁆ L) (u : UniversalEnvelopingAlgebra ℂ L') :
    UniversalEnvelopingAlgebra.lift ℂ (π.comp ψ) u =
      UniversalEnvelopingAlgebra.lift ℂ π (LieEnvelopingEquiv.map ψ u) := by
  change _ = ((UniversalEnvelopingAlgebra.lift ℂ π).comp (LieEnvelopingEquiv.map ψ)) u
  congr 1
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ (π.comp ψ) (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.lift ℂ π
      (LieEnvelopingEquiv.map ψ (UniversalEnvelopingAlgebra.ι ℂ X))
  rw [LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]

/-- **The factor characters of `π ∘ twistHarris`.** -/
theorem lift_twistHarris_centralElement {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) (wt : Bool → Fin n → ℤ)
    (hπ : ∀ b z, UniversalEnvelopingAlgebra.lift ℂ π (centralElement b z) =
      VermaShifted.upperCharacter n (fun p => (wt b p : ℂ)) z • 1)
    (J : Matrix (Fin n) (Fin n) ℂ) (hJ2 : J * J = 1) (b : Bool) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (π.comp (twistHarris J hJ2)) (centralElement b z) =
      VermaShifted.upperCharacter n (fun i => -(wt (!b) i.rev : ℂ)) z • 1 := by
  rw [lift_centralElement]
  cases b
  · have hcomp : (π.comp (twistHarris J hJ2)).comp (blockHom false) =
        (π.comp (blockHom true)).comp (twistLie J.transpose (transpose_mul_self_of hJ2)) :=
      LieHom.ext fun A => by
        simp only [LieHom.comp_apply, twistHarris_blockHom_false]
    have hsurj := twistLie_surjective J.transpose (transpose_mul_self_of hJ2)
    rw [hcomp, lift_comp_map]
    change UniversalEnvelopingAlgebra.lift ℂ (π.comp (blockHom true))
      (envCenter _ hsurj z : VermaGL.glU n) = _
    rw [← lift_centralElement, hπ, upperCharacter_twist]
    rfl
  · have hcomp : (π.comp (twistHarris J hJ2)).comp (blockHom true) =
        (π.comp (blockHom false)).comp (twistLie J hJ2) :=
      LieHom.ext fun A => by
        simp only [LieHom.comp_apply, twistHarris_blockHom_true]
    have hsurj := twistLie_surjective J hJ2
    rw [hcomp, lift_comp_map]
    change UniversalEnvelopingAlgebra.lift ℂ (π.comp (blockHom false))
      (envCenter _ hsurj z : VermaGL.glU n) = _
    rw [← lift_centralElement, hπ, upperCharacter_twist]
    rfl

theorem baseChangeWeight_twist (κ : Fin n → ℤ) (b : Bool) :
    (fun i => -((baseChangeWeight κ (!b) i.rev : ℤ) : ℂ)) =
      fun i => ((baseChangeWeight κ b i : ℤ) : ℂ) := by
  funext i
  cases b <;> simp [baseChangeWeight, Fin.rev_rev]

/-- `P ∘ θ` has the infinitesimal character of `(-w₀κ, κ)`. -/
theorem hasInfinitesimalCharacterOfWeight_twistRep (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (P : ComplexGroupRepresentation n)
    (hP : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ)) :
    HasInfinitesimalCharacterOfWeight (twistRep σ hJ hσ P).lie (baseChangeWeight κ) := by
  obtain ⟨W, _, _, ρ, hfin, hirr, hhw⟩ := exists_highestWeight_witness κ hκ
  refine hasInfinitesimalCharacterOfWeight_of_block _ _ (fun b z => ?_) W ρ hirr hhw
  have hP' := fun b z => lift_centralElement_of_hasInfinitesimalCharacterOfWeight P.lie _ hP b z
  have h := lift_twistHarris_centralElement P.lie _ hP' J (signatureForm_mul_self hσ) b z
  set F := ((LinearEquiv.ofEq _ _ (complexFinite_twist σ hJ hσ P)).symm.conjAlgEquiv ℂ).toAlgHom
  have hlift : UniversalEnvelopingAlgebra.lift ℂ (twistRep σ hJ hσ P).lie =
      F.comp (UniversalEnvelopingAlgebra.lift ℂ
        (P.lie.comp (twistHarris J (signatureForm_mul_self hσ)))) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (twistLieAction σ hJ hσ P)
        (UniversalEnvelopingAlgebra.ι ℂ X) =
      F (UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (twistHarris J (signatureForm_mul_self hσ)))
        (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [hlift]
  refine (congrArg F h).trans ?_
  rw [map_smul, map_one, baseChangeWeight_twist]
  rfl

/-- **`θ`-stability.** -/
theorem regularUnitary_twist (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (P : ComplexGroupRepresentation n)
    (hP : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ)) :
    ∃ U : P.Space ≃ₗᵢ[ℂ] P.Space, ∀ (g : ComplexGroup n) (x : P.Space),
      U (P.action g x) = P.action (σ.inverseUnits g) (U x) :=
  regularUnitary_unique κ hκ P (twistRep σ hJ hσ P) hP
    (hasInfinitesimalCharacterOfWeight_twistRep κ hκ σ hJ hσ P hP)

/-! ## The infinitesimal character of a principal-series model -/

/-- The regular weight `λ = -w₀κ + ρ` as the inducing characters: exponent `0` and weight
`2λ_i`. -/
def regularCharacter (κ : Fin n → ℤ) (i : Fin n) : ComplexCharacterData :=
  characterOfParams (2 * baseChangeWeight κ false i + (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) 0

theorem zExponent_regularCharacter (κ : Fin n → ℤ) (i : Fin n) :
    ComplexCharacterData.zExponent (regularCharacter κ i) =
      (baseChangeWeight κ false i : ℂ) + Langlands.Automorphic.ComplexPlaceParameter.rho n i := by
  simp only [ComplexCharacterData.zExponent, regularCharacter, characterOfParams_exponent,
    characterOfParams_weight, Langlands.Automorphic.ComplexPlaceParameter.rho]
  push_cast
  ring

theorem zBarExponent_regularCharacter (κ : Fin n → ℤ) (i : Fin n) :
    ComplexCharacterData.zBarExponent (regularCharacter κ i) =
      (baseChangeWeight κ true i.rev : ℂ) +
        Langlands.Automorphic.ComplexPlaceParameter.rho n i.rev := by
  simp only [ComplexCharacterData.zBarExponent, regularCharacter, characterOfParams_exponent,
    characterOfParams_weight, Langlands.Automorphic.ComplexPlaceParameter.rho, baseChangeWeight,
    Bool.false_eq_true, ite_false, ite_true, Fin.val_rev]
  have hi := i.isLt
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The factor characters of the regular principal series.** -/
theorem envelopingAction_regular (κ : Fin n → ℤ) (b : Bool) (z : VermaGL.center n) :
    envelopingAction (complexStandardLie n (List.ofFn (regularCharacter κ)))
        (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)) =
      algebraMap ℂ _ (VermaShifted.upperCharacter n (fun p => (baseChangeWeight κ b p : ℂ)) z) := by
  apply ComplexStandardCentralCharacter.envelopingAction_blockEnveloping n _ List.length_ofFn
  cases b
  · simp only [factorIndex, Bool.false_eq_true, ite_false, ite_true, List.map_ofFn]
    apply List.Perm.of_eq
    congr 1
    funext i
    exact zExponent_regularCharacter κ i
  · simp only [factorIndex, ite_true, one_ne_zero, ite_false, List.map_ofFn]
    have h : (ComplexCharacterData.zBarExponent ∘ regularCharacter κ) =
        (fun i => (baseChangeWeight κ true i : ℂ) +
          Langlands.Automorphic.ComplexPlaceParameter.rho n i) ∘ Fin.revPerm := by
      funext i
      exact zBarExponent_regularCharacter κ i
    rw [h]
    exact Equiv.Perm.ofFn_comp_perm _ _

/-- The Lie compatibility on real tensors gives it for all of `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)`. -/
theorem gkLie_intertwines (P : ComplexGroupRepresentation n) (ds : List ComplexCharacterData)
    (S : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ]
      (complexFinite n P.action).toSubmodule)
    (hL : ∀ (X : MatrixAlgebra n) x,
      S (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X ()) x) = P.lie (complexification X) (S x))
    (Y : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) (x) :
    S (complexStandardLie n ds Y x) = gkLie P Y (S x) := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      gkLie_tmul, one_smul]
    exact congrArg (z • ·) (hL (fun _ => X) x)
  | add Y₁ Y₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]

/-- **A principal-series model has the infinitesimal character of `(-w₀κ, κ)`.** -/
theorem hasInfinitesimalCharacterOfWeight_of_model (κ : Fin n → ℤ) (hκ : StrictAnti κ)
    (P : ComplexGroupRepresentation n)
    (S : kFiniteFunctions (complexStandardModule n (List.ofFn (regularCharacter κ)))
        (unitaryCompact ℂ n) ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule)
    (hL : ∀ (X : MatrixAlgebra n) x,
      S (complexStandardLie n (List.ofFn (regularCharacter κ)) ((1 : ℂ) ⊗ₜ[ℝ] X ()) x) =
        P.lie (complexification X) (S x)) :
    HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight κ) := by
  obtain ⟨W, _, _, ρ, hfin, hirr, hhw⟩ := exists_highestWeight_witness κ hκ
  refine hasInfinitesimalCharacterOfWeight_of_block _ _ (fun b z => ?_) W ρ hirr hhw
  have hLie := gkLie_intertwines P _ S.toLinearMap hL
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := S.surjective y
  have h1 := envelopingAction_intertwine (complexStandardLie n _) (gkLie P) S.toLinearMap hLie
    (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)) x
  rw [envelopingAction_regular, Module.algebraMap_end_apply, map_smul] at h1
  have h3 : UniversalEnvelopingAlgebra.lift ℂ P.lie (centralElement b z) =
      envelopingAction (gkLie P)
        (ComplexStandardCentralCharacter.blockEnveloping n (factorIndex b) (z : VermaGL.glU n)) :=
    (lift_comp_lieEquiv P.lie _).symm
  rw [h3, LinearMap.smul_apply, Module.End.one_apply]
  exact h1.symm

end Langlands.RealReductive.ComplexGroupGK
