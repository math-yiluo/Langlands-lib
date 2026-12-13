import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.ComplexTwistedCohomologyOperator
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareValueProof
import Langlands.Representation.RealReductive.TwistedPseudoCoefficientScaling
import Langlands.Representation.RealReductive.TwistedPseudoCoefficientStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory
open scoped Matrix TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

universe w w₂

private theorem admissible_and_irreducible_of_matrix_model {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space)
    (hU : ∀ g x, U (V.action g x) = P.action g (U x)) :
    IsAdmissibleLC V.action R.maximalCompact ∧ IsTopologicallyIrreducibleLC V.action := by
  let P' : HilbertRepresentation (ComplexGroup n) :=
    { Space := P.Space, action := P.action, continuous_action := P.continuous_action }
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary P' P.irreducible P.unitary
  refine ⟨?_, ?_⟩
  · intro d τ hτ
    change FiniteDimensional ℂ (intertwiners V.action R.maximalCompact d τ)
    have := hadm d τ hτ
    let f : intertwiners V.action R.maximalCompact d τ →ₗ[ℂ]
        intertwiners P.action R.maximalCompact d τ :=
      { toFun := fun T => ⟨U.toLinearEquiv.toLinearMap.comp T.1, fun k x => by
          change U (T.1 (τ k *ᵥ x)) = P.action (k : ComplexGroup n) (U (T.1 x))
          rw [T.2 k x, hU]⟩
        map_add' := fun S T => Subtype.ext (LinearMap.comp_add _ _ _)
        map_smul' := fun c T => Subtype.ext (LinearMap.comp_smul _ _ _) }
    refine Module.Finite.of_injective f fun S T hST => ?_
    exact Subtype.ext (LinearMap.ext fun x => U.injective
      (LinearMap.congr_fun (congrArg Subtype.val hST) x))
  · refine ⟨U.toEquiv.nontrivial_congr.mpr P.irreducible.1, fun W hW hInv => ?_⟩
    let W' := W.comap U.symm.toLinearEquiv.toLinearMap
    have hW' : IsClosed (W' : Set P.Space) := hW.preimage U.symm.continuous
    have hInv' (g : ComplexGroup n) (y : P.Space) (hy : y ∈ W') : P.action g y ∈ W' := by
      change U.symm (P.action g y) ∈ W
      rw [show U.symm (P.action g y) = V.action g (U.symm y) by
        apply U.injective
        rw [U.apply_symm_apply, hU, U.apply_symm_apply]]
      exact hInv g _ hy
    have hcomap : W'.comap U.toLinearEquiv.toLinearMap = W := by
      ext x
      change U.symm (U x) ∈ W ↔ x ∈ W
      rw [U.symm_apply_apply]
    rcases P.irreducible.2 W' hW' hInv' with h | h
    · left
      rw [← hcomap, h, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr U.injective
    · right
      rw [← hcomap, h, Submodule.comap_top]

private theorem finiteLength_of_irreducible {n : ℕ}
    {R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)} {X : GKModule.{0, 0, w} R}
    (hX : X.IsIrreducible) : X.HasFiniteLength := by
  let S := GKStableSubspaces X.compactAction X.lieAction
  let f : Bool → S := fun b => if b then ⊤ else ⊥
  have hf : Function.Surjective f := by
    intro U
    rcases hX.2 U.val U.property.1 U.property.2 with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩
  have : Finite S := Finite.of_surjective f hf
  exact ⟨Finite.wellFounded_of_trans_of_irrefl (α := S) (· < ·),
    Finite.wellFounded_of_trans_of_irrefl (α := S) (· > ·)⟩

private theorem restrict_twisted_intertwiner {n : ℕ}
    {σ : AlgebraInvolution ℝ (MatrixAlgebra n)}
    {R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)}
    (θK : R.maximalCompact →* R.maximalCompact)
    (hθK : ∀ k, (θK k : ComplexGroup n) = σ.inverseUnits (k : ComplexGroup n))
    (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) :
    ∃ IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet,
      ∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space) := by
  have hK (k : R.maximalCompact) (x : V.Space) :
      V.action (k : ComplexGroup n) (I x) = I (V.action (θK k : ComplexGroup n) x) := by
    rw [hθK]
    have he := DFunLike.congr_fun (hI (σ.inverseUnits (k : ComplexGroup n))) x
    have hθθ (g : ComplexGroup n) : σ.inverseUnits (σ.inverseUnits g) = g :=
      σ.inverseUnits.symm_apply_apply g
    simpa only [ContinuousLinearMap.comp_apply, hθθ] using he.symm
  let orbit (y : V.toFrechet.Space) :=
    Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action (k : ComplexGroup n) y)
  have hmem (y : V.toFrechet.Space) :
      y ∈ harishChandraSpace R V.toFrechet ↔ FiniteDimensional ℂ (orbit y) := by
    rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm,
      mem_kFiniteVectors_iff]
    rfl
  refine ⟨(I.toLinearMap.comp (harishChandraSpace R V.toFrechet).subtype).codRestrict _ ?_, fun _ => rfl⟩
  intro x
  apply (hmem _).mpr
  have hx := (hmem _).mp x.property
  apply Submodule.finiteDimensional_of_le (S₂ := (orbit x).map I.toLinearMap)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨V.action (θK k : ComplexGroup n) (x : V.toFrechet.Space),
    Submodule.subset_span ⟨θK k, rfl⟩, (hK k (x : V.toFrechet.Space)).symm⟩

set_option maxHeartbeats 600000 in
/-- The Lefschetz trace identity and the twisted Euler–Poincaré value give the
normalization of the twisted pseudo-coefficient. -/
theorem twistedPseudoCoefficient_of_eulerPoincare (n : ℕ)
    (hvalue : TwistedEulerPoincareValueStatement.{w, w₂} n) :
    TwistedPseudoCoefficientStatement.{w, w₂} n := by
  intro σ J hJ hσ R hR hdag dθ hdθ κ hκ F hF ξ hξ hwt hdiff ρF dF hHC
    θF hθF hθF₂ θFK hθFK μG _ φ hL P₀ hP₀ V₀ U₀ hU₀ ρK₀ dρ₀ hHC₀
    I₀ hI₀ hI₀₂ IK₀ hIK₀ e₀ he₀
  have hValues := hvalue σ J hJ hσ R hR hdag dθ hdθ κ hκ F hF ξ hξ hwt
    hdiff ρF dF hHC θF hθF hθF₂ θFK hθFK
  have he₀ne : e₀ ≠ 0 := by
    rcases (hValues P₀ V₀ U₀ hU₀ ρK₀ dρ₀ hHC₀ I₀ hI₀ hI₀₂ IK₀ hIK₀ e₀ he₀).1 hP₀ with h | h
    · rw [h]
      exact pow_ne_zero _ two_ne_zero
    · rw [h]
      exact neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hAdm₀ := admissible_and_irreducible_of_matrix_model R P₀ V₀ U₀ hU₀
  have hlen₀ : (GKModule.ofRepresentation V₀.toFrechet ρK₀ dρ₀ hHC₀).HasFiniteLength :=
    finiteLength_of_irreducible
      ((isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hAdm₀.1 hHC₀).mp hAdm₀.2)
  obtain ⟨e, he, ht⟩ := hL V₀ hAdm₀.1 ρK₀ dρ₀ hHC₀ hlen₀ I₀ hI₀ hI₀₂ IK₀ hIK₀
  have heq : e = e₀ := by
    obtain ⟨T, hT, rfl⟩ := he
    obtain ⟨T₀, hT₀, rfl⟩ := he₀
    have h (q : ℕ) : T q = T₀ q := by
      obtain ⟨S, _, hu⟩ := complexTwistedCohomologyOperator_existsUnique σ J hJ hσ
        R hR hdag dθ hdθ V₀.toFrechet F.toFrechet ρK₀ dρ₀ hHC₀ ρF dF hHC
        I₀ θF hI₀ hθF IK₀ θFK hIK₀ hθFK q
      exact (hu _ (hT q)).trans (hu _ (hT₀ q)).symm
    simp only [h]
  refine ⟨he₀ne, ?_, ?_, ?_⟩
  · simpa only [heq, inv_mul_cancel₀ he₀ne] using ht.const_mul e₀⁻¹
  · intro P hP V U hU I hI hI₂
    have hAdm := admissible_and_irreducible_of_matrix_model R P V U hU
    let ρK := harishChandraKAction R V.toFrechet
    let dρ := harishChandraLieAction R V.toFrechet
    have hHC' := isHarishChandraModuleOf_harishChandra R V.toFrechet
    have hlen : (GKModule.ofRepresentation V.toFrechet ρK dρ hHC').HasFiniteLength :=
      finiteLength_of_irreducible
        ((isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hAdm.1 hHC').mp hAdm.2)
    have hconj (X : MatrixAlgebra n) : R.dagger X () = star (X ()) := by
      rw [hdag]
      exact signatureAdjoint_self_apply n _
    have hcomm (X : MatrixAlgebra n) : R.dagger (σ X) = σ (R.dagger X) := by
      funext u
      cases u
      simp only [hconj, hσ, star_mul, star_star, hJ, mul_assoc]
    obtain ⟨θK, D₀, D, hθK, _⟩ :=
      matrixInvolutionTwistCompatibility R σ σ.inverseUnits.toMonoidHom
        (fun g => by rw [hR, hR]; rfl) hcomm
    obtain ⟨IK, hIK⟩ := restrict_twisted_intertwiner θK hθK V hAdm.1 I hI
    obtain ⟨e, he, ht⟩ := hL V hAdm.1 ρK dρ hHC' hlen I hI hI₂ IK hIK
    have hzero := (hValues P V U hU ρK dρ hHC' I hI hI₂ IK hIK e he).2 hP
    simpa only [hzero, mul_zero] using ht.const_mul e₀⁻¹
  · intro V hadm ρK dρ hHC' hlen I hI hI₂ IK hIK
    obtain ⟨e, he, ht⟩ := hL V hadm ρK dρ hHC' hlen I hI hI₂ IK hIK
    exact ⟨e, he, by simpa only [div_eq_mul_inv, mul_comm e] using ht.const_mul e₀⁻¹⟩

/-- The twisted Lefschetz function scales to a pseudo-coefficient with the
prescribed trace identities. -/
theorem twistedPseudoCoefficient (n : ℕ) : TwistedPseudoCoefficientStatement.{w, w₂} n :=
  twistedPseudoCoefficient_of_eulerPoincare n (twistedEulerPoincareValue n)

end Langlands.RealReductive
