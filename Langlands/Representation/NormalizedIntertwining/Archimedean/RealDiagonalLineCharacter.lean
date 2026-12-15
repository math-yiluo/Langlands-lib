import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalSegmentImage

/-! # Central characters of scalar and cohomologically induced lines -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
open private translationLeviUnit from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerCharacter
open private covector_diagonal_basis from Langlands.Representation.Archimedean.MatrixLeviLowestWeight
attribute [local instance 100] LieRing.ofAssociativeRing
open private scalarBlock_diagonal from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalScalarSpectrum

private theorem lineCharacter {A G : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    {I : Type} [Fintype I] [DecidableEq I] (n : I → ℕ)
    (E : GLProd ℂ n ≃ₗ⁅ℂ⁆ R.complexLieAlgebra) (a : ∀ i, Fin (n i) → ℂ)
    (hl : Nonempty (V ≃ₗ[ℂ] ℂ))
    (ha : ∀ i j x, π (E (glBasis ℂ n ⟨i,j,j⟩)) x = a i j • x) :
    ∃ χ, HasSpecifiedInfinitesimalCharacter R π χ ∧
      χ.comp (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)).toAlgHom =
        matrixLeviDiagonalCharacter n a := by
  obtain ⟨l⟩ := hl
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective l.toLinearMap l.injective
  have : Nontrivial V := l.symm.injective.nontrivial
  have hdim : Module.finrank ℂ V = 1 := l.finrank_eq.trans (Module.finrank_self ℂ)
  obtain ⟨χ,hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter R π (by
    intro z _
    obtain ⟨s,hs,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (lift ℂ π z)
    exact ⟨s,hs⟩)
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)
  obtain ⟨μ,f,hf,_,hd,hc⟩ := matrixLeviLowestWeight n (π.comp E.toLieHom) (χ.comp H.toAlgHom) (by
    intro z
    rw [← lift_enveloping_apply]
    exact (hχ (H z)).trans (Algebra.algebraMap_eq_smul_one _))
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have he : μ = a := by
    funext i j
    apply mul_right_cancel₀ hx
    rw [← covector_diagonal_basis n _ f μ hd ⟨i,j⟩]
    change f (π (E (glBasis ℂ n ⟨i,j,j⟩)) x) = _
    rw [ha,map_smul,smul_eq_mul]
  exact ⟨χ,hχ,he ▸ hc⟩

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (X : Block ℝ n) (a : ℂ)
local notation "D" => realBlockPairModule X

theorem realDiagonalScalarCharacter (hl : Nonempty ((D).Space ≃ₗ[ℂ] ℂ))
    (ha : ∀ i x, (D).lieAction (translationDiagonalLie σ hσ (Pi.single i 1)) x = a • x) :
    HasSpecifiedInfinitesimalCharacter (glReal n) (D).lieAction
      (realPairedNormalizedCharacter σ hσ (fun i => a - rho n i)) := by
  let E := glRealPairedLieProduct σ hσ
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)
  obtain ⟨χ,hχ,hc⟩ := lineCharacter (glReal n) (D).lieAction (fun _ : Unit => n) E.symm
    (fun _ _ => a) hl (by
      rintro ⟨⟩ j x
      unfold E
      rw [scalarBlock_diagonal]
      exact ha j x)
  have he : χ = realPairedNormalizedCharacter σ hσ (fun i => a - rho n i) := by
    ext z
    unfold realPairedNormalizedCharacter
    simp only [sub_add_cancel]
    rw [← hc]
    change χ z = χ (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E.symm) (H z))
    apply congrArg χ
    apply Subtype.ext
    change z.val = LieEnvelopingEquiv.enveloping E.symm (LieEnvelopingEquiv.enveloping E z.val)
    exact (LieEnvelopingEquiv.enveloping E).symm_apply_apply z.val |>.symm
  exact he ▸ hχ

section Levi
variable (e : Fin n → ℤ) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ Y, Y ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ Y).BlockTriangular (OrderDual.toDual ∘ e))
  (B : BlockShape n) (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
  (W : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

/-- The normalized parameter of a line induced from a block Levi is its
unshifted diagonal coefficient minus the ambient half-sum. -/
def RealDiagonalLineCharacterStatement : Prop :=
  (∀ Y : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection Y)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ Y.val)) →
  (∀ i k, e i = e k ↔ blockIndex B i = blockIndex B k) →
  (∀ i k, blockIndex B i < blockIndex B k → e k < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ Y x, W.lieAction Y x = α (Q.projection Y) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W D →
  HasSpecifiedInfinitesimalCharacter (glReal n) (D).lieAction
    (realPairedNormalizedCharacter σ hσ (fun i => c (blockIndex B i) - rho n i))

theorem realDiagonalLineCharacter : RealDiagonalLineCharacterStatement σ hσ X e Q hQ B α c W j := by
  intro hP hg ho ha hl hW hX
  let E := blockRealLeviLieEquiv B σ hσ e Q hQ hP hg
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)
  let μ : ∀ i : Unit × Fin B.length, Fin (B.size i.2) → ℂ := fun i _ => c i.2
  obtain ⟨χ,hχ,hc⟩ := lineCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) (blockRanks B Unit) E μ hl (by
    intro i k x
    change W.lieAction (Q.leviToLie (E (glBasis ℂ (blockRanks B Unit) ⟨i,k,k⟩))) x = c i.2 • x
    rw [hW,translationLeviUnit e σ hσ Q hQ hP B hg ⟨i,k⟩,ha,blockIndex_index])
  have he : χ = blockRealLeviCharacter σ hσ B e Q hQ hP hg μ := by
    ext z
    exact (congrArg χ (H.apply_symm_apply z)).symm.trans (AlgHom.congr_fun hc (H.symm z))
  rw [he] at hχ
  refine blockRealCohomologicalInfinitesimalCharacter σ hσ B e Q hQ hP hg ho μ j W D ?_ hχ hX
  intro Y hY
  change Q.projection Y = 0 at hY
  ext x
  rw [hW,hY,map_zero,zero_smul,LinearMap.zero_apply]

#check RealDiagonalLineCharacterStatement
end Levi
end Langlands.NormalizedIntertwining.Archimedean
