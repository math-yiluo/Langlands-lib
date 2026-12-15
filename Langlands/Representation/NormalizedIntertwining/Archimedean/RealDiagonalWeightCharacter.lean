import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountBasis
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerLowering

/-! # Projected Levi characters from bounded weight bases -/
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
open private weight_of_subquotient from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerFactors
open private covector_diagonal_basis from Langlands.Representation.Archimedean.MatrixLeviLowestWeight
attribute [local instance 100] LieRing.ofAssociativeRing

theorem realDiagonalWeightCoordinate {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (A : Module.End ℂ V) (w : I → ℂ)
    (h : ∀ i, A (b i) = w i • b i) (x : V) (i : I) :
    b.equivFun (A x) i = w i * b.equivFun x i := by
  classical
  let l := (LinearMap.proj i).comp b.equivFun.toLinearMap
  have hl : l.comp A = w i • l := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j; simp [l,h]
    · simp [l,h,hij,Ne.symm hij]
  exact LinearMap.congr_fun hl x

variable {n : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (B : BlockShape n) (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)
  (C : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (m : ℕ) (c : ℕ × ℕ)
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (a : Fin B.length → ℂ)

local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "N" => blockRanks B Unit
local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
local notation "P" => blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade
local notation "τ" => translationScalarTwist (LieHom.comp (ModuleRep.lieAction (Q.restrictCoefficient C)) Q.leviToLie) α

/-- The ambient normalized parameter obtained from a block scalar and a weight. -/
def realDiagonalWeightParameter (w : Fin n → ℝ) (j : Fin n) : ℂ :=
  a (blockIndex B j) + (w j : ℂ) - rho n j

/-- Scalar infinitesimal characters on nonzero Levi subquotients after a line
 twist project to parameters of weights increasing within each Levi block. -/
def RealDiagonalWeightCharacterStatement : Prop :=
  RealDiagonalWeightBasis σ hσ C m c →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = a (blockIndex B i)) →
  ∀ (U : Submodule ℂ C.Space) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] [Nontrivial Y]
    (ξ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y) (f : U →ₗ[ℂ] Y)
    (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ), Function.Surjective f →
  (∀ X (x : U), ∃ h : τ X x.val ∈ U, f ⟨τ X x.val, h⟩ = ξ X (f x)) →
  HasSpecifiedInfinitesimalCharacter Q.levi.group ξ ψ →
  ∃ w : Fin n → ℝ, RealDiagonalWeightBounds m c w ∧ (∀ k, Monotone fun j => w (B.index k j)) ∧
    ψ.comp P = realPairedNormalizedCharacter σ hσ (realDiagonalWeightParameter B a w)

theorem realDiagonalWeightCharacter :
    RealDiagonalWeightCharacterStatement e σ hσ Q hQ hProjection B hGrade C m c α a := by
  classical
  rintro ⟨I,hI,b,w,hw⟩ hUpper hα U Y _ _ _ _ ξ f ψ hs hf hψ
  let _ := Fintype.ofFinite I
  let H := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping D)
  let π := ξ.comp (D).toLieHom
  have hact : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ N)),
       lift ℂ π z.val = (ψ.comp H.toAlgHom) z • 1 := by
    intro z
    unfold π
    rw [← lift_enveloping_apply]
    exact (hψ (H z)).trans (Algebra.algebraMap_eq_smul_one _)
  obtain ⟨μ, l, hl, hMono, hDiag, hchar⟩ := matrixLeviLowestWeight N π (ψ.comp H.toAlgHom) hact
  have hdet := weight_of_subquotient (b.equivFun.toLinearMap.comp U.subtype)
    (b.equivFun.injective.comp U.subtype_injective) f hs l hl
    (fun j : DiagonalCoordinate N => μ j.1 j.2 - a j.1.2)
    (fun (v : I) (j : DiagonalCoordinate N) => (w v (B.index j.1.2 j.2) : ℂ)) (by
      intro j x
      let X := D (glBasis ℂ N ⟨j.1, j.2, j.2⟩)
      obtain ⟨h, hx⟩ := hf X x
      have hd : Q.leviToLie X = d (Pi.single (B.index j.1.2 j.2) 1) :=
        translationLeviUnit e σ hσ Q hQ hProjection B hGrade j
      have ha : α X = a j.1.2 := by
        have h₁ := hα (B.index j.1.2 j.2)
        rw [← hd, blockIndex_index] at h₁
        exact (congrArg α (Q.projectionOnLevi X)).symm.trans h₁
      refine ⟨(⟨_, h⟩ : U) - a j.1.2 • x, ?_, ?_⟩
      · intro v
        let k := B.index j.1.2 j.2
        have he : τ X x.val - a j.1.2 • x.val = C.lieAction (translationDiagonalLie σ hσ (Pi.single k 1)) x.val := by
          change (Q.restrictCoefficient C).lieAction (Q.leviToLie X) x.val + α X • x.val - a j.1.2 • x.val = _
          rw [hd,ha,add_sub_cancel_right]; rfl
        change b.equivFun (τ X x.val - a j.1.2 • x.val) v = _
        rw [he]
        exact realDiagonalWeightCoordinate b _ (fun t => (w t k : ℂ)) (fun t => by
          rw [(hw t).2]; simp [Pi.single_apply]) x.val v
      · rw [map_sub,map_smul,hx,map_sub,map_smul,smul_eq_mul,sub_mul]
        rw [show l (ξ X (f x)) = μ j.1 j.2 * l (f x) from covector_diagonal_basis N π l μ hDiag j (f x)])
  obtain ⟨v,hv⟩ := hdet
  have hμ (k) (j) : μ k j = a k.2 + (w v (B.index k.2 j) : ℂ) := sub_eq_iff_eq_add'.mp (hv ⟨k,j⟩)
  refine ⟨w v,(hw v).1,?_,?_⟩
  · intro k j t hjt
    simpa only [hμ,Complex.add_re,Complex.ofReal_re,add_le_add_iff_left] using hMono ((),k) hjt
  · have hlevi : ψ = blockRealLeviCharacter σ hσ B e Q hQ hProjection hGrade μ := by
      ext z
      have h := AlgHom.congr_fun hchar (H.symm z)
      exact (congrArg (fun t => ψ t) (H.apply_symm_apply z)).symm.trans h
    have hparam : blockRealInfinitesimalParameter B μ = realDiagonalWeightParameter B a (w v) := by
      funext j
      unfold blockRealInfinitesimalParameter realDiagonalWeightParameter
      rw [hμ, show B.index (B.indexEquiv.symm j).1 (B.indexEquiv.symm j).2 = j from
        B.indexEquiv.apply_symm_apply j]
      rfl
    rw [hlevi,blockRealInfinitesimalParameter_eq σ hσ B e Q hQ hProjection hGrade hUpper μ,hparam]

#check RealDiagonalWeightCharacterStatement
end Langlands.NormalizedIntertwining.Archimedean
