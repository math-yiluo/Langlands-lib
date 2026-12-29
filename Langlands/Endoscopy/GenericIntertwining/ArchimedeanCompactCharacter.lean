import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitDiagonal
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.LocalFactor.ComplexCharacterExistence

/-! # Compact weights of scalar inducing representations in minimal split charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LocalFactor.Archimedean
open private diagonal_mul from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitWeight
open private diag_one from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

universe u v b

variable {F : Type*} [RCLike F]

theorem splitPhase_of_norm_one (x : Fˣ) (h : ‖(x : F)‖ = 1) : splitPhase x = x := by
  apply Units.ext
  rw [splitPhase_val, h, RCLike.ofReal_one, div_one]

theorem splitPhase_mul (x y : Fˣ) : splitPhase (x*y) = splitPhase x * splitPhase y := by
  apply Units.ext
  rw [splitPhase_val, Units.val_mul, Units.val_mul, splitPhase_val, splitPhase_val,
    norm_mul, RCLike.ofReal_mul, div_mul_div_comm]

theorem continuous_splitPhase : Continuous (splitPhase (F := F)) := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  change Continuous fun x : Fˣ => (splitPhase x : F)
  simp only [splitPhase_val]
  exact Units.continuous_val.div (RCLike.continuous_ofReal.comp Units.continuous_val.norm)
    (fun x => RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))

private theorem continuous_diagonal : Continuous (fun x : Fˣ => sl2Diag x) := by
  refine _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [sl2Diag] <;>
    first | exact Units.continuous_val.inv₀ (fun x => x.ne_zero) | fun_prop

namespace SplitRadical

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {ι : SL2.G F →ₜ* G}
  {w : WeylLift P P} (p : SplitRadical ι P) (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)

/-- The phase of a field unit, mapped to the zero Levi by a minimal split chart. -/
def phaseDiagonal : Fˣ →ₜ* P.zeroLeviSubgroup where
  toFun x := ⟨_,p.diagonal_mem_zero hP hw _ (splitPhase_norm x)⟩
  map_one' := Subtype.ext (by
    change ι (sl2Diag (splitPhase (1 : Fˣ))) = 1
    rw [splitPhase_of_norm_one _ (by simp), diag_one, map_one])
  map_mul' x y := Subtype.ext (by
    change ι (sl2Diag (splitPhase (x*y))) = ι (sl2Diag (splitPhase x)) * ι (sl2Diag (splitPhase y))
    rw [splitPhase_mul, diagonal_mul, map_mul])
  continuous_toFun := (ι.continuous.comp (continuous_diagonal.comp continuous_splitPhase)).subtype_mk _

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} (hn : Nontrivial σ.Space)
  (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _)

include p hP hw hn hs in
theorem exists_phaseCharacter : ∃ η : Fˣ →ₜ* ℂˣ, (∀ x, η (splitPhase x) = η x) ∧
    (∀ x u, σ.action (p.phaseDiagonal hP hw x) u = (η x : ℂ) • u) ∧
    ∀ ℓ : σ.Space →L[ℂ] ℂ, SplitCompact ι σ ℓ η := by
  let i := p.phaseDiagonal hP hw
  let _ : Nontrivial σ.toFrechet.Space := hn
  have hc (x : Fˣ) : ∃ z : ℂ, ∀ u, σ.toFrechet.action (i x) u = z • u := by
    obtain ⟨z,hz⟩ := hs (i x)
    refine ⟨z, fun u => ?_⟩
    change σ.action (i x) u = _
    rw [hz]; rfl
  obtain ⟨η,hη,ha⟩ := σ.toFrechet.exists_units_character_of_scalar i.toMonoidHom i.continuous hc
  have act (x : Fˣ) (u : σ.Space) : σ.action (i x) u = (η x : ℂ) • u := ha x u
  refine ⟨⟨η,hη⟩, ?_, act, fun ℓ => ⟨p.diagonal_mem_zero hP hw, fun x hx u => ?_⟩⟩
  · intro x
    have h : i (splitPhase x) = i x := by
      apply Subtype.ext
      change ι (sl2Diag (splitPhase (splitPhase x))) = ι (sl2Diag (splitPhase x))
      rw [splitPhase_of_norm_one _ (splitPhase_norm x)]
    obtain ⟨v,hv⟩ := exists_ne (0 : σ.Space)
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (η (splitPhase x) : ℂ) • v = (η x : ℂ) • v
    rw [← act, h, act]
  · have h : (⟨_,p.diagonal_mem_zero hP hw x hx⟩ : P.zeroLeviSubgroup) = i x := by
      apply Subtype.ext
      change ι (sl2Diag x) = ι (sl2Diag (splitPhase x))
      rw [splitPhase_of_norm_one x hx]
    rw [h, act, map_smul, smul_eq_mul]
    rfl

theorem real_compact {ι : SL2.G ℝ →ₜ* G} (q : SplitRadical ι P) (h : ι sl2Weyl = w.rep)
    (hmin : P.IsMinimal) (h₀ : Nontrivial σ.Space)
    (hσ : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) :
    ∃ d : RealCharacterData, d.exponent = 0 ∧ ∀ ℓ : σ.Space →L[ℂ] ℂ, SplitCompact ι σ ℓ d.character := by
  obtain ⟨η,he,_,hb⟩ := q.exists_phaseCharacter hmin h h₀ hσ
  obtain ⟨n,c,hc⟩ := exists_realCharacterParameters η
  refine ⟨⟨η,n,0,?_⟩,rfl,hb⟩
  intro x
  have h1 : |(splitPhase x : ℝ)| = 1 := splitPhase_norm x
  rw [← he x, hc, h1, div_one, Complex.ofReal_one, Complex.one_cpow, splitPhase_val,
    Complex.cpow_zero]
  rfl

theorem complex_compact {ι : SL2.G ℂ →ₜ* G} (q : SplitRadical ι P) (h : ι sl2Weyl = w.rep)
    (hmin : P.IsMinimal) (h₀ : Nontrivial σ.Space)
    (hσ : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) :
    ∃ d : ComplexCharacterData, d.exponent = 0 ∧ ∀ ℓ : σ.Space →L[ℂ] ℂ, SplitCompact ι σ ℓ d.character := by
  obtain ⟨η,he,_,hb⟩ := q.exists_phaseCharacter hmin h h₀ hσ
  obtain ⟨n,c,hc⟩ := exists_complexCharacterParameters η
  refine ⟨⟨η,n,0,?_⟩,rfl,hb⟩
  intro x
  rw [← he x, hc, splitPhase_norm, Complex.ofReal_one, div_one, Complex.one_cpow, splitPhase_val,
    mul_zero, Complex.cpow_zero]
  rfl

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
