import Langlands.Endoscopy.CoTempered.AubertGLReflectionStatement
import Langlands.AllField.Representation.Induction.InverseTranspose
import Langlands.AllFieldBZ.Representation.Induction.ProductDualReversalProof
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.Representation.Classification.SupercuspidalInverseTranspose
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.Smooth.Factorization.CyclicExtractionProof
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.Twist.RealPower
import Langlands.Representation.Twist.SubquotientProof

/-! # Identification of the reflected supercuspidal representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear
open scoped NNReal

universe u v

variable {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}

/-- A real twist as in `IsDetTwist` preserves irreducibility and supercuspidality. -/
theorem detTwist_cuspidal {V W : Type v} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GeneralLinear n E) V}
    {ρ₀ : Representation ℂ (GeneralLinear n E) W} {s : ℝ} :
    letI := T.topology
    ρ₀.IsIrreducible → IsSupercuspidal ρ₀ → IsDetTwist T ρ ρ₀ s →
    ρ.IsIrreducible ∧ IsSupercuspidal ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hi hc ht
  obtain ⟨l, hl⟩ := ht
  let χ := realPowerCharacter (T.determinantNorm n) s
  have hopen := isOpen_ker_realPowerCharacter _ (T.isOpen_ker_determinantNorm n) s
  have hker : (determinant : GeneralLinear n E →* Eˣ).ker ≤ χ.ker := by
    intro g hg
    apply ker_le_realPowerCharacter_ker _ s
    rw [MonoidHom.mem_ker] at hg ⊢
    change T.normalizedAbsUnits (determinant g) = 1
    rw [hg, map_one]
  let f : (twist χ ρ₀).Equiv ρ := Representation.Equiv.mk l (fun g => by
    apply LinearMap.ext
    intro v
    change l (((((T.determinantNorm n g : ℝ≥0) : ℝ) ^ s : ℝ) : ℂ) • ρ₀ g v) = ρ g (l v)
    rw [map_smul, hl])
  exact ⟨CyclicExtraction.irreducible_of_equiv f ((isIrreducible_twist_iff χ ρ₀).mpr hi),
    isSupercuspidal_of_equiv f ((isSupercuspidal_twist_iff χ hopen hker ρ₀).mpr hc)⟩

/-- The normalized determinant character is inverted even after field transport. -/
theorem norm_dualAction :
    letI := T.topology
    ∀ (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm) (g : GeneralLinear n E),
      T.determinantNorm n (dualAction n c hc hc' g) = (T.determinantNorm n g)⁻¹ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro c hc hc' g
  change T.determinantNorm n (inverseTranspose n E (fieldEquiv n c hc hc' g)) = _
  rw [T.determinantNorm_inverseTranspose]
  congr 1
  change T.normalizedAbsUnits (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map c.toRingHom g)) = T.normalizedAbsUnits (determinant g)
  rw [Matrix.GeneralLinearGroup.map_det]
  exact BaseChange.normalizedAbsUnits_map_ringEquiv c hc hc' (determinant g)

set_option maxHeartbeats 1200000 in
/-- Field pullback of the contragredient and reflection of the real exponent. -/
theorem glReflection : GLReflectionStatement.{u,v} := by
  intro E _ T n hn
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  intro c hc hc' ρ ρ₀ s hi hsc hu ht
  let a := dualAction n c hc hc'
  have hsc' (π : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (hπ : IsSupercuspidal π.representation) :
      IsSupercuspidal (SmoothRep.pullback a π).representation :=
    isSupercuspidal_comp_fieldEquiv n c hc hc' _ (isSupercuspidal_comp_inverseTranspose _ hπ)
  obtain ⟨hir, hsr⟩ := detTwist_cuspidal T (ρ := ρ.representation) (ρ₀ := ρ₀.representation) hi hsc ht
  refine ⟨hir, hsr, (isIrreducible_comp_continuousMulEquiv_iff ρ.representation a).mpr hir, hsc' ρ hsr,
    (isIrreducible_comp_continuousMulEquiv_iff ρ₀.representation a).mpr hi, hsc' ρ₀ hsc, ?_, ?_, ?_⟩
  · obtain ⟨b⟩ := hu
    exact ⟨{ toInnerProductCore := b.toInnerProductCore, invariant := fun g => b.invariant (a g) }⟩
  · obtain ⟨l, hl⟩ := ht
    refine ⟨l, fun g v => ?_⟩
    refine (hl (dualAction n c hc hc' g) v).trans (congrArg
      (fun r : ℝ => (r : ℂ) • l (ρ₀.representation (dualAction n c hc hc' g) v)) ?_)
    rw [norm_dualAction T c hc hc', Units.val_inv_eq_inv_val, NNReal.coe_inv,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  · obtain ⟨f⟩ := AllFieldBZ.Parabolic.nonempty_inverseTranspose_contragredient
      (F := AllFieldBZ.LocalFieldPackage.ofField E) T hn ρ.representation hsr.1 hir
    exact ⟨FiniteTensorFiltration.compCongr f (fieldEquiv n c hc hc').toMonoidHom⟩

end Langlands.Endoscopy.CoTempered.AubertLevi
