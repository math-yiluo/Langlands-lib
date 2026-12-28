import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitaryAssembly
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalAdjoint
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorUniqueness
import Langlands.Endoscopy.Real.TemperedParameter.Presentation

/-! # Hilbert inducing data for real unitary groups and their Levi parameters

The complex GL parameters of the factors determine both halves of the dual
Levi. Reordering the complex characters acts by simultaneous conjugation.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive MeasureTheory
open Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter (ComplexGL)
open ClassicalForm ArchimedeanGLFactor
open scoped _root_.Matrix Classical

universe w
variable {n : ℕ}

namespace ComplexClassical

private theorem get_equiv_of_perm {α : Type} {l r : List α} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l r _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv l.length).trans ((Equiv.optionCongr e).trans
      (finSuccEquiv r.length).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (Fin.succ 0), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    exact ⟨e.trans f, fun i => (he i).trans (hf _)⟩

/-- The two orderings of the character list of a fixed Hilbert factor differ
by a permutation, also when some characters coincide. -/
theorem IsGLCharacterParameter.reorder
    {τ : HilbertRepresentation.{0,w} (GL (Fin n) ℂ)} {χ χ' : TorusCharacter n}
    (h : IsGLCharacterParameter τ χ) (h' : IsGLCharacterParameter τ χ') :
    ∃ e : Equiv.Perm (Fin n), ∀ i, χ' i = χ (e i) := by
  obtain ⟨ds, hd, h₁, _, rfl⟩ := h
  obtain ⟨es, he, h₂, _, rfl⟩ := h'
  obtain ⟨e, h⟩ := get_equiv_of_perm (h₂.perm h₁)
  refine ⟨(finCongr he.symm).trans (e.trans (finCongr hd)), fun i => ?_⟩
  unfold dataCharacter
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl]
  rw [h]
  rfl

theorem glParameter_conjugate_of_reorder {χ χ' : TorusCharacter n}
    (e : Equiv.Perm (Fin n)) (he : ∀ i, χ' i = χ (e i)) :
    ∃ a : GL (Fin n) ℂ, ∀ z, glParameter χ' z = a * glParameter χ z * a⁻¹ := by
  let a : GL (Fin n) ℂ := {
    val := e.toPEquiv.toMatrix
    inv := e.symm.toPEquiv.toMatrix
    val_inv := by
      rw [PEquiv.toMatrix_toPEquiv_mul]
      ext i j
      simp [PEquiv.toMatrix_apply, Matrix.one_apply]
    inv_val := by
      rw [PEquiv.toMatrix_toPEquiv_mul]
      ext i j
      simp [PEquiv.toMatrix_apply, Matrix.one_apply] }
  refine ⟨a, fun z => Units.ext ?_⟩
  change (glParameter χ' z).val = e.toPEquiv.toMatrix * (glParameter χ z).val *
    e.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, coe_glParameter,
    coe_glParameter]
  ext i j
  simp [Matrix.diagonal_apply, he]

end ComplexClassical

namespace RealLevi

open Langlands.Shimura Langlands.Shimura.KottwitzDual
open ClassicalTits ClassicalWeight MatrixWeight ClassicalAdjoint ComplexClassical
open ArchimedeanClassical (component)
open Langlands.Endoscopy.Parameter.UnitaryExtension (action)
open Langlands.Endoscopy.Real.Unitary (H jLift)

variable (b : SplitBC.Family) (c : EvenOrthogonal.Cuts n)
    (χ : ∀ i : c.ends, TorusCharacter (c.width i))
    (ψ : UnitaryParameter (SplitBC.size b (n - c.last)))

/-- Insert the ordered GL character lists and the residual section. -/
def realUnitaryAssembly : ClassicalAdjoint.Parameter (ClassicalTits.Unitary.level b c)
    .unitary component :=
  unitaryAssembly b c (fun i => glParameter (χ i)) ψ (fun i => continuous_glParameter (χ i))

theorem realUnitaryAssembly_bounded (hχ : ∀ i, ComplexClassical.IsUnitary (χ i)) :
    (realUnitaryAssembly b c χ ψ).Bounded :=
  unitaryAssembly_bounded b c (fun i => glParameter (χ i)) ψ (fun i => continuous_glParameter (χ i))
    (fun i => isCompact_closure_glParameter (hχ i))

/-- Independence of all parameter representatives for fixed Hilbert factors. -/
theorem realUnitaryAssembly_conjugate (hI : IndependenceStatement.{w})
    {τ : ∀ i : c.ends, HilbertRepresentation.{0,w} (GL (Fin (c.width i)) ℂ)}
    {σ : HilbertRepresentation.{0,w} (QuasiSplitUnitary.groupOf Complex.conjAe
      (SplitBC.size b (n - c.last)))}
    (χ' : ∀ i : c.ends, TorusCharacter (c.width i))
    (ψ' : UnitaryParameter (SplitBC.size b (n - c.last)))
    (hχ : ∀ i, IsGLCharacterParameter (τ i) (χ i))
    (hχ' : ∀ i, IsGLCharacterParameter (τ i) (χ' i))
    (hψ : IsUnitaryParameter _ σ ψ) (hψ' : IsUnitaryParameter _ σ ψ') :
    ∃ u : ComplexGL (SplitBC.size b n),
      Blocks (fun i => restrict (ClassicalTits.Unitary.level b c)
        (weight .linear (SplitBC.size b n) i)) false u.val ∧
      ∀ w, (realUnitaryAssembly b c χ' ψ').toFun w =
        u * (show ComplexGL (SplitBC.size b n) from (realUnitaryAssembly b c χ ψ).toFun w) *
          action H jLift.index _ w u⁻¹ := by
  choose e he using fun i => (hχ i).reorder (hχ' i)
  choose a ha using fun i => glParameter_conjugate_of_reorder (e i) (he i)
  obtain ⟨g, hg⟩ := hI.2.2 _ σ ψ ψ' hψ hψ'
  refine unitaryAssembly_conjugate b c (fun i => glParameter (χ i)) ψ
    (fun i => continuous_glParameter (χ i)) (fun i => glParameter (χ' i)) ψ'
    (fun i => continuous_glParameter (χ' i)) a g ha (fun w => ?_)
  have hw := congrArg SemidirectProduct.left (hg w)
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, ψ'.param.proj] at hw
  rw [map_inv, eq_mul_inv_iff_mul_eq]
  simpa using hw.symm

/-- A unitary Levi parameter belonging to the given Hilbert representation. -/
def IsUnitaryLeviParameter (π : HilbertRepresentation.{0,w}
    (unitaryStandard b c).pair.leviSubgroup)
    (Φ : ClassicalAdjoint.Parameter (ClassicalTits.Unitary.level b c) .unitary component) : Prop :=
  ∃ (τ : ∀ i : c.ends, HilbertRepresentation.{0,w} (GL (Fin (c.width i)) ℂ))
    (σ : HilbertRepresentation.{0,w} (QuasiSplitUnitary.groupOf Complex.conjAe
      (SplitBC.size b (n - c.last))))
    (χ : ∀ i : c.ends, TorusCharacter (c.width i))
    (ψ : UnitaryParameter (SplitBC.size b (n - c.last))),
    IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ ∧
    (∀ i, IsIrreducibleUnitaryTempered (glComplex (c.width i)) (τ i) ∧
      IsGLCharacterParameter (τ i) (χ i)) ∧
    IsIrreducibleUnitaryTempered (unitaryReal (SplitBC.size b (n - c.last))) σ ∧
    IsUnitaryParameter _ σ ψ ∧ Φ = realUnitaryAssembly b c χ ψ

theorem IsUnitaryLeviParameter.bounded {π : HilbertRepresentation.{0,w}
    (unitaryStandard b c).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (ClassicalTits.Unitary.level b c) .unitary component}
    (h : IsUnitaryLeviParameter b c π Φ) : Φ.Bounded := by
  obtain ⟨_, _, χ, ψ, _, hχ, _, _, rfl⟩ := h
  exact realUnitaryAssembly_bounded b c χ ψ (fun i => (hχ i).2.unitary)

theorem exists_isUnitaryLeviParameter (hGL : TemperedGLParameterStatement.{w})
    (hE : ExistenceStatement.{w})
    (π : HilbertRepresentation.{0,w} (unitaryStandard b c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    [BorelSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    (μ : Measure (unitaryStandard b c).pair.leviGroup.zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (unitaryStandard b c).pair.leviGroup π μ) :
    ∃ Φ, IsUnitaryLeviParameter b c π Φ ∧ Φ.Bounded := by
  obtain ⟨τ, σ, hB, hτ, hσ⟩ := unitary_exists_temperedBlocks b c hGL π hπu hπi μ hπ
  choose χ hχ using fun i => exists_glCharacterParameter (hτ i).2
  let : MeasurableSpace (unitaryReal (SplitBC.size b (n - c.last))).zeroGroup := borel _
  have : BorelSpace (unitaryReal (SplitBC.size b (n - c.last))).zeroGroup := ⟨rfl⟩
  have := (unitaryReal (SplitBC.size b (n - c.last))).locallyCompactSpace_zeroGroup
  obtain ⟨ψ, hψ⟩ := hE.2.2 _ σ Measure.haar hσ.2.1 hσ.1 (hσ.2.2 Measure.haar inferInstance)
  exact ⟨_, ⟨τ, σ, χ, ψ, hB, fun i => ⟨(hτ i).1, hχ i⟩, hσ, hψ, rfl⟩,
    realUnitaryAssembly_bounded b c χ ψ (fun i => (hχ i).unitary)⟩

end RealLevi
end Langlands.Endoscopy.GenericIntertwining
