import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLWeil
import Langlands.Endoscopy.Classical.SplitBCDualProof
import Langlands.Endoscopy.Real.TemperedParameter.Presentation

/-! # Tempered inducing data over the reals in split types B and C -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RealLevi

open Langlands.Weil.Archimedean Langlands.RealReductive MeasureTheory
open Langlands.Endoscopy.Real Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter ClassicalTits ClassicalForm ClassicalAdjoint ArchimedeanGLFactor
open SplitBC (Family points)
open scoped _root_.Matrix

universe w
variable (b : Family) {n m : ℕ}

/-- The split standard representation in adjoint coordinates. -/
def bcInclusion (n : ℕ) : SplitBC.dual b n →* ComplexGL (size (BC.kind b) n) := by
  cases b
  · exact SplitBC.standard .sp n
  · exact SplitBC.standard .oddSO n

theorem bcInclusion_mem (x : SplitBC.dual b n) :
    bcInclusion b n x ∈ group (BC.kind b) n := by
  intro _
  cases b
  · exact ⟨x.property.1, congrArg Units.val
      (DFunLike.congr_fun (SplitBC.dualStatement.{0} n).2.1.2 x)⟩
  · rw [gram_odd_eq_sp]
    exact ⟨x.property.1, congrArg Units.val
      (DFunLike.congr_fun (SplitBC.dualStatement.{0} n).1.2 x)⟩

/-- The full Weil homomorphism of the residual parameter, including the odd component. -/
def bcImage (φ : StandardParameter (.bc b m)) : RealWeil →* ComplexGL (size (BC.kind b) (m+1)) := by
  cases b <;> exact φ.toGL.val

theorem bcImage_apply (φ : StandardParameter (.bc b m)) (w : RealWeil) :
    bcImage b φ w = bcInclusion b (m+1) (φ.sectionMap.val w).left := by
  cases b
  · change SplitBC.standard .sp (m+1) (φ.sectionMap.val w).left * 1 = _
    exact mul_one _
  · change SplitBC.standard .oddSO (m+1) (φ.sectionMap.val w).left * 1 = _
    exact mul_one _

theorem bcImage_conjugate {φ φ' : StandardParameter (.bc b m)} (he : StandardParameter.Equiv φ φ') :
    ∃ g ∈ group (BC.kind b) (m+1), ∀ w, bcImage b φ' w = g * bcImage b φ w * g⁻¹ := by
  obtain ⟨x, hx⟩ := (StandardParameter.equiv_bc_iff φ φ').mp he
  refine ⟨_, bcInclusion_mem b x, fun w => ?_⟩
  rw [bcImage_apply, bcImage_apply, eq_mul_inv_iff_mul_eq]
  erw [← map_mul (bcInclusion b (m+1)), ← map_mul (bcInclusion b (m+1))]
  apply congrArg (bcInclusion b (m+1))
  exact (hx w).symm

/-- At residual rank zero the standard parameter is trivial. Positive ranks use
exactly the real tempered presentation and its standard image. -/
def IsBCResidual : ∀ n : ℕ, HilbertRepresentation.{0,w} (points b n ℝ) →
    (RealWeil →* ComplexGL (size (BC.kind b) n)) → Prop
  | 0, _, ψ => ψ = 1
  | m+1, σ, ψ => ∃ φ, IsBCParameter b m σ φ ∧ ψ = bcImage b φ

theorem IsBCResidual.properties {σ : HilbertRepresentation.{0,w} (points b n ℝ)}
    {ψ : RealWeil →* ComplexGL (size (BC.kind b) n)} (h : IsBCResidual b n σ ψ) :
    Continuous ψ ∧ BoundedOnWeil ψ ∧ ∀ w, ψ w ∈ group (BC.kind b) n := by
  cases n with
  | zero =>
    change ψ = 1 at h
    subst ψ
    refine ⟨continuous_const, ?_, fun w => (group _ _).one_mem⟩
    change IsCompact (closure (Set.range fun _ : RealWeil => (1 : ComplexGL _)))
    rw [Set.range_const, isClosed_singleton.closure_eq]
    exact isCompact_singleton
  | succ m =>
    obtain ⟨φ, _, rfl⟩ := h
    refine ⟨?_, ?_, fun w => by rw [bcImage_apply]; exact bcInclusion_mem b _⟩
    · cases b <;> exact φ.admissible.2.1
    · cases b <;> exact φ.bounded

theorem exists_isBCResidual (hE : ExistenceStatement.{w})
    {σ : HilbertRepresentation.{0,w} (points b n ℝ)}
    (hσ : IsIrreducibleUnitaryTempered (bcReal b n) σ) : ∃ ψ, IsBCResidual b n σ ψ := by
  cases n with
  | zero => exact ⟨1, rfl⟩
  | succ m =>
    let : MeasurableSpace (bcReal b (m+1)).zeroGroup := borel _
    have : BorelSpace (bcReal b (m+1)).zeroGroup := ⟨rfl⟩
    have := (bcReal b (m+1)).locallyCompactSpace_zeroGroup
    obtain ⟨φ, hφ⟩ := hE.1 b m σ Measure.haar hσ.2.1 hσ.1 (hσ.2.2 Measure.haar inferInstance)
    exact ⟨_, φ, hφ, rfl⟩

variable (c : EvenOrthogonal.Cuts n)

/-- A bounded parameter assignment for the actual Hilbert representation of the Levi.
Each general linear matrix is compared to the list model of its own Hilbert factor. -/
def IsBCLeviParameter (π : HilbertRepresentation.{0,w}
    (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup)
    (Φ : ClassicalAdjoint.Parameter (BC.level b c) .split (1 : RealWeil →ₜ* ℂˣ)) : Prop :=
  ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0,w} (GL (Fin (c.width k)) ℝ))
    (σ : HilbertRepresentation.{0,w} (points b (n - c.last) ℝ))
    (φ : ∀ k : c.ends, LRep .archimedean RealWeil (c.width k))
    (ψ : RealWeil →* ComplexGL (size (BC.kind b) (n - c.last))),
    IsHilbertBlockModel _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) π τ σ ∧
    (∀ k, IsIrreducibleUnitaryTempered (glReal (c.width k)) (τ k) ∧
      IsRealMatrixParameter (τ k) (φ k)) ∧
    IsIrreducibleUnitaryTempered (bcReal b (n - c.last)) σ ∧ IsBCResidual b _ σ ψ ∧
    ∀ w, Φ.toFun w = bcDualMatrix b c (fun k => (φ k).val w, ψ w)

theorem IsBCLeviParameter.bounded {π : HilbertRepresentation.{0,w}
    (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (BC.level b c) .split (1 : RealWeil →ₜ* ℂˣ)}
    (h : IsBCLeviParameter b c π Φ) : Φ.Bounded := by
  obtain ⟨_, _, φ, ψ, _, hφ, _, hψ, he⟩ := h
  unfold ClassicalAdjoint.Parameter.Bounded
  rw [funext he]
  exact compactClosure_blocks (f := fun i => (φ i).val) (g := ψ)
    (fun i => (hφ i).2.tempered) (hψ.properties b).2.1 (continuous_bcDualMatrix b c)

theorem exists_isBCLeviParameter (hGL : TemperedGLParameterStatement.{w})
    (hE : ExistenceStatement.{w})
    (π : HilbertRepresentation.{0,w}
      (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup π μ) :
    ∃ Φ, IsBCLeviParameter b c π Φ ∧ Φ.Bounded := by
  obtain ⟨τ, σ, hB, hτ, hσ⟩ := bcReal_exists_temperedBlocks b c hGL π hπu hπi μ hπ
  choose φ hφ using fun k => exists_realMatrixParameter (hτ k).2
  obtain ⟨ψ, hψ⟩ := exists_isBCResidual b hE hσ
  obtain ⟨hc, _, hd⟩ := hψ.properties b
  let Φ := bcAssembly b c (1 : RealWeil →ₜ* ℂˣ) (fun k => (φ k).val) ψ
    (fun k => (φ k).property.2.1) hc hd
  have h : IsBCLeviParameter b c π Φ :=
    ⟨τ, σ, φ, ψ, hB, fun k => ⟨(hτ k).1, hφ k⟩, hσ, hψ, fun _ => rfl⟩
  exact ⟨Φ, h, h.bounded b c⟩

end Langlands.Endoscopy.GenericIntertwining.RealLevi
