import Langlands.Representation.RealReductive.Instances.ConnectedRealPoints
import Langlands.Shimura.Unitary.SignatureUnitaryConnected

/-! # Connected real points of the signature unitary groups -/

noncomputable section

open Set Langlands.Shimura

set_option autoImplicit false

namespace Langlands.RealReductive

/-- The product of signature unitary groups, on the units of the product algebra, has a
continuous real curve from the identity to each of its elements. -/
theorem exists_pi_signatureUnitary_curve {I : Type*} {n : ℕ} (r : I → ℕ)
    (g : (AlgebraInvolution.pi fun i => signatureAdjoint n (r i)).unitary) :
    ∃ γ : ℝ → (AlgebraInvolution.pi fun i => signatureAdjoint n (r i)).unitary,
      Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  let σ := AlgebraInvolution.pi fun i => signatureAdjoint n (r i)
  let e := ContinuousMulEquiv.piUnits (M := fun _ : I => Matrix (Fin n) (Fin n) ℂ)
  let gi (i : I) : signatureUnitary n (r i) := ⟨e g.val i,
    ((signatureAdjoint n (r i)).mem_unitary_iff _).mpr
      (congrFun ((σ.mem_unitary_iff _).mp g.property) i)⟩
  choose γi hγi h0 h1 using fun i => exists_signatureUnitary_curve (r i) (gi i)
  let γ (t : ℝ) : σ.unitary := ⟨e.symm fun i => (γi i t).val,
    (σ.mem_unitary_iff _).mpr (funext fun i =>
      ((signatureAdjoint n (r i)).mem_unitary_iff _).mp (γi i t).property)⟩
  refine ⟨γ, (e.symm.continuous.comp (continuous_pi fun i =>
    continuous_subtype_val.comp (hγi i))).subtype_mk _, ?_, ?_⟩
  · apply Subtype.ext
    change e.symm (fun i => (γi i 0).val) = 1
    rw [← map_one e.symm]
    exact congrArg e.symm (funext fun i => congrArg Subtype.val (h0 i))
  · apply Subtype.ext
    change e.symm (fun i => (γi i 1).val) = g.val
    rw [← e.symm_apply_apply g.val]
    exact congrArg e.symm (funext fun i => congrArg Subtype.val (h1 i))

/-- Each `U(p, n - p)` has connected real points, with the signature given by
`signatureMatrix` for all natural numbers `n` and `p`. -/
theorem unitaryGroupConnectedRealPoints : UnitaryGroupConnectedRealPointsStatement := by
  intro n p
  let σ := AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p
  change σ.unitary.subtype.range = σ.unitary ∧ _
  refine ⟨Subgroup.range_subtype _, ?_⟩
  intro f _ hzero u hu
  let g : σ.unitary := ⟨u, hu⟩
  obtain ⟨γ, hγ, h0, h1⟩ := exists_pi_signatureUnitary_curve (fun _ : Unit => p) g
  exact hzero g ((isPreconnected_range hγ).subset_connectedComponent ⟨0, h0⟩ ⟨1, h1⟩)

end Langlands.RealReductive
