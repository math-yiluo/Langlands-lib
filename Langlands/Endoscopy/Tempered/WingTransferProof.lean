import Langlands.Endoscopy.Tempered.WingTransferStatement
import Langlands.Endoscopy.Tempered.WingGenericActionProof
import Langlands.Endoscopy.Tempered.GenericCoefficientProof
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

open Langlands.Endoscopy.Classification

universe u v x y s k w₀ v₀ w₁ i₀ g₀ r₀ o₀ a₀ d₀ d₁ a₁ l₁ e₁ k₁ v₁

open scoped Classical
set_option maxHeartbeats 6000000 in
/-- The generic-action conclusion for the connected split wing yields the
generic coefficient once the GL cycle matches are produced from the
single-block transfer data and the product identity is reduced to pure
tensors. -/
private theorem wingTransfer_of_genericAction (h : WingGenericActionStatement.{u,v,x,y,s,k}) :
    WingTransferStatement.{u,v,x,y,s,k,w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,d₀,d₁,a₁,l₁,e₁,k₁,v₁} := by
  intro W _ _ K B D₀ p hp F m hm ih d c r ψ flag P U χ U₀ χ₀ e D w he hw C n hn H N ξ
    _ _ _ ν _ _ _ _ _ _ μ₀ _ β θ α μ hμ hθ haxes X _ _ π hπ A V _ _ ρ b hρ σ N₀ ξ₀
    V₀ _ _ π₀ ha₀ ω₀ Single hω hsrc hrot hequiv Z _ _ _ _ _ _ _ _ _ κ _ Γ O E L _ q
    R₀ _ _ τ ha hsingle hdef R Δ hgen dg _ hadm Y T S
  let src := glCycleSource.{w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,u,u,v,d₀,y}
  have transfer : CycleFactorTransferStatement.{0,u,d₁,a₁,l₁,e₁,u} := cycleFactorTransfer
  let Match := fun i => CycleMatch (μ₀ i) (C.m i) (Single i)
  -- Each cycle is a GL cycle for the single-block match relation.
  have hcy : ∀ i, IsGLCycle.{u,u,u,v,y} σ (one_mul 1) (n i) (C.m i) (C.sign i)
      (μ i) (θ i) (N i) (ξ i) (ρ i) (Match i) := by
    intro i
    obtain ⟨M, hM⟩ := src.1 (Quadratic W) m hm c (C.pos ⟨i,0⟩)
    have hi : n i ∈ M.blocks := by rw [hM, hn i 0]; exact List.mem_singleton_self _
    exact (src.2 B D₀ _ M ih (n i) hi σ (one_mul 1) (C.sign i) (μ₀ i) (π₀ i) (ha₀ i)
      (N₀ i) (ξ₀ i) (ω₀ i) (Single i) (hω i).1 (hω i).2 (hsrc i) (C.m i) (θ i)
      (hrot i) (ρ i) (hequiv i)).2
  -- The Levi automorphism of the lift acts on the cycle coordinates by `θ`.
  have hlevi : ∀ h i, α (w.levi h) i = θ i (α h i) := by
    intro h i
    obtain ⟨a, rfl⟩ := e.surjective h
    rw [hw]
    change β (e.symm (e (D.act a))) i = θ i (β (e.symm (e a)) i)
    rw [e.symm_apply_apply, e.symm_apply_apply, hθ]
  have hc : ∀ i, Continuous (θ i) := by
    intro i
    have ht := (continuous_apply i).comp (α.continuous.comp (w.levi.continuous.comp
      (α.symm.continuous.comp (continuous_mulSingle (A := H) i))))
    apply ht.congr
    intro a
    change α (w.levi (α.symm (Pi.mulSingle i a))) i = θ i a
    rw [hlevi, α.apply_symm_apply, Pi.mulSingle_eq_same]
  let : ∀ i, (μ i).IsHaarMeasure :=
    fun i => Measure.pi.isHaarMeasure (fun _ : Fin (C.m i + 1) => μ₀ i)
  -- Single-block transfer gives a matching target test with the matched value.
  have hmatch : ∀ i f z, Match i f z → ∃ g : SchwartzBruhat (Z i),
      (∀ γ, O.factorSum i γ f = E.factorSum i γ g) ∧
      ∑ a, q i a * Character.distribution (κ i) (τ i a) (ha i a) g = z := by
    intro i f z hf
    let t := cycleTwist σ (one_mul 1) (n i) (C.sign i)
    have ht : Continuous t.toMonoidHom := by
      have hd : Continuous (fun a : GeneralLinear (n i) F.Carrier =>
          fun _ : Fin (C.m i + 1) => a) := continuous_pi fun _ => continuous_id
      apply ((continuous_apply (Fin.last (C.m i))).comp ((hc i).comp hd)).congr
      intro a
      change θ i (fun _ => a) (Fin.last (C.m i)) = t a
      rw [hrot, ite_eq_left rfl]
    obtain ⟨g, hg, hval⟩ := transfer O E i (hc i) (μ₀ i) t.toMonoidHom ht (C.m i)
      (ContinuousMulEquiv.refl (H i)) (Single i) _ (hsingle i) f z hf
    exact ⟨g, hg, by simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hval⟩
  -- The product identity on pure tensors of matched tests.
  have hA : ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : Fin C.n → ℂ), (∀ i, Match i (f i) (z i)) →
      twistedDistribution ν π hπ A.toLinearMap
        (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i := by
    intro f z hf
    have ht := (leviProductTransfer μ θ hc κ Γ O E).2 q τ ha Match hmatch P w ν α hμ hlevi
      (X := fun _ : Unit => X) (fun _ => π) (fun _ => hπ) (fun _ => A) (fun _ => 1)
      (by intro g k hprod; simpa using hdef g k hprod) f z hf
    simpa using ht
  have hf : FixesGeneric T S U χ :=
    (h F m hm d c r ψ e D w he hw C n hn ν μ β θ hμ hθ haxes π hπ A ρ b Match
      hρ hcy hA).2.2.2.2 R Δ (fun _ => hgen)
  obtain ⟨z, hz, _, ⟨a, _, hg, hu, heq⟩, _, f, hne, _, hval⟩ :=
    genericCoefficient dg U χ Y (fun _ => hadm) T S () hgen.1
      (fun x hx => (hx (Subsingleton.elim x ())).elim) hf
  exact ⟨z, hz, ⟨a, hg, hu, heq⟩, f, hne, hval⟩

/-- The generic coefficient from the transfer identity for a connected split
even wing, at all universe levels. -/
theorem wingTransfer :
    WingTransferStatement.{u,v,x,y,s,k,w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,d₀,d₁,a₁,l₁,e₁,k₁,v₁} :=
  wingTransfer_of_genericAction wingGenericAction

end Langlands.Endoscopy.Tempered
