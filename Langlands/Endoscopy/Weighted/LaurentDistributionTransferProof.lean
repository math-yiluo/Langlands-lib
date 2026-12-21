import Langlands.Endoscopy.Weighted.LaurentDistributionTransfer
import Langlands.Endoscopy.Weighted.PairedLaurentTransferProof
import Langlands.Endoscopy.Weighted.InvariantLeviDirectionsProof
import Langlands.Endoscopy.Weighted.RegularDistributionTransferProof

/-! # Transposition of matching and the Laurent series transfer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GeometricLie SimultaneousTransfer OrbitalGerm

attribute [local instance] LocalField.Laurent.valuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace OrbitalGerm

/-- A detecting family of regular evaluations embeds the test quotient in
the functions of the regular parameters. -/
private theorem eval_injective {P : Type*} (D : Tests) (ι : P → D.Index)
    (hd : ∀ r : D.Test, (∀ p, D.orbital (ι p) r = 0) → r ∈ D.kernel) :
    Function.Injective (LinearMap.pi (fun p => D.eval (ι p))) := by
  intro v w hvw
  obtain ⟨r, rfl⟩ := D.kernel.mkQ_surjective v
  obtain ⟨s, rfl⟩ := D.kernel.mkQ_surjective w
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero D.kernel).mpr
  apply hd
  intro p
  rw [map_sub, sub_eq_zero]
  exact congrFun hvw p

/-- Matching tests in both directions identifies their images in functions
of one common parameter. This determines the map of test quotients uniquely. -/
theorem matchingEquiv {P : Type*} (D E : Tests) (ι : P → D.Index) (κ : P → E.Index)
    (hd : ∀ r : D.Test, (∀ p, D.orbital (ι p) r = 0) → r ∈ D.kernel)
    (he : ∀ s : E.Test, (∀ p, E.orbital (κ p) s = 0) → s ∈ E.kernel)
    (h₁ : ∀ r : D.Test, ∃ s : E.Test, ∀ p, D.orbital (ι p) r = E.orbital (κ p) s)
    (h₂ : ∀ s : E.Test, ∃ r : D.Test, ∀ p, D.orbital (ι p) r = E.orbital (κ p) s) :
    ∃! T : E.Q ≃ₗ[ℂ] D.Q, ∀ p, T.toLinearMap.dualMap (D.eval (ι p)) = E.eval (κ p) := by
  let v := LinearMap.pi (fun p => D.eval (ι p))
  let w := LinearMap.pi (fun p => E.eval (κ p))
  have hv : Function.Injective v := eval_injective D ι hd
  have hw : Function.Injective w := eval_injective E κ he
  have hr : LinearMap.range w = LinearMap.range v := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      obtain ⟨s, rfl⟩ := E.kernel.mkQ_surjective s
      obtain ⟨r, h⟩ := h₂ s
      exact ⟨D.classOf r, funext h⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨r, rfl⟩ := D.kernel.mkQ_surjective r
      obtain ⟨s, h⟩ := h₁ r
      exact ⟨E.classOf s, (funext h).symm⟩
  let a := LinearEquiv.ofInjective v hv
  let b := LinearEquiv.ofInjective w hw
  let c := LinearEquiv.ofEq _ _ hr
  let T := (b.trans c).trans a.symm
  have ht (s : E.Q) : v (T s) = w s := by
    change (a (a.symm (c (b s)))).val = _
    rw [a.apply_symm_apply]
    rfl
  refine ⟨T, fun p => LinearMap.ext (fun s => congrFun (ht s) p), ?_⟩
  intro T' hT'
  apply LinearEquiv.ext
  intro s
  apply hv
  rw [ht]
  exact funext fun p => LinearMap.congr_fun (hT' p) s

end OrbitalGerm

/-- The Lie identity on regular distributions, using the dual of the
orbital matching equivalence and the original paired measures on the support. -/
theorem laurentDistributionTransfer.{a,x,y,b,z,t,g,u,w,o,d,i,f,l}
    {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {Ω : Type o} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    (D : Tests.{d,i}) (E : Tests.{f,l}) (ι : RegularParameter π ρ.first M.first → D.Index)
    (κ : RegularParameter π ρ.second M.second → E.Index) :
    LaurentDistributionTransferStatement M X Y m D E ι κ := by
  unfold LaurentDistributionTransferStatement
  intro R hlt hinv hX hY hA hB HA HB hK hT hsrc
  have hd := (invariantLeviDirections ρ.first M.first (fun g => (ρ.compat g).1)).2
    M.levi₁ m.leviSpan₁
  obtain ⟨-, U, W, μ, ν, -, h, -, j, hU, hW, -, -, -, hj, -, -, hp, -, -, -, -, -, -, hres⟩ :=
    pairedLaurentTransfer M X Y hlt hd hX hY hA hB HA HB hK hT
  obtain ⟨hn, horig⟩ := hres hinv (hsrc U W hU hW)
  have hc (N : (matchedCenter m).Clearing) : N.coefficient = ρ.coefficient M :=
    (DualCenterData.latticeComparison (matchedCenter m) N ρ M (fixedOrbitIndex m)).1
  refine ⟨exists_center_clearing _, hc, h, j, hj, ⟨μ, ν, hp, hn⟩, ?_⟩
  intro hD hE h₁ h₂
  have hE' (s : E.Test) (hs : ∀ p, E.orbital (κ (j p)) s = 0) : s ∈ E.kernel := by
    apply hE
    intro q
    obtain ⟨p, rfl⟩ := j.surjective q
    exact hs p
  obtain ⟨T, ht, hu⟩ := OrbitalGerm.matchingEquiv D E ι (fun p => κ (j p)) hD hE' h₁ h₂
  refine ⟨T, ht, hu, fun Z => ⟨?_, ?_⟩⟩
  · unfold regularSpan
    rw [Submodule.map_span]
    simp only [Set.image_image, ht]
  · intro N S S' hpair hS hS' δ hδ
    refine LinearMap.eqOn_span (f := S)
      (g := (N.coefficient : ℂ) • S'.comp T.toLinearMap.dualMap) ?_ hδ
    rintro _ ⟨_, ⟨p, hz, rfl⟩, rfl⟩
    change S (D.eval (ι p)) = (N.coefficient : ℂ) * S' (T.toLinearMap.dualMap (D.eval (ι p)))
    rw [hS p hz, ht, hS' p hz, hc]
    exact horig p (j p) (hpair p hz)

end Langlands.Endoscopy.Weighted
