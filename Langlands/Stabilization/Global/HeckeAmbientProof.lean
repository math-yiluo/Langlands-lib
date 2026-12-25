import Langlands.Stabilization.Global.HeckeAmbient

/-! # Proof of joint spectral support on the ambient twisted linear group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.GroupScheme
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w

/-- Every nonzero level or global coefficient of the fixed-radius expansion on the
ambient group comes from a unique parameter with the same radius and global class.
The level support is automorphic and the component vanishes off the simultaneous
image of the two labels. -/
theorem heckeAmbient : HeckeAmbientStatement.{u,v,w} := by
  intro hFR hJ hL F _ _ K _ _ _ A N Z _ _ P M V _ _ _ _ _ κ H _ _ t I U C hCl hEA hE hJt
  -- At an admissible level, a nonzero coefficient has a nonzero joint summand in its fibre.
  have key : ∀ S, Z.V ⊆ S → ∀ f : Z.Level S, ∀ b ∈ (U S f).support,
      b.val ∈ Z.U.CAutAt M S ∧ ∃! ψ, P.t ψ = t ∧ P.c ψ = classOf b := by
    intro S hS f b hb
    obtain ⟨J, hAt, ident, hlab⟩ := hJt S hS
    obtain ⟨hlev, -⟩ := hJ hFR Z S J H.B (H.terms S) H.central H.theta hAt.omega
      (fun f => H.test (includeLevel f)) t I U C hEA hE hAt.mainBound hAt.properBound
      hAt.trace hAt.eigen hAt.finite f
    have hsum : HasSum (fun a : J.fibre id t b => H.joint J f a.val) (U S f b) := (hlev b).1
    obtain ⟨a, ha⟩ : ∃ a : J.fibre id t b, H.joint J f a.val ≠ 0 := by
      by_contra hcon
      have hz : (fun a : J.fibre id t b => H.joint J f a.val) = fun _ => 0 :=
        funext fun a => not_not.mp fun h => hcon ⟨a, h⟩
      rw [hz] at hsum
      exact Finsupp.mem_support_iff.mp hb (hsum.unique hasSum_zero)
    have hrad : J.radius a.val = t := a.property.1
    have hfam : J.family a.val = b := a.property.2
    obtain ⟨hAut, hnorm, hweight⟩ := hlab f a.val ha
    have hb' : b.val ∈ Z.U.CAutAt M S := hfam ▸ hAut
    -- The automorphic class of `b` is `c(ψ)`, and the weight of `ψ` gives the radius.
    obtain ⟨ψ, hψ⟩ := (hCl.2.1 (classOf b)).mp ⟨S, b.val, hb', rfl⟩
    have ht : P.t ψ = t :=
      ((hnorm _ (hweight ψ (hψ.trans (congrArg classOf hfam).symm))).symm).trans hrad
    exact ⟨hb', ψ, ⟨ht, hψ⟩, fun ψ' h' => hCl.1 (h'.2.trans hψ.symm)⟩
  -- Every global test lies at an admissible level, where the global expansion is the
  -- push-forward of the level expansion along `classOf`.
  have glob : ∀ f : Z.D.space, ∀ c ∈ (C f).support, ∃! ψ, P.t ψ = t ∧ P.c ψ = c := by
    intro f c hc
    obtain ⟨bd, hbd⟩ := f.property.2.2.2
    obtain ⟨S, hS, hv⟩ := (hL Z.D Z.U.K Z.levels).2.1 bd Z.V
    let g : Z.Level S := ⟨f.val, (hv S le_rfl).2 _ f.property hbd⟩
    have hg : C f = Finsupp.mapDomain classOf (U S g) := (hE.group S hS g).symm
    rw [hg] at hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact (key S hS g b hb).2
  refine ⟨fun S hS f c hc => (key S hS f c hc).1, fun S hS f b hb => (key S hS f b hb).2,
    glob, fun c hc => ?_⟩
  -- The component at `c` along the identity is the coefficient of `c`.
  ext f
  simp only [HeckeStage.component, HeckeStage.regroup, LinearMap.comp_apply,
    Finsupp.lapply_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id, LinearMap.zero_apply]
  by_contra hne
  obtain ⟨ψ, hψ, -⟩ := glob f c (Finsupp.mem_support_iff.mpr hne)
  exact hc ⟨ψ, hψ⟩

end Langlands.Stabilization.Global
