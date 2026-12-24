import Langlands.Endoscopy.Tempered.CriticalTwistStatement

/-! # Twisted lift, vanishing of the main term and balance at the critical seed -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M p₁ p₂ p₃ v₁ k₁

namespace CriticalRow

private theorem twisted_lift {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n} (A : EndoscopicDatum N a₀)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* A.group) (ha : ∀ u, a₀ (ξ u).val.2 = 1) :
    ((ambientImage A ξ).twisted N.twist).Nonempty := by
  obtain ⟨z, hz, cob⟩ := A.cohomologous
  refine ⟨z⁻¹ * A.s, ?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
  · rw [mul_assoc]
    exact N.dual.mul_mem (N.dual.inv_mem hz.1) A.s_mem
  rintro _ ⟨⟨u, _⟩, rfl⟩
  have comm := congrArg Prod.fst (A.conj (ξ u).val (ξ u).property)
  change A.s * (ξ u).val.1 * A.s⁻¹ = A.cocycle (ξ u).val.2 * (ξ u).val.1 at comm
  rw [cob _ (A.le (ξ u).property), ha, one_mul] at comm
  change (ξ u).val.1 * (z⁻¹ * A.s) = z⁻¹ * A.s * (ξ u).val.1
  calc
    _ = z⁻¹ * (z * ((ξ u).val.1 * z⁻¹ * (ξ u).val.1⁻¹) * (ξ u).val.1) * A.s := by group
    _ = _ := by rw [← comm]; group

end CriticalRow

set_option maxHeartbeats 1400000 in
theorem criticalTwist :
    CriticalTwistStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,M,p₁,p₂,p₃,v₁,k₁} := by
  intro balance sigma fibres split fixed joint ordinary levels discrete level sums weyl endo h P E
    assembled deg Z _ _ Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ ψ φ t c trivialOn square red conn
  have twisted := CriticalRow.twisted_lift (J.datum e.val) ξ trivialOn
  obtain ⟨barred, geometry⟩ := sigma h N ψ square twisted red conn
  refine ⟨twisted, barred, fun T => ⟨(geometry T).1, ?_⟩⟩
  intro Y M₀ C I R A classifies spec trace expand V _ _ _ _ _ κ L _ _ sign regs ells
  have repeatBlock : ¬ φ.val.val.Nodup := by
    change ¬ E.setting.seed.Nodup
    rw [E.seed]
    obtain ⟨j, hj⟩ := E.L.repeated
    intro nodup
    have small := Multiset.nodup_iff_count_le_one.mp nodup (E.simple.entry j)
    rw [assembled.mult] at small
    exact hj.not_ge small
  have step := (level sums weyl endo).2 L J φ M₀ C h T Y
  suffices ∃ X : TwistedBalance.Expansion J φ M₀ C h T,
      X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value from
    ⟨this, balance sigma fibres h J φ M₀ C ψ T square twisted red conn spec this.choose⟩
  refine step ?_ ells
  intro f
  obtain ⟨U, fU, d, hf, radius, support, reg⟩ := regs f
  let A₀ := d.fibre (id ∘ classOf) t c
  have vanish (j : A₀) : L.main d fU j.val = 0 := by
    by_contra ne
    obtain ⟨χ, hc, distinct⟩ := support j.val ne
    have eq : χ = φ := classifies.1 (hc.trans j.property.2)
    exact repeatBlock (eq ▸ distinct)
  have cmp := (split fixed joint ordinary levels discrete Z L U d t I R (C t)
    radius trace expand id c).1
  refine ⟨U, fU, d, hf, cmp, ?_, reg⟩
  exact (congrArg tsum (funext vanish)).trans tsum_zero

end Langlands.Endoscopy.Tempered
