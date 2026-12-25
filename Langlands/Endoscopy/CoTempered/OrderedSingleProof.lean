import Langlands.Endoscopy.CoTempered.OrderedSingle
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Single-group trace comparison at the ordered product

This module proves `OrderedSingleStatement`. The private lemma `compare`
gives its first conclusion from the two cases of `OrderedSingle.Chart`;
the second conclusion reuses it with the matching relation of
`OrderedSingle.Geometry`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis BaseChange Tempered MeasureTheory
open TraceFormula QuotientIntegration
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open scoped Classical
universe u v k i g r o a d b

namespace OrderedSingle

private theorem transport (X Y : LocalGroup.{g})
    {V V' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (α : X.X ≃ₜ* Y.X) (hμ : X.haar.map α = Y.haar)
    {π : Representation ℂ X.X V} (hπ : IsAdmissible π)
    {ρ : Representation ℂ Y.X V'} (hρ : IsAdmissible ρ)
    (e : π.Equiv (ρ.comp α.toMonoidHom)) (T : Module.End ℂ V) (A : Module.End ℂ V')
    (he : e.toLinearEquiv.conj T = A) (f : SchwartzBruhat X.X) :
    twistedDistribution Y.haar ρ hρ A (Hecke.TestFunction.pullback α.symm.toHomeomorph f) =
      twistedDistribution X.haar π hπ T f := by
  have ha := isAdmissible_of_equiv e hπ
  have h₁ := LinearMap.congr_fun (twistedDistribution_eq_of_equivalent X.haar hπ ha e T) f
  have h₂ := twistedDistribution_comp_equiv α X.haar ρ hρ ha A f
  have h₃ : ∀ (ν : Measure Y.X) [ν.IsHaarMeasure], ν = Y.haar →
      twistedDistribution ν ρ hρ A = twistedDistribution Y.haar ρ hρ A := by
    intro ν _ hν
    subst ν
    rfl
  rw [← h₁, he, h₂, h₃ _ hμ]

private theorem open_ker {X : Type g} [Group X] [TopologicalSpace X]
    (χ : X →* ℂˣ) (hc : IsLocallyConstant fun z => (χ z : ℂ)) : IsOpen (χ.ker : Set X) := by
  have he : (χ.ker : Set X) = (fun z => (χ z : ℂ)) ⁻¹' {1} := by
    ext z
    exact ⟨fun hz => congrArg Units.val (show χ z = 1 from hz), fun hz => Units.ext hz⟩
  rw [he]
  exact hc {1}

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

private theorem principal (A : LocalSystem.{u,v,k,i,g,r,o,a} W)
    {G : Index (Quadratic W)} (hp : A.PacketInput G)
    (y : Key K) (hlt : y.G.degree < G.degree) : (A.transfer K).ECR1 y := by
  obtain ⟨H, rfl, ψ⟩ := y
  exact (hp.2 H hlt ψ).1.2.1

private theorem stable (B : PacketTable.{u,v,k,i,g,r,o} K) (y : Key K)
    (h : B.S.ConnectedTest (B.P y).group) :
    Generic.tableStable B _ (B.packet y) h.val = B.S.connectedValue (B.P y) (B.packet y) h := by
  simp only [Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

set_option maxHeartbeats 2400000 in
private theorem compare (A : LocalSystem.{u,v,k,i,g,r,o,a} W)
    {G : Index (Quadratic W)} (hp : A.PacketInput G) {x : Key K} (hx : x.G.degree ≤ G.degree)
    {p : (A.table K).Presentation x} {L : (A.table K).GeneralLinear}
    {θ : ∀ b, MulAut (L.points b)} (P : L.Sources p θ) (U : L.Twists p)
    (hu : L.Descends p θ P U) (j : Fin p.t) (ε : ZMod 2)
    (Y : LocalGroup.{g}) (S : Distribution Y.X) M
    (hc : Chart (A.transfer K) P j ε Y S M) :
    ∀ f z, LeviCycles.single U (p.gl j) ε f z → ∃ h, M f h ∧ S h = z := by
  intro f z hz
  let b := p.gl j
  let X := L.group ((A.table K).C.dim b)
  unfold LeviCycles.single at hz
  rcases hc with ⟨hε, α, c, hμ, ⟨e⟩, rfl, hm⟩ |
    ⟨hε, y, α, χ, hχ, e, β, hi, hμ, _, he, rfl, hmatch, hm⟩
  · rw [ite_eq_left hε] at hz
    refine ⟨_, hm f, ?_⟩
    have ht := transport X Y α hμ (L.rep b).property c.property e 1 1 (by
      apply LinearMap.ext
      intro w
      rw [LinearEquiv.conj_apply]
      exact LinearEquiv.apply_symm_apply _ w) f
    rw [twistedDistribution_one] at ht
    exact ht.trans hz
  · rw [ite_eq_right hε] at hz
    obtain ⟨_, _, _, hd, _⟩ := hi
    have hlt : (A.table K).C.dim b < G.degree :=
      ((p.proper (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)).gl_smaller j).trans_le hx
    rw [hd] at hlt
    let Q := (A.transfer K).gl y
    let Z := P b ⟨j,rfl⟩
    have hconj : e.toLinearEquiv.conj (U.T b).toLinearMap = Q.extension.toLinearMap := by
      apply LinearMap.ext
      intro w
      obtain ⟨v, hv⟩ := Z.projection.2.1 (e.symm w)
      have hw : e (Z.q v) = w := by rw [hv, Representation.Equiv.apply_symm_apply]
      rw [LinearEquiv.conj_apply]
      change e (U.T b (e.symm w)) = Q.extension w
      rw [← hv, (hu.2 b ⟨j,rfl⟩).2.2 Z.q v]
      exact (he v).symm.trans (congrArg Q.extension hw)
    have ha := (isAdmissible_twist_iff χ _ (open_ker χ hχ)).2 Q.rep.property
    have ht := transport X Q.glGroup α hμ (L.rep b).property ha e
      (U.T b).toLinearMap Q.extension.toLinearMap hconj f
    rw [twistedDistribution_twist_eq_weight _ χ hχ _ Q.rep.property] at ht
    obtain ⟨h, hm'⟩ := hmatch (schwartzBruhatWeight (fun z => (χ z : ℂ)) hχ
      (Hecke.TestFunction.pullback α.symm.toHomeomorph f))
    refine ⟨_, hm f h hm', ?_⟩
    have hpull : Hecke.TestFunction.pullback β (Hecke.TestFunction.pullback β.symm h.val) = h.val :=
      (Hecke.TestFunction.pullback β).apply_symm_apply h.val
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hpull, stable, ← principal A hp y hlt _ _ hm']
    exact ht.trans hz

end OrderedSingle

set_option maxHeartbeats 2400000 in
/-- The spectral comparison on one GL factor of a signed cycle: every
single-factor trace is matched under `OrderedSingle.Chart`, and the
geometric data of `OrderedSingle.Geometry` give `HasSingleTransfer` with
the descended wrap. -/
theorem orderedSingle : OrderedSingleStatement.{u,v,k,i,g,r,o,a,d,b} := by
  intro W _ _ A G hp K x hx p L θ P U hu j ε
  have hc := OrderedSingle.compare A hp hx P U hu j ε
  refine ⟨hc, ?_⟩
  intro ι _ _ X Y _ _ Γ η O E i n α S hg
  obtain ⟨shift, wrap, Z, Δ, hμ, hZ, hM⟩ := hg
  unfold LeviCycles.wrap
  rw [hu.1]
  exact ⟨shift, wrap, Z, Δ, hμ, hZ, hc _ _ _ hM⟩

end Langlands.Endoscopy.CoTempered
