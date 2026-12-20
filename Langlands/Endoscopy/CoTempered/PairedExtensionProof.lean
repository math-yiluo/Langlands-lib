import Langlands.Endoscopy.CoTempered.PairedScalars
import Langlands.Endoscopy.CoTempered.PairedComponents
import Langlands.Endoscopy.ECR.ParabolicDescentProof

/-! # The two paired extensions from lower-degree character relations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairedExtension
open Langlands.Endoscopy.Classification HarmonicAnalysis BaseChange Packet
open scoped TensorProduct Classical

universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K K' : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {C : PacketTable.{u,v,w,i,g,r,o} K'} {y : Key K'}
    {G X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,r} X}

private theorem descent (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K') (S : Standard D y) :
    TwistedGL.IsArthurDescent ((D.gl y).glGroup.model (D.gl y).rep).representation
      S.T (D.gl y).extension := by
  refine ⟨?_, (D.gl y).intertwines, ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := S.projection.2.1 v
    rw [S.chart, S.chart, S.square]
  · intro q w
    obtain ⟨z, hz⟩ := S.projection.2.2.2 q
    rw [hz, hz, map_smul, S.chart]

private theorem residual_trace (D₀ : B.Transfers.{u,v,w,i,g,r,o,a}) (he : D₀.ECR2 x)
    (M : Model B x G X gl) (s : A (B.P x).I) (ε : (B.group x).X) (allowed : ℕ → Prop)
    (hr : M.ResidualIdentity D₀ s ε allowed) (f : SchwartzBruhat X.X) (hf : X.theta gl f = 1)
    (h : B.S.Test (B.P x).group) (hh : B.S.Support (B.P x) s h) :
    M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h) =
      B.S.distribution (B.P x) (B.packet x) s h := by
  obtain ⟨_, _, _, _, sums, matchTest, defining⟩ := hr
  obtain ⟨n, hn, k, hk⟩ := matchTest h hh
  have rel : ECR.Parabolic.TensorRelation (B.packet x) (D₀.E x s) n := by
    by_cases h1 : n = 1
    · rw [ECR.Parabolic.TensorRelation, ite_eq_left h1]
      exact he s
    · exact sums n h1 (hn.resolve_left h1)
  rw [defining f h hh n hn k hk, hf, one_mul]
  exact rel.apply hh hk

private theorem reflection_trace (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K')
    (he : D.ECR1 y) (M : Model B x G (D.gl y).glGroup (D.gl y).rep)
    (hr : ReflectionIdentity D y M) (f : SchwartzBruhat (D.gl y).glGroup.X)
    (hf : (D.L y).extendedTheta f = 1)
    (h : B.S.Test (B.P x).group) (hh : B.S.Support (B.P x) 0 h) :
    M.trace f (Hecke.TestFunction.leftTranslate (1 : (B.group x).X)⁻¹ h) =
      B.S.distribution (B.P x) (B.packet x) 0 h := by
  obtain ⟨_, _, _, _, matching, defining⟩ := hr
  obtain ⟨k, hk⟩ := matching f
  have hs : ∀ a, ¬ B.S.inIdentity (B.P x).group a → h.val a = 0 := by
    by_cases ho : B.C.kind (B.P x).group = .evenO
    · exact (hh ho).1 (Submodule.zero_mem _)
    · exact fun a ha => (ha (B.S.connected _ ho a)).elim
  rw [inv_one, Hecke.TestFunction.leftTranslate_one]
  exact (defining f k hk ⟨h, hs⟩).trans (by rw [← he f k hk, hf, one_mul]; rfl)

private theorem lower_residual (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {G : Index (Quadratic W)} (hp : L.PacketInput G)
    (x : Key K) (hlt : x.G.degree < G.degree) : (L.transfer K).ECR2 x := by
  obtain ⟨H, rfl, ψ⟩ := x
  exact (hp.2 H hlt ψ).1.2.2

private theorem degree_one {n : ℕ} (f : Fin n → ℕ) (j : Fin n) (h : n = 1) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

private theorem smaller {t : Key K} (p : B.Presentation t) (j : Fin p.t)
    (ht : p.t = 1) (Y : Index (Quadratic W)) (h : Y.extension = K) (ψ₁ : Y.Param)
    (hb : BlockImage B (p.gl j) Y h ψ₁) :
    p.residual.G.degree < t.G.degree ∧ Y.degree < t.G.degree := by
  obtain ⟨hp, _, _, hd, _⟩ := hb
  have he := p.balance
  rw [degree_one _ j ht] at he
  omega

private theorem detect (M : Model B x G X gl) (s : A (B.P x).I)
    (U : X.model gl ≃ₗ[ℂ] X.model gl) (θ : MulAut X.X) (ε : (B.group x).X)
    (hl : M.Lifts θ ε) (hc : M.Compatible s ε) (hθ : Continuous θ)
    (hsq : Function.Involutive θ)
    (hu : ∀ g v, U ((X.model gl).representation g v) =
      (X.model gl).representation (θ g) (U v))
    (he : ∀ f, twistedDistribution X.haar (X.model gl).representation gl.property
        U.toLinearMap f = 1 →
      ∀ h, B.S.Support (B.P x) s h → M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h) =
        B.S.distribution (B.P x) (B.packet x) s h)
    (c : (B.packet x).Support) (hw : weight B x c ≠ 0) (b : ℂ)
    (hb : ∀ j, (B.packet x).toSupport j = c → B.sign x j s = b) :
    (M.op c).extension.toLinearMap =
      b • TensorProduct.map U.toLinearMap (((B.group x).model c.val).representation ε) := by
  obtain ⟨z, hz⟩ := M.scalars U ε θ hl hu
  obtain ⟨f, hf⟩ := gl_test X gl θ hθ hsq U hu
  have H := full_character s z (M.covariance U ε z hz s hc)
    (fun h hh => (M.trace_compute U ε z hz f hf h).symm.trans (he f hf h hh))
  rw [hz, recover s z H c hw b hb]

theorem formulas_of_ecr (D₀ : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (G : LocalGroup.{g}) (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K')
    (h₀ : D₀.ECR2 x) (h₁ : D.ECR1 y) : Formulas D₀ x G D y := by
  unfold Formulas
  intro A₁ k c hw
  constructor
  · intro M s ε allowed hr hb
    let U := LinearEquiv.refl ℂ (A₁.glGroup.model A₁.rep)
    have he := detect M s U 1 ε hr.1 hr.2.2.2.1 continuous_id (fun _ => rfl)
      (fun _ _ => rfl) (fun f hf => residual_trace D₀ h₀ M s ε allowed hr f (by
        change twistedDistribution _ _ _ 1 f = 1 at hf
        rw [twistedDistribution_one] at hf
        exact hf)) c hw (B.sign x k s) hb
    apply M.actsBy_of_eq
    rw [he]
    apply congrArg (B.sign x k s • ·)
    refine TensorProduct.ext' fun v w => ?_
    rw [TensorProduct.map_tmul, levi, Induction.BinaryTensor.external_tmul]
    simp [U]
  · intro M S hr
    refine ⟨M.actsBy_of_eq c _ ?_, descent D y S⟩
    have he := detect M 0 A₁.extension A₁.twist 1 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1
      A₁.intertwines (reflection_trace D y h₁ M hr) c hw 1 (fun j _ => by
        rw [PacketTable.sign, map_zero, AddChar.map_zero_eq_one])
    rw [he, one_smul, map_one]
    rfl

/-- Lemma 6.3.1 for a one-block presentation, including the pointwise lifts. -/
theorem pairedExtension : PairedExtensionStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L G ψ hp B t p j ht Y h ψ₁ hb x D y
  obtain ⟨hx, hy⟩ := smaller p j ht Y h ψ₁ hb
  exact formulas_of_ecr (L.transfer G.extension) x (B.group t) D y
    (lower_residual L hp x hx) (hp.2 Y hy ψ₁).1.2.1

end Langlands.Endoscopy.CoTempered.PairedExtension
