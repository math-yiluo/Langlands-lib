import Langlands.Endoscopy.CoTempered.MixedLabelFamily

/-! # Transport of marked quotients through the mixed derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedReplacement MixedTail MixedEndpoint
universe u g r i o w v j a h k l g₀ r₀ g₁ r₁ f

namespace MixedLabel

private theorem occurs {U : Type a} {x y : U →₀ ℕ} {m : ℕ} {z : U}
    (hx : x z ≠ 0) (hle : x ≤ m • y) : y z ≠ 0 := by
  intro hy
  have hz := hle z
  rw [Finsupp.smul_apply,hy,smul_zero] at hz
  exact hx (Nat.eq_zero_of_le_zero hz)

private theorem word_eq {W : Type w} [DecidableEq W] {φ ψ : Multiset (W × ℕ)}
    {p q : W → ℕ → ℂ} {C : StarChain φ p} {B : StarChain ψ q}
    (Z : JacquetSpectrum.{w,v,a} W) (ξ : Z.Rep)
    (hb : B.ρ = C.ρ) (hd : B.d = C.d) (ht : B.t = C.t) (hm : B.m = C.m) :
    word Z B ξ = word Z C ξ := by
  simp only [word,hb,hd,ht,hm]

end MixedLabel
open MixedLabel

/-- Identification of the labels and construction of all four Jacquet conditions. -/
theorem mixedLabelFamily : MixedLabelFamilyStatement.{u,g,r,i,o,w,v,j,a,h,k,l,g₀,r₀,g₁,r₁,f} := by
  intro replacement character tail enlarge neighbors points runs occurrence gap endpoint descent
    W inst X C Z L dual hρ hg σ σ' τ K hc D
  have pos : ∀ z ∈ X.φ₀, 0 < z.2 := K.blocks ▸ K.T.len_pos
  have param : Z.system.param σ = X.φ₀ := by rw [← K.atBase,K.T.param₀,K.blocks]
  have values : ∀ c e, (c,e) ∈ X.φ₀ → X.p₀ c e = correction X.φ₀ c e * Z.gen σ c e := by
    intro c e he
    exact (D.values c e he).trans (congrArg (fun φ => correction φ c e * Z.gen σ c e) param)
  obtain ⟨rule,bound⟩ := tail Z C σ L D.base D.criterion param
  obtain ⟨hfull,π,μ,hπ,hμ,hparam,hgen⟩ := character C dual (X.block,X.D.factors.b) hρ hg
    Z.system σ D.base.even pos param D.values D.criterion rule hc
  have eq : μ = σ' := D.unique _ _ D.T
    ((D.others μ (.inl hparam) D.T (occurs D.first (bound hc hfull π μ hπ hμ))).resolve_left
      D.residual.2) D.residual.1
  subst μ
  have away : (X.block ≠ C.ρ ∨ X.D.b < C.d) →
      Z.gen τ X.block X.D.b = Z.gen (K.T.dual K.summand) X.block X.D.b := by
    intro he
    have hξ : Z.system.param (K.T.dual K.summand) =
        X.φ₀ + Multiset.replicate 2 (X.block,X.D.b) := by
      rw [K.T.param,K.blocks,K.label,K.length]
    have hr : ∀ c e, (c,e) ∈ X.φ₀ → Z.system.gen (K.T.dual K.summand) c e = Z.system.gen σ c e := by
      intro c e he
      exact (K.T.restrict K.summand c e (K.blocks.symm ▸ he)).trans
        (congrArg (fun π => Z.system.gen π c e) K.atBase)
    obtain ⟨B,hb,hd,ht,hm,hcB,run⟩ := enlarge replacement character C dual (X.block,X.D.factors.b)
      hρ hg Z.system σ (K.T.dual K.summand) hc he (fun z hz => ⟨pos z hz,D.selfDual z hz⟩)
      param D.values hξ hr D.criterion
    obtain ⟨E⟩ := D.enlarged he B hb hd ht hm hcB
    obtain ⟨rule',bound'⟩ := tail Z B (K.T.dual K.summand) L E D.criterion hξ
    obtain ⟨hfull',π',ν,hπ',hν,hparam',hgen'⟩ := run E.even rule'
    rw [← hb,← hd] at hfull'
    have le := bound' hcB hfull' π' ν hπ' hν
    have le' := (word_eq Z (K.T.dual K.summand) hb hd ht hm).symm.trans_le le
    have eq : ν = τ := D.unique _ _ D.η
      ((D.others ν (.inr hparam') D.η (occurs (D.second he) le')).resolve_left D.ambient.2) D.ambient.1
    subst ν
    exact hgen'
  have above (hb : X.block = C.ρ) (hn : C.t ≤ X.D.b) :
      (C.t = C.d → ∃ τ', Z.system.chain C.ρ X.D.b ((X.D.b-C.d)/2) τ = some τ' ∧
        Z.system.deriv C.ρ C.d τ' = none) ∧
      (C.d < C.t → Z.system.chain C.ρ X.D.b ((X.D.b-(C.t-2))/2) τ ≠ none) := by
    obtain ⟨p,hp,F,Y,ρ,x,N,A,H,J,c,G,Q,he,hJ,hadd,ha,hD⟩ := D.top hb hn
    have parity : X.D.b % 2 = C.t % 2 := by
      have h := K.T.parity C.t (by rw [K.label,hb,K.blocks]; exact C.mem _ C.dt le_rfl C.parity)
      rw [K.length,Nat.even_iff,Nat.even_iff] at h
      omega
    have descending := (descent points runs occurrence gap endpoint F Y ρ x Z C.ρ X.D.b C.d C.t G Q L σ' τ N A H J c
      (A.symm D.T) (A.symm D.η) C.hd C.dt hn C.parity parity he hJ hadd ha
      (by simpa only [Equiv.apply_symm_apply] using hD)).2
    have hi : (fun a b : W => Classical.propDecidable (a = b)) = inst := Subsingleton.elim _ _
    rw [hi] at descending
    exact descending
  have hg' : dual K.T.b = K.T.b := by rw [K.label,hg]
  have tests := neighbors replacement Z.system K.T K.summand C dual hρ hg' σ' τ D.criterion K.inputs
    K.hnt K.blocks hc D.selfDual hparam (by rw [K.atBase]; exact hgen)
    (by rw [K.label,K.length]; exact D.paramτ) D.restrict (by rw [K.label,K.length]; exact away)
    (by
      rw [K.label,K.length]
      intro hb hdt hn
      rw [hb]
      exact (above hb hn).2 hdt)
  rw [K.label,K.length] at tests
  refine ⟨⟨Z.system,D.criterion,σ,pos,param,values,K,dual,D.selfDual,hρ,hg,σ',hparam,hgen,τ,
    D.paramτ,D.restrict,?_,tests.1,tests.2.1,tests.2.2⟩,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  intro hb htd hn
  exact (above hb (htd.trans_le hn)).1 htd

end Langlands.Endoscopy.CoTempered
