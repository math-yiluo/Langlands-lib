import Langlands.Stabilization.Local.LeviGlobalization
import Langlands.Stabilization.Local.PadicGlobalizationProof
import Langlands.Stabilization.Local.LeviComparisonProof
import Langlands.Stabilization.Local.CentralImageProof

/-! # Globalization of a Levi pair with a prescribed central cocycle -/

noncomputable section

namespace Langlands.Stabilization.Local.LeviGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local LeviComparison

variable {Γ W L : Type} [Group Γ] [Group W] [TopologicalSpace W] [Group L] [TopologicalSpace L]
  {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ}

private theorem correct [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hq : Continuous q) (j : L →ₜ* W)
    (a : centralCocycles D (CentralImage.action D σ q))
    (b : centralCocycles D (CentralImage.action D σ (q.comp j.toMonoidHom)))
    (he : centralClass D _ b = centralClass D _ (CentralImage.pull j a)) :
    ∃ a' : centralCocycles D (CentralImage.action D σ q),
      centralClass D _ a' = centralClass D _ a ∧ ∀ w, a'.val (j w) = b.val w := by
  obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  let s := CentralImage.action D σ q
  let d : centralCocycles D s := ⟨coboundary D s t, by
    constructor
    · intro y
      exact (continuous_of_discreteTopology (f := fun g : Γ =>
        (t * centreAction D (σ g) t⁻¹).val y)).comp hq
    · intro g k
      change t * s (g * k) t⁻¹ = t * s g t⁻¹ * s g (t * s k t⁻¹)
      rw [map_mul s, MulAut.mul_apply, map_mul (s g), map_inv (s g) t]
      simp only [mul_assoc, inv_mul_cancel_left]⟩
  refine ⟨d * a, ?_, fun w => ?_⟩
  · apply QuotientGroup.eq_iff_div_mem.mpr
    rw [mul_div_cancel_right]
    exact ⟨t, rfl⟩
  · have e : d.val (j w) = b.val w / a.val (j w) := congrFun ht w
    exact (congrArg (· * a.val (j w)) e).trans (div_mul_cancel _ _)

private theorem central_lift [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hσ : ∀ g, Commute (σ g) θ.val) (hq : Continuous q) (j : L →ₜ* W)
    (z : H10 (terms D θ σ hσ) q)
    (b : centralCocycles D (CentralImage.action D σ (q.comp j.toMonoidHom)))
    (hb : CentralImage.Image hσ (localize j z) (centralClass D _ b)) :
    ∃ a : centralCocycles D (CentralImage.action D σ q),
      CentralImage.Image hσ z (centralClass D _ a) ∧ ∀ w, a.val (j w) = b.val w := by
  obtain ⟨c, him, -⟩ := (CentralImage.centralize hσ q hq z).1
  obtain ⟨x, t, a, hx, ht, rfl, ha⟩ := him
  have hi : CentralImage.Image hσ z (centralClass D _ a) := ⟨x, t, a, hx, ht, rfl, ha⟩
  have hp := (CentralImage.centralize hσ q hq z).2 a hi j
  have hu := (CentralImage.centralize hσ (q.comp j.toMonoidHom)
    (hq.comp j.continuous) (localize j z)).1
  obtain ⟨a', he, h⟩ := correct hq j a b (hu.unique hb hp)
  exact ⟨a', he.symm ▸ hi, h⟩

private theorem reindex_image {H : Type} [Group H] {τ : H →* D.datum.Aut}
    {r : L →* H} {p : L →* Γ} (π : Γ →* H) (hp : π.comp p = r)
    (hτ : ∀ g, Commute (τ g) θ.val)
    (x : Cocycle (terms D θ τ hτ) r)
    (a₀ : centralCocycles D (CentralImage.action D τ r))
    (hi : CentralImage.Image hτ (Quotient.mk _ x) (centralClass D _ a₀))
    (y : Cocycle (terms D θ (τ.comp π) (fun g => hτ (π g))) p)
    (hf : y.f = x.f) (hb : y.b = x.b) :
    ∃ b : centralCocycles D (CentralImage.action D (τ.comp π) p),
      CentralImage.Image (fun g => hτ (π g)) (Quotient.mk _ y) (centralClass D _ b) ∧
      b.val = a₀.val := by
  subst r
  obtain ⟨z, t, a, hz, ht, ha, hc⟩ := hi
  let z' : Cocycle (terms D θ (τ.comp π) (fun g => hτ (π g))) p :=
    ⟨z.f, z.continuous, z.law, z.b, z.compat⟩
  refine ⟨a₀, ⟨z', t, a, Quotient.sound ?_, ht, ha, hc⟩, rfl⟩
  obtain ⟨v, hv, hw⟩ : Equivalent z x := Quotient.exact hz
  exact ⟨v, hb.trans hv, fun g => (congrFun hf g).trans (hw g)⟩

attribute [local instance] FiniteGaloisLayer.galoisTopology

set_option maxHeartbeats 800000 in
theorem globalize : Statement := by
  intro F _ _ p K
  let := (padicField p).algebra
  intro f
  let := extensionAlgebra (padicField p) K f
  let := extensionAlgebra_finiteDimensional (padicField p) K f
  intro hK D θ σ hσ I hM r y a₀ hy
  let := Fintype.ofFinite (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier)
  obtain ⟨-, -, -, lift⟩ := LeviComparison.compare_classes hσ hM r
    (finiteGaloisQuotient_surjective (padicField p) K f hK)
  obtain ⟨x, hx, hi⟩ := lift y a₀ hy
  obtain ⟨E₀, φ, hE, ha, hg, hφ, hd, gl⟩ := PadicGlobalization.globalize p K f hK σ hσ x
  refine ⟨E₀, φ, hE, ha, hg, hφ, hd, ?_⟩
  intro c Ω _ _ _ h S E v unique
  let := (towerPadicField p v.val).algebra
  intro g hgf hE₀ j hj
  obtain ⟨π, hπ, hp, x', hf, hb, s, z, ⟨hz, hχ⟩, -⟩ :=
    gl S E v unique g hgf hE₀ j hj
  have hq : Continuous (projection S E) :=
    (RelativeWeilGroup.continuousProjection c F E).continuous.comp (S.toLevel E).continuous
  let _ : DiscreteTopology (E ≃ₐ[F] E) := ⟨rfl⟩
  obtain ⟨b, him, hval⟩ := reindex_image π hp hσ x a₀ hi x' hf hb
  rw [← hz] at him
  obtain ⟨a, ha', hr⟩ := central_lift (fun u => hσ (π u)) hq j z b him
  refine ⟨π, hπ, hp, z, s, x', a, hχ, hz, ?_, ?_, ha',
    fun w => (hr w).trans (congrFun hval w)⟩
  · rw [← hx]
    exact hf
  · rw [← hx, hb]
    rfl

end Langlands.Stabilization.Local.LeviGlobalization
