import Langlands.Endoscopy.Cover.ZPairTorus

/-! # Prime comparison on the torus of a z-pair from the character laws -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

section
variable {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] [Group W] [TopologicalSpace W]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
    {q : W →ₜ* Γ}

private def square_cochain {Y Y₁ : Type u} [AddCommGroup Y] [AddCommGroup Y₁]
    {σ : Representation ℤ Γ Y} {σ₁ : Representation ℤ Γ Y₁}
    (p : Representation.IntertwiningMap σ₁ σ) (g : Representation.IntertwiningMap ρ σ)
    (l : Representation.IntertwiningMap τ σ₁) (hsq : ∀ a, p (l a) = g (f a))
    (t : TwoCocycle σ) (v : ParameterCochain (adjointCocycle p t) q) :
    ParameterCochain (adjointCocycle f (adjointCocycle g t)) q :=
  ⟨⟨fun w => analyticPull l (v.val w), (analyticPull l).continuous.comp v.val.continuous⟩, by
    intro w w'
    change analyticPull l (v.val (w * w')) = analyticPull l (v.val w) *
      (q w • analyticPull l (v.val w')) * _
    rw [v.property, map_mul, map_mul, analyticPull_smul]
    congr 1
    apply (AnalyticDual.character τ).injective
    apply MonoidHom.ext
    intro a
    change TwoCocycle.eval σ t (q w, q w') (.ofAdd (p (l a.toAdd))) =
      TwoCocycle.eval σ t (q w, q w') (.ofAdd (g (f a.toAdd)))
    rw [hsq]⟩

private theorem compare_at (ha : AuxiliaryTorusStatement.{u,u,u,u})
    (ht : TorusFunctorStatement.{u,u,u,u}) (hr : RelativeCharacterStatement.{u,u,u})
    (ev : WeilEvaluationStatement.{u,u,u}) (hf : RootFactorStatement.{u,0,u,u,u,u})
    (hd : DescentStatement.{u,0,u,0,u}) (hd' : DescentStatement.{u,0,u,u,u})
    {S S₁ B : Type u} [CommGroup S] [CommGroup S₁] [Group B]
    [TopologicalSpace S] [TopologicalSpace S₁] (P : GroupExtension B S₁ S) (lam : B →* ℂˣ)
    (tx : TwoCocycle ρ) (u₁ : ParameterCochain (adjointCocycle f tx) q)
    (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ))
    (hs : ∀ (r k : W → AnalyticDual ρ) (z : ordinaryCocycles τ q),
      (∀ w, z.val w = analyticPull f (k w) * u₁.val w / analyticPull f (r w)) →
      ∀ b, J z (P.inl b) = (lam b)⁻¹) :
    TorusComparisonAt f q P lam tx u₁.val J := by
  intro L hP d hL hJ hn hb hb₁ hcov n _ x y tr hx hy U U₁ R X X₁ i g h π g₁
  obtain ⟨uniq, hpair⟩ := (ha ht hr ev ev f q L J d hL hJ hn hb hb₁ hcov).2
    n x y tr tx hx hy u₁
  refine ⟨u₁, fun _ => rfl, uniq, ?_⟩
  intro r k
  obtain ⟨hχ, _, hI, _⟩ := hr ev ρ q L hL hb hcov n x y tr tx hx hy
  obtain ⟨z, hz, hcmp⟩ := hpair r k
  have hsign := hs r.val k.val z hz
  refine ⟨hχ r, hI k, z, hz, hsign, ?_⟩
  intro χ I μ hχ' hI' hμ
  obtain ⟨hker, hall⟩ := hcmp μ hμ
  have hres : IsComparingCharacter X P (rootsOfUnity n ℂ).subtype lam μ.val.toMonoidHom := by
    refine ⟨μ.property, ?_⟩
    intro b
    let b₁ : d.toMonoidHom.ker := ⟨P.inl b, by
      change P.rightHom (P.inl b) = 1
      simp⟩
    exact (hker b₁).trans (hsign b)
  exact (hf hd hd' R X P _ lam).2 I.toMonoidHom hI'.1 χ.val.toMonoidHom
    (J z).toMonoidHom μ.val.toMonoidHom hres (hall χ I hχ' hI')

end

open scoped CategoryTheory.MonObj

/-- The same section cochain gives the comparisons for every compatible torus square. -/
theorem zPairTorus : ZPairTorusStatement.{u} := by
  intro hπ hp hz ha ht hr ev hf hd hd' F K W _ _ _ _ _ _ _ q L a D H Z J d hJ hg ξ e t hc he hh hee
  obtain ⟨hex, hres⟩ := hz hπ hp F K W q D H Z J d hJ hg ξ e t hc he hh hee
  obtain ⟨v, hv⟩ := hex.exists
  refine ⟨v, hv, ?_⟩
  intro M N _ _ ρ τ f g l i hsq hl hi S S₁ _ _ _ _ P A Q hn
  let u₁ := square_cochain f (zCentreMap K Z) g l hsq t v
  have hsign := (hres v hv).2 ρ τ f l i hl hi A Q P.inl hn
  exact compare_at f ha ht hr ev hf hd hd' P (ξ.lambdaH Q .prime) (adjointCocycle g t) u₁ A
    (fun r k z h b => (hsign k r z h b).1)

end Langlands.Endoscopy.Cover
