import Langlands.Endoscopy.Cover.GeometricComparison

/-! # Absolute parameters and evaluation on root lifts -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor LocalDuality

universe u
namespace GeometricComparison

variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra F K]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}

theorem restrict_injective
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    Function.Injective (restrictDual F K E T) := by
  intro a b h
  apply (AnalyticDual.character _).injective
  apply MonoidHom.ext
  intro x
  obtain ⟨m, hm⟩ := (cocharacterLattice.towerExtension_bijective F K E T hT).2 x.toAdd
  have he : x = Multiplicative.ofAdd (cocharacterLattice.towerExtension F K E T m) :=
    congrArg Multiplicative.ofAdd hm.symm
  rw [he]
  exact DFunLike.congr_fun (congrArg (AnalyticDual.character (torusAction F K T)) h)
    (Multiplicative.ofAdd m)

private def combine {Γ N W : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup N]
    [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ N} {π : W →ₜ* Γ}
    {t : TwoCocycle ρ} (b : BoundedPairs ρ π) (hb : negativeDifferential ρ π b = t)
    (z : ordinaryCocycles ρ π) : ParameterCochain t π := by
  refine ⟨(BoundedPairs.rep ρ π b).val.2 * z.val, ?_⟩
  intro w v
  have hc := (BoundedPairs.rep ρ π b).property.2 w v
  change (BoundedPairs.rep ρ π b).val.1 = t at hb
  rw [hb] at hc
  simp only [ContinuousMap.mul_apply, hc, z.property w v, smul_mul']
  ac_rfl

variable [TopologicalSpace F] [TopologicalSpace K] {J : Type u} [Finite J]
    {D : CoverDatum F K T J}

private theorem value {V : Type u} [Group V]
    {R : GroupExtension (rootsOfUnity 2 ℂ) V (Lie.AffinePoints T.toGrp F)}
    {e : V ≃* D.DoubleCover} (hl : ∀ s, e (R.inl s) = D.inl s)
    (hr : ∀ t, D.projection (e t) = R.rightHom t)
    {ψ : V →* ℂˣ} {y : D.DoubleCover} {v : ℂ} (hv : (ψ (e.symm y) : ℂ) = v) :
    D.ToralValue R e ψ y v := by
  refine ⟨hv, ?_⟩
  intro B Z Y _ _ _ X P lam I η₃ μ₁ hc pin hp ε
  have hg : pin ∘ e ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype := by
    intro s t
    simp only [Function.comp_apply, map_mul, hl, hp]
    rfl
  obtain ⟨hx, ha, hcomp⟩ := hc.2.2 _ hg ε
  refine ⟨hx, ?_⟩
  intro b hb
  have h : R.rightHom (e.symm y) = P.rightHom b.val.2 := by
    rw [← hr, e.apply_symm_apply, ← hb]
    exact b.property
  let c : Pullback R.rightHom P.rightHom := ⟨(e.symm y, b.val.2), h⟩
  rw [← hcomp b]
  refine Eq.trans ?_ (ha.2.1 c).symm
  change _ = ε * (pin (e (e.symm y)))⁻¹ * ((ψ (e.symm y) * η₃ b.val.2 : ℂˣ) : ℂ)
  rw [e.apply_symm_apply, Units.val_mul, hv, mul_assoc (ε * _)]

end GeometricComparison

open GeometricComparison in
theorem geometricComparison : GeometricComparisonStatement := by
  intro hdiff hroots F K _ _ _ _ _ _ G H _ _ T U i j f hG hH hi hj hT hU ρ R S
  obtain ⟨hS, hdif⟩ := hdiff hroots F K G H T U i j f hG hH hi hj hT hU
  refine ⟨hS, ?_⟩
  intro D hform χ hχ hct
  obtain ⟨hgood, hcts, hex, htuple⟩ := hdif χ hχ
  have hθex := hex hform hct
  refine ⟨hθex, ?_⟩
  intro E _ _ _ _ P A W _ _ π q art M hM hd hcomp C p matchesChi
  obtain ⟨b, hb⟩ := hd (A.t p)
  have hinj := restrict_injective (E := E) hT
  have hu (r r' : ParameterCochain (A.t p) π) (h : matchesChi r) (h' : matchesChi r') : r = r' := by
    apply Subtype.ext
    exact ContinuousMap.ext (fun w => hinj ((h w).trans (h' w).symm))
  constructor
  · obtain ⟨θ, hθ, _⟩ := hθex
    obtain ⟨e, he, _⟩ := hcomp.1 p
    obtain ⟨z, hz, _⟩ := he.2.2 _ hgood (hcts hct) _ hθ C b hb
    exact ⟨combine b hb z, hz, fun r hr => hu _ _ hr hz⟩
  intro r hr θ hθ e he X
  let g : A.groupAt π M hM hd p →ₜ* D.DoubleCover :=
    { e.toMulEquiv.toMonoidHom with continuous_toFun := e.continuous }
  let ψ : GenuineCharacter X.inl := ⟨θ.val.comp g, by
    intro s
    change θ.val (e (X.inl s)) = _
    rw [he.1 s]
    exact θ.property s⟩
  refine ⟨ψ, ?_, fun _ => rfl, ?_⟩
  · obtain ⟨z, hz, hv⟩ := he.2.2 _ hgood (hcts hct) _ hθ C b hb
    intro u
    exact ⟨b, z, hb, fun w => congrArg (AnalyticDual.character _)
      (hinj ((hr w).trans (hz w).symm)), hv u⟩
  intro γH a δ γT ha hreg
  obtain ⟨hxt, ht⟩ := htuple γH a ha hreg
  refine ⟨hxt, ?_⟩
  intro x hx hsym
  obtain ⟨hl, hval⟩ := ht x hx
  refine ⟨hl, ?_⟩
  intro c hc
  obtain ⟨hproj, _, heval⟩ := hval c hc
  refine ⟨hproj, value he.1 he.2.1 ?_⟩
  change (θ.val (e (e.symm (D.toCover (1, c)))) : ℂ) = _
  rw [e.apply_symm_apply]
  exact ((heval θ hθ).2 hsym).symm

end Langlands.Endoscopy.Cover
