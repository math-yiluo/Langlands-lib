import Langlands.Endoscopy.Cover.ParameterFibre

/-! # Factoring the auxiliary character on the whole pullback -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

private theorem compareFibreValues {S A B Z Y V : Type u}
    [Group S] [Group A] [Group B] [Group Z] [Group Y] [Group V]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (X : GroupExtension (rootsOfUnity 2 ℂ) B S)
    (P : GroupExtension Z Y S) (E : GroupExtension (rootsOfUnity 2 ℂ) V S)
    (e : A ≃* V) (he : ∀ z, e (R.inl z) = E.inl z)
    (he' : ∀ a, E.rightHom (e a) = R.rightHom a)
    (t : S) (pin : V → ℂ) (θ : V →* ℂˣ) (Δ : ℂ) (lam : Z →* ℂˣ)
    (χ : A →* ℂˣ) (η : S →* ℂˣ) (I : Pullback R.rightHom X.rightHom →* ℂˣ)
    (μ : B →* ℂˣ) (μ₁ : Pullback X.rightHom P.rightHom →* ℂˣ) (ν : Y →* ℂˣ)
    (law : PrimeFibreLaw E t pin θ η Δ) (hc : χ = θ.comp e.toMonoidHom)
    (hg : ∀ z, χ (R.inl z) = (rootsOfUnity 2 ℂ).subtype z)
    (hs : ∀ p : Pullback R.rightHom X.rightHom,
      χ p.val.1 * η (R.rightHom p.val.1) = I p * μ p.val.2)
    (ht : IsToralComparison R X P (rootsOfUnity 2 ℂ).subtype lam I χ
      ((η.comp P.rightHom) * ν) μ₁) :
    ComparedFibre R X P t (pin ∘ e) Δ lam I μ μ₁ ν := by
  obtain ⟨hμ, hdx, hz, _, hΔ⟩ := law R e X P I ν lam μ₁ he he' (hc ▸ ht)
  have hpin : (fun a => (χ a : ℂ)) ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype := by
    intro z a
    simp only [map_mul, hg, Units.val_mul]
  obtain ⟨hx, hy, hxy⟩ := ht.2.2 _ hpin 1
  have hratio (p : Pullback X.rightHom P.rightHom) : μ₁ p = μ p.val.1 * ν p.val.2 := by
    obtain ⟨r, hr⟩ := R.rightHom_surjective (X.rightHom p.val.1)
    let l : Pullback R.rightHom X.rightHom := ⟨(r, p.val.1), hr⟩
    let m : Pullback R.rightHom P.rightHom := ⟨(r, p.val.2), hr.trans p.property⟩
    have h := hxy p
    change primeOnTorus R P _ _ 1 m.val.2 = primeOnTorus R X _ _ 1 l.val.2 * _ at h
    rw [hy.2.1 m, hx.2.1 l, mul_assoc _ (I l : ℂ)] at h
    have h' : χ r * (η (P.rightHom p.val.2) * ν p.val.2) = I l * μ₁ p := by
      apply Units.ext
      rw [Units.val_mul (I l)]
      exact mul_left_cancel₀ (show (1 : ℂ) * (χ r : ℂ)⁻¹ ≠ 0 from
        mul_ne_zero one_ne_zero (inv_ne_zero (χ r).ne_zero)) h
    apply mul_left_cancel (a := I l)
    have hr' : R.rightHom r = P.rightHom p.val.2 := hr.trans p.property
    rw [← h', ← hr', ← mul_assoc, ← mul_assoc]
    exact congrArg (· * ν p.val.2) (hs l)
  refine ⟨hdx, hμ, hz, hratio, ?_, hΔ⟩
  intro x hx'
  obtain ⟨y, hy'⟩ := P.rightHom_surjective t
  let p : Pullback X.rightHom P.rightHom := ⟨(x, y), hx'.trans hy'.symm⟩
  have h := hΔ p hy'
  rw [hratio, Units.val_mul, ← mul_assoc] at h
  exact mul_right_cancel₀ (ν y).ne_zero h

section
variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
  {W : Type u} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}

private def splitRatio {t : TwoCocycle ρ} (a : ParameterCochain t q)
    (b : ParameterCochain (adjointCocycle f t) q) : ordinaryCocycles τ q :=
  ⟨⟨fun w => b.val w / analyticPull f (a.val w),
      b.val.continuous.div' ((analyticPull f).continuous.comp a.val.continuous)⟩, by
    intro w v
    change b.val (w*v) / analyticPull f (a.val (w*v)) =
      b.val w / analyticPull f (a.val w) * (q w • (b.val v / analyticPull f (a.val v)))
    rw [b.property, a.property, map_mul, map_mul, analyticPull_smul, smul_div']
    change _ / (_ * lCocycle (adjointCocycle f t) (q w, q v)) = _
    rw [mul_div_mul_right_eq_div, mul_div_mul_comm]⟩

private theorem pull_mul_splitRatio {tr tx : TwoCocycle ρ}
    (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q)
    (k : ParameterCochain (tr / tx) q) (u₁ : ParameterCochain (adjointCocycle f tx) q)
    (z₀ : ordinaryCocycles ρ q) (hz₀ : ∀ w, z₀.val w = k.val w * u₀.val w / r.val w) (w : W) :
    (ordinaryPull f q z₀ * splitRatio f u₀ u₁).val w =
      analyticPull f (k.val w) * u₁.val w / analyticPull f (r.val w) := by
  change analyticPull f (z₀.val w) * (u₁.val w / analyticPull f (u₀.val w)) = _
  rw [hz₀, map_div, map_mul, ← mul_div_mul_comm,
    mul_right_comm (analyticPull f (k.val w)), mul_div_mul_right_eq_div]

end

set_option maxHeartbeats 1500000 in
theorem parameterFibre : ParameterFibreStatement := by
  intro rel ev Γ M N W _ _ _ _ _ _ ρ τ f q S S₁ Z _ _ _ _ _ P lam tr tx u' J tor L hP d
    hL hJ hn hd hd₁ hcov x y hx hy U U₁ R X X₁ i g h π g₁ u₀
  obtain ⟨u₁, hu₁, hμ₁, aux⟩ := tor L hP hL hJ hn hd hd₁ hcov 2 x y tr hx hy
  obtain ⟨_, hμ, _, split⟩ := rel ev ρ q L hL hd hcov 2 x y tr tx hx hy
  let b := splitRatio f u₀ u₁
  refine ⟨u₁, b, hu₁, fun w => congrArg (· / analyticPull f (u₀.val w)) (hu₁ w),
    hμ u₀, hμ₁, ?_⟩
  intro r k a ha
  obtain ⟨hχ, hI, z, hz, _, compare⟩ := aux r k
  obtain ⟨z₀, hz₀, base⟩ := split r u₀ k
  have hLa : L z₀ = L a := by
    obtain ⟨c, hc⟩ := ha
    exact ((hL.2.1 a z₀).mpr ⟨c, fun w => (hz₀ w).trans (hc w)⟩).symm
  have heq : z = ordinaryPull f q z₀ * b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    rw [hz, ← hu₁ w]
    exact (pull_mul_splitRatio f r u₀ k u₁ z₀ hz₀ w).symm
  have hJz : (J z).toMonoidHom =
      (L a).toMonoidHom.comp P.rightHom * (J b).toMonoidHom := by
    rw [heq, map_mul]
    apply DFunLike.ext
    intro y
    change J (ordinaryPull f q z₀) y * J b y = L a (P.rightHom y) * J b y
    rw [hn z₀ _ (fun _ => rfl) y, hLa]
    rfl
  refine ⟨hχ, hI, ?_⟩
  intro V _ E e he he' t pin θ Δ law χ I μ μ₁ hχ' hc hI' hμ' hμ₁'
  have ht := compare χ I μ₁ hχ' hI' hμ₁'
  rw [hJz] at ht
  have hs := base χ μ I hχ' hμ' hI'
  rw [hLa] at hs
  exact compareFibreValues R X P E e he he' t pin θ Δ lam χ.val.toMonoidHom
    (L a).toMonoidHom I.toMonoidHom μ.val.toMonoidHom μ₁.val.toMonoidHom
    (J b).toMonoidHom law hc χ.property hs ht

end Langlands.Endoscopy.Cover
