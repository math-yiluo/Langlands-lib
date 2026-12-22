import Langlands.Endoscopy.Rigid.LevelTransition
import Langlands.Cohomology.Profinite.CrossedHomomorphisms

/-! # Cocycles at the finite levels of `u` that become coboundaries two levels down

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Theorem 3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology CategoryTheory

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-! ### Hilbert 90 for crossed homomorphisms into `Kˣ` -/

section Hilbert90

variable [IsGalois F K]

omit [IsGalois F K] in
theorem toMul_unitsModule_ρ (σ : K ≃ₐ[F] K) (x : Kˣ) :
    Additive.toMul ((unitsModule F K).ρ σ (Additive.ofMul x : unitsModule F K)) =
      Units.map (σ : K →* K) x :=
  Units.ext (coe_unitsModule_ρ_apply σ (Additive.ofMul x : unitsModule F K))

theorem isLocallyConstant_units_map (e : Kˣ) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => Units.map (σ : K →* K) e := by
  have h := (isLocallyConstant_apply (unitsModule F K) (Additive.ofMul e : unitsModule F K)).comp
    fun a : unitsModule F K => (Additive.toMul a : Kˣ)
  convert h using 1
  funext σ
  exact (toMul_unitsModule_ρ σ e).symm

/-- Hilbert 90 for an open subgroup `U` of `Γ`: a locally constant crossed homomorphism
`U → Kˣ` is `g ↦ g(b)/b`. -/
theorem exists_eq_of_crossedHom_openSubgroup (U : OpenSubgroup (K ≃ₐ[F] K))
    (f : ↥(U : Subgroup (K ≃ₐ[F] K)) → Kˣ) (hf : IsLocallyConstant f)
    (hmul : ∀ g h, f (g * h) = f g * Units.map ((g : K ≃ₐ[F] K) : K →* K) (f h)) :
    ∃ b : Kˣ, ∀ g, f g = Units.map ((g : K ≃ₐ[F] K) : K →* K) b * b⁻¹ := by
  let A := Rep.res (U : Subgroup (K ≃ₐ[F] K)).subtype (unitsModule F K)
  have : Subsingleton (cohomology A 1) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_one_res_unitsModule U)
  obtain ⟨a, ha⟩ := exists_eq_sub_of_crossedHom A
    (fun g => (Additive.ofMul (f g) : unitsModule F K)) (hf.comp _) (fun g h => by
      have e := hmul g h
      rw [← toMul_unitsModule_ρ] at e
      exact congrArg (fun x : Kˣ => (Additive.ofMul x : unitsModule F K)) e)
  refine ⟨Additive.toMul a, fun g => ?_⟩
  have h := congrArg Additive.toMul (ha g)
  change f g = Additive.toMul (α := Kˣ) ((unitsModule F K).ρ (g : K ≃ₐ[F] K) a) /
    Additive.toMul (α := Kˣ) a at h
  rw [h, div_eq_mul_inv]
  congr 1

/-- Hilbert 90 for `Γ`: a locally constant crossed homomorphism `Γ → Kˣ` is `σ ↦ σ(b)/b`. -/
theorem exists_eq_of_crossedHom (f : (K ≃ₐ[F] K) → Kˣ) (hf : IsLocallyConstant f)
    (hmul : ∀ σ τ, f (σ * τ) = f σ * Units.map (σ : K →* K) (f τ)) :
    ∃ b : Kˣ, ∀ σ, f σ = Units.map (σ : K →* K) b * b⁻¹ := by
  obtain ⟨b, hb⟩ := exists_eq_of_crossedHom_openSubgroup ⊤
    (fun g : ↥((⊤ : OpenSubgroup (K ≃ₐ[F] K)) : Subgroup (K ≃ₐ[F] K)) => f g.1)
    (hf.comp_continuous continuous_subtype_val) fun g h => hmul g.1 h.1
  exact ⟨b, fun σ => hb ⟨σ, trivial⟩⟩

end Hilbert90

private theorem comm_aux {G : Type*} [CommGroup G] {p₁ p₂ p₃ v₁ v₂ v₃ c : G}
    (hp : p₁ * p₂ = p₃ * c) (hv : v₁ * v₂ = v₃ * c) :
    p₃ * v₃⁻¹ = p₁ * v₁⁻¹ * (p₂ * v₂⁻¹) := by
  have h : p₁ * v₁⁻¹ * (p₂ * v₂⁻¹) = p₁ * p₂ * (v₁ * v₂)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [h, hp, hv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

section Coboundary

variable [IsGalois F K]

/-- The index `[Γ : N]` of a level, as a positive integer. -/
def Level.card (j : Level F K) : ℕ+ := ⟨Nat.card j.Quot, Nat.card_pos⟩

/-- **Lifting a cocycle from `u_{E/F,n[E:F]}` to `R_{E/F}[n]`.** Let `j = (E/F, n)` and
`k = (E/F, n[E:F])`. The image under the transition map `u_k → u_j` of a locally constant
`1`-cocycle `z` with values in `u_k(K)` lifts to a locally constant `1`-cocycle with values in
`R_{E/F}[n](K)`. -/
theorem exists_levelR_cocycle_lift (j : Level F K)
    (hroot : ∀ β : Kˣ, ∃ γ : Kˣ, γ ^ (j.order : ℕ) = β)
    (z : (K ≃ₐ[F] K) → LevelU (j.scale j.card)) (hz : IsLocallyConstant z)
    (hcoc : ∀ σ τ, z (σ * τ) = z σ * σ • z τ) :
    ∃ y : (K ≃ₐ[F] K) → levelR j, IsLocallyConstant (fun σ => (y σ).val) ∧
      (∀ σ τ, (y (σ * τ)).val = (y σ).val * σ • (y τ).val) ∧
      ∀ σ, (QuotientGroup.mk (y σ) : LevelU j) = transitionU (j.le_scale j.card) (z σ) := by
  set n := (j.order : ℕ) with hn
  set D := (j.card : ℕ) with hD
  have hkord : ((j.scale j.card).order : ℕ) = n * D := PNat.mul_coe _ _
  have hcardk : Nat.card (j.scale j.card).Quot = D := rfl
  set h := j.le_scale j.card
  -- lift `z` to `R_k`
  set zt : (K ≃ₐ[F] K) → levelR (j.scale j.card) := fun σ => (z σ).out with hzt
  have hzt_mk : ∀ σ, (QuotientGroup.mk (zt σ) : LevelU (j.scale j.card)) = z σ := fun σ =>
    QuotientGroup.out_eq' (z σ)
  have hztc : IsLocallyConstant fun σ => (zt σ).val := hz.comp fun q : LevelU (j.scale j.card) => q.out.val
  -- the coboundary of the lift is constant
  have hdiag : ∀ σ τ, ∃ c : Kˣ, c ^ (n * D) = 1 ∧
      (zt σ).val * σ • (zt τ).val = (zt (σ * τ)).val * levelConst (j.scale j.card) c := by
    intro σ τ
    have h1 : (QuotientGroup.mk (zt (σ * τ)) : LevelU (j.scale j.card)) =
        QuotientGroup.mk (zt σ * levelRAction (j.scale j.card) σ (zt τ)) := by
      rw [hzt_mk, QuotientGroup.mk_mul, hcoc, ← hzt_mk σ, ← hzt_mk τ]
      rfl
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
    obtain ⟨c, hc, hfun⟩ := h1
    refine ⟨c, by rw [← hkord]; exact hc, ?_⟩
    have h2 : ((zt (σ * τ))⁻¹ * (zt σ * levelRAction (j.scale j.card) σ (zt τ)) : levelR (j.scale j.card)).val =
        levelConst (j.scale j.card) c := funext hfun
    have h3 : (zt σ).val * σ • (zt τ).val =
        (zt (σ * τ)).val * ((zt (σ * τ))⁻¹ * (zt σ * levelRAction (j.scale j.card) σ (zt τ)) : levelR (j.scale j.card)).val := by
      change _ = (zt (σ * τ)).val * ((zt (σ * τ)).val⁻¹ * ((zt σ).val * σ • (zt τ).val))
      rw [mul_inv_cancel_left]
    rw [h3, h2]
  choose c hc hcdef using hdiag
  -- the norm of the lift
  set w : (K ≃ₐ[F] K) → Kˣ := fun σ => levelNorm (j.scale j.card) (zt σ).val with hw
  have hwc : IsLocallyConstant w := hztc.comp _
  have hw_coc : ∀ σ τ, w σ * Units.map (σ : K →* K) (w τ) = w (σ * τ) * c σ τ ^ D := by
    intro σ τ
    simp only [hw]
    rw [← levelNorm_smul, ← map_mul, hcdef, map_mul, levelNorm_levelConst, hcardk]
  have hw_pow : ∀ σ, w σ ^ (n * D) = 1 := by
    intro σ
    simp only [hw, levelNorm_apply]
    refine (Finset.prod_pow _ _ _).symm.trans (Finset.prod_eq_one fun x _ => ?_)
    rw [← hkord]
    exact (zt σ).property x
  -- `w^n` is a crossed homomorphism into `Kˣ`
  have hu : ∀ σ τ, w (σ * τ) ^ n = w σ ^ n * Units.map (σ : K →* K) (w τ ^ n) := by
    intro σ τ
    have h1 := congrArg (· ^ n) (hw_coc σ τ)
    simp only [mul_pow] at h1
    rw [← pow_mul, mul_comm D n, hc σ τ, mul_one] at h1
    rw [map_pow, ← h1]
  obtain ⟨β, hβ⟩ := exists_eq_of_crossedHom (fun σ => w σ ^ n) (hwc.comp fun a => a ^ n) hu
  obtain ⟨γ, hγ⟩ := hroot β
  set v : (K ≃ₐ[F] K) → Kˣ := fun σ => w σ * (Units.map (σ : K →* K) γ * γ⁻¹)⁻¹ with hv
  have hvc : IsLocallyConstant v :=
    hwc.comp₂ (isLocallyConstant_units_map γ) fun a b => a * (b * γ⁻¹)⁻¹
  have hv_pow : ∀ σ, v σ ^ n = 1 := by
    intro σ
    have h1 : v σ ^ n = w σ ^ n * ((Units.map (σ : K →* K) γ) ^ n * (γ ^ n)⁻¹)⁻¹ := by
      simp only [hv, mul_pow, inv_pow]
    rw [h1, ← map_pow (Units.map (σ : K →* K)) γ n, hγ, ← hβ σ, mul_inv_cancel]
  have hv_coc : ∀ σ τ, v σ * Units.map (σ : K →* K) (v τ) = v (σ * τ) * c σ τ ^ D := by
    intro σ τ
    have h1 := hw_coc σ τ
    simp only [hv]
    rw [map_mul, map_inv, map_mul, map_inv, ← units_map_mul]
    have h2 : w σ * (Units.map (σ : K →* K) γ * γ⁻¹)⁻¹ *
        (Units.map (σ : K →* K) (w τ) *
          (Units.map ((σ * τ : K ≃ₐ[F] K) : K →* K) γ * (Units.map (σ : K →* K) γ)⁻¹)⁻¹) =
        w σ * Units.map (σ : K →* K) (w τ) * (Units.map ((σ * τ : K ≃ₐ[F] K) : K →* K) γ * γ⁻¹)⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [h2, h1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  -- the lift to `R_j`
  have hmem : ∀ σ, transitionMaps h (zt σ).val * (levelConst j (v σ))⁻¹ ∈ levelR j := fun σ =>
    mul_mem (transitionMaps_mem_levelR h (zt σ).property)
      (inv_mem (levelDiagonal_le j (levelConst_mem_levelDiagonal (hv_pow σ))))
  have hpconst : ∀ a : Kˣ, transitionMaps h (levelConst (j.scale j.card) a) = levelConst j (a ^ D) := by
    intro a
    rw [transitionMaps_scale]
    rfl
  refine ⟨fun σ => ⟨_, hmem σ⟩, ?_, ?_, ?_⟩
  · exact (hztc.comp (transitionMaps h)).comp₂ hvc fun a b => a * (levelConst j b)⁻¹
  · intro σ τ
    change transitionMaps h (zt (σ * τ)).val * (levelConst j (v (σ * τ)))⁻¹ =
      transitionMaps h (zt σ).val * (levelConst j (v σ))⁻¹ *
        σ • (transitionMaps h (zt τ).val * (levelConst j (v τ))⁻¹)
    rw [smul_mul', smul_inv', smul_levelConst, ← transitionMaps_smul]
    refine comm_aux (c := levelConst j (c σ τ ^ D)) ?_ ?_
    · rw [← map_mul, hcdef, map_mul, hpconst]
    · rw [← map_mul, ← map_mul, hv_coc]
  · intro σ
    rw [← hzt_mk σ]
    change _ = (QuotientGroup.mk (transitionR h (zt σ)) : LevelU j)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨v σ, hv_pow σ, fun x => ?_⟩
    change ((transitionMaps h (zt σ).val * (levelConst j (v σ))⁻¹)⁻¹ *
      transitionMaps h (zt σ).val) x = v σ
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rfl

/-- **The Shapiro step.** Let `l ≤ j` be levels with the same order `n` and suppose that for
every `e ∈ Kˣ` fixed by `N_j`, the product `∏ τ(e)` over the cosets `τN_j ⊆ N_l` is the `n`-th
power of an element fixed by `N_l` (a norm from `E_j` to `E_l` is an `n`-th power in `E_l`).
Then the transition map sends every locally constant `1`-cocycle with values in
`R_{E_j/F}[n](K)` to a coboundary with values in `R_{E_l/F}[n](K)`. -/
theorem exists_transitionMaps_eq_coboundary {j l : Level F K} (h : l ≤ j)
    (hord : l.order = j.order)
    (hN : ∀ e : Kˣ, (∀ ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) e = e) →
      ∃ g₀ : Kˣ, (∀ ν ∈ (l.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) g₀ = g₀) ∧
        ∏ x ∈ fibre h 1, levelInv j e x = g₀ ^ (j.order : ℕ))
    (y : (K ≃ₐ[F] K) → LevelMaps j) (hy : ∀ σ, y σ ∈ levelR j) (hyc : IsLocallyConstant y)
    (hcoc : ∀ σ τ, y (σ * τ) = y σ * σ • y τ) :
    ∃ g ∈ levelR l, ∀ σ, transitionMaps h (y σ) = σ • g * g⁻¹ := by
  set n := (j.order : ℕ) with hn
  -- Hilbert 90 on `N_j` for `ν ↦ y(ν)(N_j)`
  obtain ⟨β, hβ⟩ := exists_eq_of_crossedHom_openSubgroup j.subgroup.toOpenSubgroup
    (fun ν => y ν 1) ((hyc.comp_continuous continuous_subtype_val).comp fun f => f 1)
    (fun ν μ => by
      change y ((ν : K ≃ₐ[F] K) * μ) 1 = _
      rw [hcoc]
      change y ν 1 * Units.map ((ν : K ≃ₐ[F] K) : K →* K) (y μ ((ν : K ≃ₐ[F] K)⁻¹ • 1)) = _
      rw [smul_one_quot_of_mem (inv_mem ν.2)])
  have hβ' : ∀ ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)),
      y ν 1 = Units.map (ν : K →* K) β * β⁻¹ := fun ν hν => hβ ⟨ν, hν⟩
  have he : ∀ ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)),
      Units.map (ν : K →* K) (β ^ n) = β ^ n := by
    intro ν hν
    have h1 : y ν 1 ^ n = 1 := hy ν 1
    rw [hβ' ν hν, mul_pow, inv_pow, mul_inv_eq_one] at h1
    rw [map_pow, h1]
  -- the cochain `b` with `y = db`
  set b : LevelMaps j := fun x => Units.map ((x.out : K ≃ₐ[F] K) : K →* K) β * (y x.out x)⁻¹
    with hbdef
  have hb : ∀ σ : K ≃ₐ[F] K, b (QuotientGroup.mk σ) =
      Units.map (σ : K →* K) β * (y σ (QuotientGroup.mk σ))⁻¹ := by
    intro σ
    obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (j.subgroup : Subgroup (K ≃ₐ[F] K)) σ
    change Units.map (((QuotientGroup.mk σ : j.Quot).out : K ≃ₐ[F] K) : K →* K) β *
      (y (QuotientGroup.mk σ : j.Quot).out (QuotientGroup.mk σ))⁻¹ = _
    rw [hν, hcoc]
    change Units.map ((σ * ν : K ≃ₐ[F] K) : K →* K) β *
      (y σ (QuotientGroup.mk σ) *
        Units.map (σ : K →* K) (y ν (σ⁻¹ • (QuotientGroup.mk σ : j.Quot))))⁻¹ = _
    rw [smul_quot_mk, inv_mul_cancel]
    change Units.map ((σ * ν : K ≃ₐ[F] K) : K →* K) β *
      (y σ (QuotientGroup.mk σ) * Units.map (σ : K →* K) (y ν 1))⁻¹ = _
    rw [hβ' ν ν.2, units_map_mul, map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hyb : ∀ τ, y τ = τ • b * b⁻¹ := by
    intro τ
    funext x
    induction x using QuotientGroup.induction_on with
    | H σ =>
      have hc := congrFun (hcoc τ (τ⁻¹ * σ)) (QuotientGroup.mk σ)
      rw [mul_inv_cancel_left] at hc
      change y σ (QuotientGroup.mk σ) = y τ (QuotientGroup.mk σ) *
        Units.map (τ : K →* K) (y (τ⁻¹ * σ) (τ⁻¹ • (QuotientGroup.mk σ : j.Quot))) at hc
      rw [smul_quot_mk] at hc
      change y τ (QuotientGroup.mk σ) =
        Units.map (τ : K →* K) (b (τ⁻¹ • (QuotientGroup.mk σ : j.Quot))) *
          (b (QuotientGroup.mk σ))⁻¹
      rw [smul_quot_mk, hb, hb, map_mul, map_inv, ← units_map_mul, mul_inv_cancel_left, hc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  have hbn : b ^ n = levelInv j (β ^ n) := by
    funext x
    induction x using QuotientGroup.induction_on with
    | H σ =>
      change b (QuotientGroup.mk σ) ^ n = _
      rw [hb, levelInv_apply_mk he, mul_pow, inv_pow, hy σ (QuotientGroup.mk σ), inv_one,
        mul_one, map_pow]
  obtain ⟨g₀, hg₀, hprod⟩ := hN (β ^ n) he
  have hι : ∀ σ : K ≃ₐ[F] K, σ • levelInv l g₀ = levelInv l g₀ := smul_levelInv hg₀
  have hexp : (j.order : ℕ) / (l.order : ℕ) = 1 := by rw [hord, Nat.div_self j.order.pos]
  have hP : transitionMaps h (b ^ n) = levelInv l g₀ ^ n := by
    rw [hbn]
    have hinv : ∀ σ : K ≃ₐ[F] K,
        σ • transitionMaps h (levelInv j (β ^ n)) = transitionMaps h (levelInv j (β ^ n)) :=
      fun σ => by rw [← transitionMaps_smul, smul_levelInv he]
    rw [eq_levelInv_of_smul_eq hinv, transitionMaps_apply]
    simp only [hexp, pow_one]
    rw [hprod]
    funext x
    exact map_pow _ _ _
  refine ⟨transitionMaps h b * (levelInv l g₀)⁻¹, fun a => ?_, fun σ => ?_⟩
  · have h1 : (transitionMaps h b * (levelInv l g₀)⁻¹) ^ n = 1 := by
      rw [mul_pow, ← map_pow, hP, inv_pow, mul_inv_cancel]
    rw [hord]
    exact congrFun h1 a
  · rw [hyb σ, map_mul, map_inv, transitionMaps_smul, smul_mul', smul_inv', hι σ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

end Coboundary

end Langlands.Endoscopy.Rigid
