import Langlands.Endoscopy.Rigid.TorusRigidCocycle
import Langlands.Endoscopy.Rigid.LevelSecondCohomology
import Langlands.Endoscopy.Rigid.LevelVanishing
import Langlands.Endoscopy.Rigid.ArchimedeanGalois

/-! # Level splittings attached to a fundamental cocycle

For a fundamental cocycle `c` at a level `j = (E/F, n)` let `y_c(σ)(b) = c(σ, σ⁻¹ b)`, a cochain
`Γ → Maps(Γ_{E/F}, Kˣ)` whose coboundary is the constant map `c(σ, τ)`. For a section datum of a
canonical extension `W`, this file constructs a locally constant level splitting `α` (a cochain
splitting the image of `ξ_s` modulo constant maps) with `α(σ)^n = y_c(σ)`, and shows that
`Ψ_λ(y_c(σ))` is the Tate–Nakayama cochain `(c ∪ λ)(σ)`. This is the step of the proof of
Kaletha, *Rigid inner forms of real and p-adic groups*, Theorem 4.8 (§4.6), that identifies the
class attached to `ȳ` for `Z = 1` with the Tate–Nakayama class. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy Transgression ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

section Generic

/-- For a locally constant `b` and locally constant orbit maps, `(σ, τ) ↦ σ • b(τ)` is locally
constant. -/
theorem isLocallyConstant_smul_prod {G M : Type*} [TopologicalSpace G] [SMul G M] {b : G → M}
    (hb : IsLocallyConstant b) (hM : ∀ m : M, IsLocallyConstant fun σ : G => σ • m) :
    IsLocallyConstant fun p : G × G => p.1 • b p.2 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨σ, τ⟩
  filter_upwards [((hM (b τ)).eventually_eq σ).prodMk_nhds (hb.eventually_eq τ)] with p hp
  rw [hp.2]
  exact hp.1

/-- The coboundary `σ b(τ) · b(στ)⁻¹ · b(σ)` of a locally constant `1`-cochain is a `2`-cocycle. -/
theorem TorusLevelSplitting.isTwoCocycle_coboundary {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] [MulDistribMulAction G A] {b : G → A}
    (hb : IsLocallyConstant b) (hA : ∀ a : A, IsLocallyConstant fun σ : G => σ • a) :
    IsTwoCocycle fun σ τ : G => σ • b τ * (b (σ * τ))⁻¹ * b σ := by
  refine ⟨((isLocallyConstant_smul_prod hb hA).mul
    (hb.comp_continuous continuous_mul).inv).mul (hb.comp_continuous continuous_fst),
    fun σ τ ρ => ?_⟩
  beta_reduce
  rw [smul_mul', smul_mul', smul_inv', smul_smul, ← mul_assoc σ τ ρ]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The quotient of two `2`-cocycles is a `2`-cocycle. -/
theorem isTwoCocycle_mul_inv {G A : Type*} [Group G] [TopologicalSpace G] [CommGroup A]
    [MulDistribMulAction G A] {x y : G → G → A} (hx : IsTwoCocycle x) (hy : IsTwoCocycle y) :
    IsTwoCocycle fun σ τ => x σ τ * (y σ τ)⁻¹ := by
  refine ⟨hx.1.mul hy.1.inv, fun σ τ ρ => ?_⟩
  have h : σ • (x τ ρ * (y τ ρ)⁻¹) * (x σ (τ * ρ) * (y σ (τ * ρ))⁻¹) =
      (σ • x τ ρ * x σ (τ * ρ)) * (σ • y τ ρ * y σ (τ * ρ))⁻¹ := by
    rw [smul_mul', smul_inv']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [h, hx.2, hy.2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Invariant

variable [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

/-- Invariants add under the product of cocycles. -/
theorem hasInvariant_mul (hinv : IsLocalInvariant F K inv)
    {f g : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q q' : RationalModIntegers}
    (hf : HasInvariant inv f q) (hg : HasInvariant inv g q') :
    HasInvariant inv (fun σ τ => f σ τ * g σ τ) (q + q') := by
  obtain ⟨z, hz, rfl⟩ := hf
  obtain ⟨z', hz', rfl⟩ := hg
  refine ⟨z + z', ?_, by rw [map_add, hinv.map_add]⟩
  change cochainOf (unitsModule F K) (cocycleι (unitsModule F K) 2 (z + z')) = _
  rw [map_add, cochainOf_add]
  change cocycleFunction (unitsModule F K) z + cocycleFunction (unitsModule F K) z' = _
  rw [hz, hz']
  rfl

/-- The invariant of the `k`-th power of a cocycle is `k` times its invariant. -/
theorem hasInvariant_pow (hinv : IsLocalInvariant F K inv)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q : RationalModIntegers}
    (hf : HasInvariant inv f q) (k : ℕ) :
    HasInvariant inv (fun σ τ => f σ τ ^ k) (k • q) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_smul]
    exact hasInvariant_one hinv
  | succ k ih =>
    have h := hasInvariant_mul hinv ih hf
    simp only [← pow_succ, ← succ_nsmul] at h
    exact h

end Invariant

section Section

variable [IsGalois F K] {W : UExtension F K}

/-- The section datum carries the canonical class: the characters `a · N_{E/F}` of the images of
`ξ_s` in the levels have the invariants `-a/n` required by `UExtension.IsCanonical`. -/
def UExtension.SectionDatum.HasCanonicalClass
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers) (D : W.SectionDatum) : Prop :=
  ∀ (i : Level F K) (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
    HasInvariant inv (fun σ τ => levelCharacter i a ha (levelProj i (D.ξ σ τ)))
      (-rationalClass ((a : ℚ) / (i.order : ℕ)))

/-- A canonical extension has a section datum carrying the canonical class. -/
theorem UExtension.IsCanonical.exists_sectionDatum
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hW : W.IsCanonical inv) :
    ∃ D : W.SectionDatum, D.HasCanonicalClass inv := by
  obtain ⟨s, ξ, hs, hproj, hξ, hcan⟩ := hW
  exact ⟨⟨s, ξ, hs, hproj, hξ⟩, hcan⟩

/-- The cocycle identity for `ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹`. -/
theorem UExtension.SectionDatum.ξ_cocycle (D : W.SectionDatum) (σ τ ρ : K ≃ₐ[F] K) :
    σ • D.ξ τ ρ * D.ξ σ (τ * ρ) = D.ξ σ τ * D.ξ (σ * τ) ρ := by
  apply W.injective_incl
  have h1 : W.incl (σ • D.ξ τ ρ) = D.s σ * W.incl (D.ξ τ ρ) * (D.s σ)⁻¹ := by
    rw [W.conj_incl, D.proj_s]
  rw [map_mul, map_mul, h1, D.incl_ξ, D.incl_ξ, D.incl_ξ, D.incl_ξ, mul_assoc σ τ ρ]
  group

/-- The image of `ξ_s` in `u_{E/F,n}` is locally constant. -/
theorem UExtension.SectionDatum.isLocallyConstant_levelProj_ξ (D : W.SectionDatum)
    (j : Level F K) :
    IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => levelProj j (D.ξ p.1 p.2) := by
  have hcont : Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => D.ξ p.1 p.2 := by
    rw [(isClosedEmbedding_incl W).isEmbedding.isInducing.continuous_iff]
    have h : (W.incl ∘ fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => D.ξ p.1 p.2) =
        fun p => D.s p.1 * D.s p.2 * (D.s (p.1 * p.2))⁻¹ := funext fun p => D.incl_ξ p.1 p.2
    rw [h]
    exact ((D.continuous_s.comp continuous_fst).mul (D.continuous_s.comp continuous_snd)).mul
      (D.continuous_s.comp continuous_mul).inv
  exact ((IsLocallyConstant.iff_continuous _).mpr (continuous_levelProj j)).comp_continuous hcont

/-- The image of `ξ_s` in `u_{E/F,n}` is a `2`-cocycle. -/
theorem UExtension.SectionDatum.isTwoCocycle_levelProj_ξ (D : W.SectionDatum) (j : Level F K) :
    IsTwoCocycle fun σ τ => levelProj j (D.ξ σ τ) := by
  refine ⟨D.isLocallyConstant_levelProj_ξ j, fun σ τ ρ => ?_⟩
  have h := congrArg (levelProj j) (D.ξ_cocycle σ τ ρ)
  rw [map_mul, map_mul] at h
  exact h

end Section

section Fundamental

variable [IsGalois F K]

/-- The orbit maps of the Galois action on `Maps(Γ_{E/F}, Kˣ)` are locally constant. -/
theorem isLocallyConstant_smul_levelMaps (j : Level F K) (f : LevelMaps j) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • f := by
  have hq : IsLocallyConstant fun σ : K ≃ₐ[F] K => (σ : j.Quot) :=
    (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ₀
  have h2 : ∀ x : j.Quot, ∀ᶠ σ : K ≃ₐ[F] K in nhds σ₀,
      Units.map (σ : K →* K) (f x) = Units.map (σ₀ : K →* K) (f x) :=
    fun x => (isLocallyConstant_units_map (f x)).eventually_eq σ₀
  filter_upwards [hq.eventually_eq σ₀, Filter.eventually_all.mpr h2] with σ hσ1 hσ2
  funext x
  change Units.map (σ : K →* K) (f (σ⁻¹ • x)) = Units.map (σ₀ : K →* K) (f (σ₀⁻¹ • x))
  have hx : σ⁻¹ • x = σ₀⁻¹ • x := by
    induction x using QuotientGroup.induction_on with
    | H ρ =>
      rw [smul_quot_mk, smul_quot_mk, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv]
      exact congrArg (fun t : j.Quot => t⁻¹ * (ρ : j.Quot)) hσ1
  rw [hx, hσ2]

/-- The cochain `y_c(σ)(b) = c(σ, σ⁻¹ b)` of a `2`-cochain `c` of `Γ_{E/F}`. -/
def fundamentalMaps (j : Level F K) (c : j.Quot → j.Quot → Kˣ) (σ : K ≃ₐ[F] K) : LevelMaps j :=
  fun b => c (σ : j.Quot) ((σ : j.Quot)⁻¹ * b)

omit [IsGalois F K] in
theorem fundamentalMaps_apply (j : Level F K) (c : j.Quot → j.Quot → Kˣ) (σ : K ≃ₐ[F] K)
    (b : j.Quot) : fundamentalMaps j c σ b = c (σ : j.Quot) ((σ : j.Quot)⁻¹ * b) := rfl

omit [IsGalois F K] in
theorem isLocallyConstant_fundamentalMaps (j : Level F K) (c : j.Quot → j.Quot → Kˣ) :
    IsLocallyConstant (fundamentalMaps j c) :=
  (IsLocallyConstant.of_discrete fun q : j.Quot => (fun b => c q (q⁻¹ * b) : LevelMaps j)).comp_continuous
    QuotientGroup.continuous_mk

omit [IsGalois F K] in
/-- The coboundary of `y_c` is the constant map `c(σ, τ)`, by the cocycle identity of `c`. -/
theorem fundamentalMaps_coboundary (j : Level F K) {c : j.Quot → j.Quot → Kˣ}
    (hc : IsTwoCocycle fun σ τ : K ≃ₐ[F] K => c σ τ) (σ τ : K ≃ₐ[F] K) :
    σ • fundamentalMaps j c τ * (fundamentalMaps j c (σ * τ))⁻¹ * fundamentalMaps j c σ =
      levelConst j (c σ τ) := by
  funext b
  induction b using QuotientGroup.induction_on with
  | H ρ =>
    have h := hc.2 σ τ ((σ * τ)⁻¹ * ρ)
    have e1 : τ * ((σ * τ)⁻¹ * ρ) = σ⁻¹ * ρ := by group
    have e2 : τ⁻¹ * (σ⁻¹ * ρ) = (σ * τ)⁻¹ * ρ := by group
    rw [e1] at h
    change Units.map (σ : K →* K) (c (τ : j.Quot) ((τ : j.Quot)⁻¹ * (σ⁻¹ • (ρ : j.Quot)))) *
      (c ((σ * τ : K ≃ₐ[F] K) : j.Quot) (((σ * τ : K ≃ₐ[F] K) : j.Quot)⁻¹ * (ρ : j.Quot)))⁻¹ *
      c (σ : j.Quot) ((σ : j.Quot)⁻¹ * (ρ : j.Quot)) = c σ τ
    rw [smul_quot_mk]
    simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    rw [e2]
    change σ • c (τ : j.Quot) (((σ * τ)⁻¹ * ρ : K ≃ₐ[F] K) : j.Quot) * _ * _ = _
    rw [mul_right_comm, h, mul_inv_cancel_right]

/-- For a level acting trivially on `Y`, `Ψ_λ(y_c(σ))` is the Tate–Nakayama cochain
`(c ∪ λ)(σ) = ∏_a (σ a λ)(c(σ, a))`. -/
theorem levelEval_fundamentalMaps {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : Level F K}
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    (c : j.Quot → j.Quot → Kˣ) (lam : Ylat F K S) (σ : K ≃ₐ[F] K) :
    levelEval j lam (fundamentalMaps j c σ) = tateNakayamaCochain j c lam σ := by
  rw [levelEval_apply, tateNakayamaCochain]
  refine (Fintype.prod_equiv (Equiv.mulLeft (σ : j.Quot)) _ _ fun a => ?_).symm
  change _ = cocharacterEval (LocalDuality.torusAction F K S (Quotient.out ((σ : j.Quot) * a)) lam)
    (c σ ((σ : j.Quot)⁻¹ * ((σ : j.Quot) * a)))
  rw [inv_mul_cancel_left]
  have ha : (σ : j.Quot) * a = QuotientGroup.mk (σ * Quotient.out a) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (j.subgroup : Subgroup (K ≃ₐ[F] K))
    (σ * Quotient.out a)
  rw [ha, hν, map_mul (LocalDuality.torusAction F K S) (σ * Quotient.out a) (ν : K ≃ₐ[F] K),
    Module.End.mul_apply, hY ν ν.2]

omit [IsGalois F K] in
/-- The class in `u_{E/F,n}` of a defect `σ α₀(τ) · α₀(στ)⁻¹ · α₀(σ) · r(σ, τ)⁻¹` with values in
`R_{E/F}[n]` is a `2`-cocycle when `r` is a `2`-cocycle modulo `μ_n`. -/
theorem levelU_defect_cocycle {j : Level F K} {a0 : (K ≃ₐ[F] K) → LevelMaps j}
    {r : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {e0 : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → levelR j}
    (he : ∀ σ τ, (e0 σ τ).val = σ • a0 τ * (a0 (σ * τ))⁻¹ * a0 σ * (levelConst j (r σ τ))⁻¹)
    (hr : ∀ σ τ ρ : K ≃ₐ[F] K, (Units.map (σ : K →* K) (r τ ρ) * r σ (τ * ρ) *
      (r σ τ * r (σ * τ) ρ)⁻¹) ^ (j.order : ℕ) = 1)
    (σ τ ρ : K ≃ₐ[F] K) :
    σ • (QuotientGroup.mk (e0 τ ρ) : LevelU j) * QuotientGroup.mk (e0 σ (τ * ρ)) =
      QuotientGroup.mk (e0 σ τ) * QuotientGroup.mk (e0 (σ * τ) ρ) := by
  change (QuotientGroup.mk (levelRAction j σ (e0 τ ρ)) : LevelU j) * _ = _
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine ⟨_, hr σ τ ρ, fun x => ?_⟩
  have key : (((levelRAction j σ (e0 τ ρ) * e0 σ (τ * ρ))⁻¹ * (e0 σ τ * e0 (σ * τ) ρ) :
      levelR j) : LevelMaps j) = levelConst j (Units.map (σ : K →* K) (r τ ρ) * r σ (τ * ρ) *
        (r σ τ * r (σ * τ) ρ)⁻¹) := by
    change (σ • (e0 τ ρ).val * (e0 σ (τ * ρ)).val)⁻¹ * ((e0 σ τ).val * (e0 (σ * τ) ρ).val) = _
    rw [he, he, he, he, smul_mul', smul_mul', smul_mul', smul_inv', smul_inv', smul_smul,
      smul_levelConst, ← mul_assoc σ τ ρ]
    simp only [map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  exact congrFun key x

end Fundamental

section Splitting

variable [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

/-- The characters `a · N_{E/F}` of `x · [ε]⁻¹` have invariant `0`, where `ε` is the defect of
pointwise `n`-th roots `α₀` of `y_c` and `x` has the canonical invariants `-a/n`. The character of
`[ε]` is `∂(N α₀)^a · c^{-a[E:F]/n}`. -/
theorem hasInvariant_levelCharacter_obstruction (hinv : IsLocalInvariant F K inv)
    {j : Level F K} {a0 : (K ≃ₐ[F] K) → LevelMaps j} (ha0 : IsLocallyConstant a0)
    {r c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {e0 : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → levelR j}
    (he : ∀ σ τ, (e0 σ τ).val = σ • a0 τ * (a0 (σ * τ))⁻¹ * a0 σ * (levelConst j (r σ τ))⁻¹)
    (hrc : ∀ σ τ, r σ τ ^ (j.order : ℕ) = c σ τ)
    (hc : HasInvariant inv c
      (rationalClass (1 / ((j.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ))))
    {x : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU j} (a : ℕ)
    (ha : (j.order : ℕ) ∣ a * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hx : HasInvariant inv (fun σ τ => levelCharacter j a ha (x σ τ))
      (-rationalClass ((a : ℚ) / (j.order : ℕ)))) :
    HasInvariant inv
      (fun σ τ => levelCharacter j a ha (x σ τ * (QuotientGroup.mk (e0 σ τ))⁻¹)) 0 := by
  obtain ⟨k, hk⟩ := id ha
  obtain ⟨b, hbdef⟩ : ∃ b : (K ≃ₐ[F] K) → Kˣ, ∀ σ, b σ = (levelNorm j (a0 σ) ^ a)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hb : IsLocallyConstant b := by
    rw [show b = fun σ => (levelNorm j (a0 σ) ^ a)⁻¹ from funext hbdef]
    exact ha0.comp fun f => (levelNorm j f ^ a)⁻¹
  have hB : HasInvariant inv (fun σ τ => σ • b τ * (b (σ * τ))⁻¹ * b σ) 0 :=
    hasInvariant_zero_of_isTwoCoboundary hinv
      (TorusLevelSplitting.isTwoCocycle_coboundary hb fun e => isLocallyConstant_units_map e)
      ⟨b, hb, fun σ τ => rfl⟩
  have hsum := hasInvariant_mul hinv (hasInvariant_mul hinv hx hB) (hasInvariant_pow hinv hc k)
  have hn : ((j.order : ℕ) : ℚ) ≠ 0 := by exact_mod_cast j.order.ne_zero
  have hi : (((j.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℕ) : ℚ) ≠ 0 := by
    have : (j.subgroup : Subgroup (K ≃ₐ[F] K)).index ≠ 0 := Nat.card_pos.ne'
    exact_mod_cast this
  have hval : -rationalClass ((a : ℚ) / (j.order : ℕ)) + 0 +
      k • rationalClass (1 / ((j.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ)) = 0 := by
    rw [add_zero, ← map_nsmul, nsmul_eq_mul, mul_one_div, neg_add_eq_zero]
    congr 1
    rw [div_eq_div_iff hn hi]
    exact_mod_cast hk.trans (Nat.mul_comm _ _)
  rw [hval] at hsum
  refine (congrArg (fun f => HasInvariant inv f 0) (funext fun σ => funext fun τ => ?_)).mpr hsum
  have hcr : (r σ τ ^ Nat.card j.Quot) ^ a = c σ τ ^ k := by
    rw [← pow_mul, mul_comm, show a * Nat.card j.Quot = (j.order : ℕ) * k from hk, pow_mul,
      hrc]
  change levelCharacter j a ha (x σ τ * (QuotientGroup.mk (e0 σ τ))⁻¹) =
    levelCharacter j a ha (x σ τ) * (Units.map (σ : K →* K) (b τ) * (b (σ * τ))⁻¹ * b σ) *
      c σ τ ^ k
  have hL : levelCharacter j a ha (QuotientGroup.mk (e0 σ τ)) =
      (levelNorm j (e0 σ τ).val) ^ a := by
    change ∏ y : j.Quot, (e0 σ τ).val y ^ a = (∏ y : j.Quot, (e0 σ τ).val y) ^ a
    exact Finset.prod_pow _ _ _
  rw [map_mul, map_inv, hL, he, map_mul (levelNorm j), map_mul (levelNorm j),
    map_mul (levelNorm j), map_inv (levelNorm j), map_inv (levelNorm j), levelNorm_smul,
    levelNorm_levelConst, hbdef, hbdef, hbdef, map_inv, map_pow, ← hcr]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, mul_pow, inv_pow]
  abel

/-- **Level splittings with `α^n = y_c`.** Let `D` be a section datum carrying the canonical
class, `j = (E/F, n)` a level and `c` a `2`-cocycle of `Γ_{E/F}` of invariant `1/[E : F]`. Then
there is a locally constant level splitting `α` at `j` with `α(σ)^n = y_c(σ)` for all `σ`.

The proof takes pointwise `n`-th roots `α₀` of `y_c` and `r` of `c`; the defect
`ε = ∂α₀ · r⁻¹` has values in `R_{E/F}[n]`, and the class of `ξ_s · [ε]⁻¹` in `H²(Γ, u_{E/F,n})`
vanishes by `levelSecondCohomology`, since all its pairings are `-a/n + a/n = 0`. A splitting
`ḡ` of it, lifted to `R_{E/F}[n]`, gives `α = α₀ · g`. -/
theorem exists_isLevelSplitting_pow_eq (hinv : IsLocalInvariant F K inv) {W : UExtension F K}
    (D : W.SectionDatum) (hD : D.HasCanonicalClass inv) (j : Level F K)
    {c : j.Quot → j.Quot → Kˣ} (hc : IsTwoCocycle fun σ τ : K ≃ₐ[F] K => c σ τ)
    (hcinv : HasInvariant inv (fun σ τ => c σ τ)
      (rationalClass (1 / ((j.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ)))) :
    ∃ α : (K ≃ₐ[F] K) → LevelMaps j, IsLocallyConstant α ∧ D.IsLevelSplitting j α ∧
      ∀ σ, α σ ^ (j.order : ℕ) = fundamentalMaps j c σ := by
  have : CharZero F := charZero_of_isLocalInvariant hinv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨root, hroot⟩ : ∃ root : Kˣ → Kˣ, ∀ x, root x ^ (j.order : ℕ) = x :=
    ⟨fun x => (exists_pow_eq_of_isSepClosed j.order x).choose,
      fun x => (exists_pow_eq_of_isSepClosed j.order x).choose_spec⟩
  obtain ⟨a0, ha0⟩ : ∃ a0 : (K ≃ₐ[F] K) → LevelMaps j,
      ∀ σ, a0 σ = fun b => root (fundamentalMaps j c σ b) := ⟨_, fun _ => rfl⟩
  have ha0lc : IsLocallyConstant a0 := by
    rw [show a0 = fun σ => fun b => root (fundamentalMaps j c σ b) from funext ha0]
    exact (isLocallyConstant_fundamentalMaps j c).comp fun f b => root (f b)
  have ha0pow : ∀ σ, a0 σ ^ (j.order : ℕ) = fundamentalMaps j c σ := fun σ => by
    rw [ha0]
    funext b
    exact hroot _
  obtain ⟨r, hr⟩ : ∃ r : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ, ∀ σ τ, r σ τ = root (c σ τ) :=
    ⟨_, fun _ _ => rfl⟩
  have hrc : ∀ σ τ : K ≃ₐ[F] K, r σ τ ^ (j.order : ℕ) = c σ τ := fun σ τ => by
    rw [hr]
    exact hroot _
  have hmem : ∀ σ τ, σ • a0 τ * (a0 (σ * τ))⁻¹ * a0 σ * (levelConst j (r σ τ))⁻¹ ∈ levelR j := by
    intro σ τ x
    have h : (σ • a0 τ * (a0 (σ * τ))⁻¹ * a0 σ * (levelConst j (r σ τ))⁻¹) ^ (j.order : ℕ) =
        1 := by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, ← smul_pow', ha0pow, ha0pow, ha0pow,
        ← map_pow, hrc, fundamentalMaps_coboundary j hc, mul_inv_cancel]
    exact congrFun h x
  obtain ⟨e0, he0⟩ : ∃ e0 : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → levelR j, ∀ σ τ,
      (e0 σ τ).val = σ • a0 τ * (a0 (σ * τ))⁻¹ * a0 σ * (levelConst j (r σ τ))⁻¹ :=
    ⟨fun σ τ => ⟨_, hmem σ τ⟩, fun _ _ => rfl⟩
  have hr' : ∀ σ τ ρ : K ≃ₐ[F] K, (Units.map (σ : K →* K) (r τ ρ) * r σ (τ * ρ) *
      (r σ τ * r (σ * τ) ρ)⁻¹) ^ (j.order : ℕ) = 1 := by
    intro σ τ ρ
    simp only [mul_pow, inv_pow, ← map_pow, hrc]
    have h : Units.map (σ : K →* K) (c (τ : j.Quot) (ρ : j.Quot)) *
        c (σ : j.Quot) ((τ * ρ : K ≃ₐ[F] K) : j.Quot) =
        c (σ : j.Quot) (τ : j.Quot) * c ((σ * τ : K ≃ₐ[F] K) : j.Quot) (ρ : j.Quot) :=
      hc.2 σ τ ρ
    rw [h, mul_inv_cancel]
  have he0lc : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) =>
      (QuotientGroup.mk (e0 p.1 p.2) : LevelU j) := by
    have hrlc : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => r p.1 p.2 := by
      rw [show (fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => r p.1 p.2) =
        fun p => root (c p.1 p.2) from funext fun p => hr p.1 p.2]
      exact hc.1.comp root
    have hval : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => (e0 p.1 p.2).val := by
      rw [show (fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => (e0 p.1 p.2).val) = fun p =>
        p.1 • a0 p.2 * (a0 (p.1 * p.2))⁻¹ * a0 p.1 * (levelConst j (r p.1 p.2))⁻¹ from
        funext fun p => he0 p.1 p.2]
      exact (((isLocallyConstant_smul_prod ha0lc (isLocallyConstant_smul_levelMaps j)).mul
        (ha0lc.comp_continuous continuous_mul).inv).mul
        (ha0lc.comp_continuous continuous_fst)).mul (hrlc.comp (levelConst j)).inv
    exact (IsLocallyConstant.desc _ Subtype.val hval Subtype.val_injective).comp
      QuotientGroup.mk
  have hζ : IsTwoCocycle fun σ τ =>
      levelProj j (D.ξ σ τ) * (QuotientGroup.mk (e0 σ τ) : LevelU j)⁻¹ :=
    isTwoCocycle_mul_inv (D.isTwoCocycle_levelProj_ξ j) ⟨he0lc, levelU_defect_cocycle he0 hr'⟩
  have hinvζ : ∀ (a : ℕ) (ha : (j.order : ℕ) ∣ a * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter j a ha
        (levelProj j (D.ξ σ τ) * (QuotientGroup.mk (e0 σ τ) : LevelU j)⁻¹)) 0 :=
    fun a ha => hasInvariant_levelCharacter_obstruction hinv ha0lc he0
      (c := fun σ τ => c σ τ) hrc hcinv a ha (hD j a ha)
  obtain ⟨gbar, hgbarlc, hgbar⟩ := ((levelSecondCohomology F K inv hinv j).1 _ hζ).mpr hinvζ
  obtain ⟨g, hg, hglc⟩ : ∃ g : (K ≃ₐ[F] K) → levelR j,
      (∀ σ, (QuotientGroup.mk (g σ) : LevelU j) = gbar σ) ∧
        IsLocallyConstant fun σ => (g σ).val :=
    ⟨fun σ => (gbar σ).out, fun σ => QuotientGroup.out_eq' _,
      hgbarlc.comp fun q : LevelU j => (Quotient.out q : levelR j).val⟩
  refine ⟨fun σ => a0 σ * (g σ).val, ha0lc.mul hglc, fun σ τ => ?_, fun σ => ?_⟩
  · refine ⟨e0 σ τ * levelRAction j σ (g τ) * (g (σ * τ))⁻¹ * g σ, r σ τ, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change (QuotientGroup.mk (e0 σ τ) : LevelU j) * σ • (QuotientGroup.mk (g τ) : LevelU j) *
        (QuotientGroup.mk (g (σ * τ)) : LevelU j)⁻¹ * QuotientGroup.mk (g σ) = _
      rw [hg, hg, hg, mul_assoc, mul_assoc, ← mul_assoc (σ • gbar τ), ← hgbar σ τ, mul_comm,
        inv_mul_cancel_right]
    · change σ • (a0 τ * (g τ).val) * (a0 (σ * τ) * (g (σ * τ)).val)⁻¹ * (a0 σ * (g σ).val) =
        ((e0 σ τ).val * σ • (g τ).val * ((g (σ * τ)).val)⁻¹ * (g σ).val) *
          levelConst j (r σ τ)
      rw [he0, smul_mul']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  · change (a0 σ * (g σ).val) ^ (j.order : ℕ) = _
    have h1 : (g σ).val ^ (j.order : ℕ) = 1 := funext fun x => (g σ).property x
    rw [mul_pow, ha0pow, h1, mul_one]

/-- `exists_isLevelSplitting_pow_eq` for a fundamental cocycle. -/
theorem exists_isLevelSplitting_of_isFundamentalCocycle (hinv : IsLocalInvariant F K inv)
    {W : UExtension F K} (D : W.SectionDatum) (hD : D.HasCanonicalClass inv) (j : Level F K)
    {c : j.Quot → j.Quot → Kˣ} (hc : IsFundamentalCocycle inv j c) :
    ∃ α : (K ≃ₐ[F] K) → LevelMaps j, IsLocallyConstant α ∧ D.IsLevelSplitting j α ∧
      ∀ σ, α σ ^ (j.order : ℕ) = fundamentalMaps j c σ :=
  exists_isLevelSplitting_pow_eq hinv D hD j hc.2.1 hc.2.2

end Splitting

end Langlands.Endoscopy.Rigid
