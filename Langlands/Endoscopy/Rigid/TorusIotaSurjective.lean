import Langlands.Endoscopy.Rigid.TorusIotaInjective
import Langlands.Endoscopy.Rigid.TorusTateNakayama.DegreeZero
import Langlands.Endoscopy.Rigid.LevelDeltaExt
import Langlands.Endoscopy.Rigid.CorrespondsUnique

/-! # Surjectivity of `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit Transgression ProfiniteCohomology GaloisCohomology
  ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Descent

variable [IsGalois F K] {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- For `∑_{b ∈ Γ_{E/F}} b λ = n ν` the evaluation `Ψ_λ` kills the diagonal `μ_n`, where it is
`(n ν)(c) = ν(c^n) = 1`; so it descends to `u_{E/F,n}(K)`. -/
def levelEvalUOfNorm (i : Level F K) (lam nu : Ylat F K S)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu) :
    LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K) :=
  QuotientGroup.lift _ (levelEvalR i lam) (by
    intro f hf
    obtain ⟨c, hc1, hc⟩ := Subgroup.mem_subgroupOf.mp hf
    apply MonoidHom.mem_ker.mpr
    change levelEval i lam f.val = 1
    have hf' : f.val = (fun _ => c : LevelMaps i) := funext hc
    rw [hf', levelEval_const, hsum, natCast_zsmul]
    exact cocharacterEval_eq_one_of_pow nu hc1)

theorem levelEvalUOfNorm_mk (i : Level F K) (lam nu : Ylat F K S)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu) (f : levelR i) :
    levelEvalUOfNorm i lam nu hsum (QuotientGroup.mk f) = levelEval i lam f.val := rfl

open Classical in
/-- On `δ_e(x)` the descended evaluation is `λ(x)`. -/
theorem levelEvalUOfNorm_levelDelta {i : Level F K} {lam nu : Ylat F K S}
    (hlam : IsLevelFixed i lam)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) :
    levelEvalUOfNorm i lam nu hsum (levelDelta i x hx) = cocharacterEval lam x :=
  levelEval_single hlam x

theorem smul_levelEvalUOfNorm {i : Level F K} {lam nu : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu) (σ : K ≃ₐ[F] K) (x : LevelU i) :
    σ • levelEvalUOfNorm i lam nu hsum x = levelEvalUOfNorm i lam nu hsum (σ • x) := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [levelEvalUOfNorm_mk, smul_levelEval hlam]
    change levelEval i lam (σ • f.val) =
      levelEvalUOfNorm i lam nu hsum (QuotientGroup.mk (levelRAction i σ f))
    rw [levelEvalUOfNorm_mk]
    rfl

/-- A Galois-equivariant homomorphism `ψ : u_{E/F,n}(K) → S(K)` with `ψ(δ_e(x)) = λ(x)` on
`μ_n` is the descended evaluation `Ψ_λ`. -/
theorem eq_levelEvalUOfNorm [CharZero F] [IsSepClosure F K] {i : Level F K}
    (ψ : LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K))
    (hψ : ∀ (σ : K ≃ₐ[F] K) (u : U F K), ψ (levelProj i (σ • u)) = σ • ψ (levelProj i u))
    {lam nu : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu)
    (hδ : ∀ (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1), ψ (levelDelta i x hx) = cocharacterEval lam x) :
    ψ = levelEvalUOfNorm i lam nu hsum :=
  levelDelta_ext i ψ _ hψ (fun σ _ => (smul_levelEvalUOfNorm hlam hsum σ _).symm)
    fun x hx => (hδ x hx).trans (levelEvalUOfNorm_levelDelta hlam hsum x hx).symm

/-- For `λ` fixed by `Gal(K/E)`, the norm `∑_{b ∈ Γ_{E/F}} b λ` is fixed by `Γ`. -/
theorem sum_torusAction_smul_out {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (σ : K ≃ₐ[F] K) :
    ∑ b : i.Quot, LocalDuality.torusAction F K S σ
        (LocalDuality.torusAction F K S (Quotient.out b) lam) =
      ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam :=
  Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun b => by
    rw [MulAction.toPerm_apply, torusAction_out_smul hlam]

/-- For `∑_{b ∈ Γ_{E/F}} b λ = 0`, the multiple `[E : F] λ = -∑_b (b λ - λ)` lies in `I Y`. -/
theorem card_smul_mem_span {i : Level F K} {lam : Ylat F K S} (hsum : IsLevelNormZero i lam) :
    Nat.card i.Quot • lam ∈ Submodule.span ℤ {x : Ylat F K S | ∃ (τ : K ≃ₐ[F] K)
      (v : Ylat F K S), x = LocalDuality.torusAction F K S τ v - v} := by
  have hsum0 : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam = 0 := hsum
  have h : Nat.card i.Quot • lam =
      -∑ b : i.Quot, (LocalDuality.torusAction F K S (Quotient.out b) lam - lam) := by
    rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card, zero_sub, neg_neg]
  rw [h]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨_, _, rfl⟩)

end Descent

section Torsion

variable {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}

/-- If `k ȳ = q(m)` with `k ≠ 0` and `m ∈ I Y`, the class of `ȳ` in `Ȳ_+` is torsion. -/
theorem ybarPlus_mk_mem_torsion_of_smul_mem {q : S ⟶ Sbar} {ybar : Ylat F K Sbar} {k : ℤ} (hk : k ≠ 0)
    {m : Ylat F K S} (hm : m ∈ Submodule.span ℤ {x : Ylat F K S | ∃ (τ : K ≃ₐ[F] K)
      (v : Ylat F K S), x = LocalDuality.torusAction F K S τ v - v})
    (hq : latticeMap q m = k • ybar) :
    YbarPlus.mk q ybar ∈ Submodule.torsion ℤ (YbarPlus (K := K) q) := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
  show k • (Submodule.Quotient.mk ybar : YbarPlus (K := K) q) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hq, augmentationImage_eq_map]
  exact ⟨m, hm, rfl⟩

/-- The image `q(λ)` of an element `λ` with torsion class in `Y_Γ` has torsion class in
`Ȳ_+`. -/
theorem ybarPlus_mk_latticeMap_mem_torsion {q : S ⟶ Sbar} {lam : Ylat F K S}
    (h : Representation.Coinvariants.mk (LocalDuality.torusAction F K S) lam ∈
      Submodule.torsion ℤ (Representation.Coinvariants (LocalDuality.torusAction F K S))) :
    YbarPlus.mk q (latticeMap q lam) ∈ Submodule.torsion ℤ (YbarPlus (K := K) q) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h
  have ha' : Representation.Coinvariants.mk (LocalDuality.torusAction F K S)
      ((a : ℤ) • lam) = 0 := by
    rw [map_zsmul]
    exact ha
  exact ybarPlus_mk_mem_torsion_of_smul_mem (nonZeroDivisors.coe_ne_zero a)
    (mem_span_of_coinvariants_mk_eq_zero ha') (map_zsmul _ _ _)

end Torsion

section Restriction

variable [IsGalois F K] {W : UExtension F K} (D : W.SectionDatum)

/-- The restriction of a rigid cocycle `z` splits `ξ_s`: `z(ξ_s(σ, τ)) = σ z(s τ) ·
z(s(στ))⁻¹ · z(s σ)` (the easy half of Kaletha's Lemma 3.3). -/
theorem restrictCocycle_ξ {G : Type*} [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G]
    {Z : Subgroup G} (z : RigidCocycle W G Z) (σ τ : K ≃ₐ[F] K) :
    restrictCocycle W z (D.ξ σ τ) =
      σ • z.val.val (D.s τ) * (z.val.val (D.s (σ * τ)))⁻¹ * z.val.val (D.s σ) := by
  rw [restrictCocycle_apply]
  have h1 : W.incl (D.ξ σ τ) * D.s (σ * τ) = D.s σ * D.s τ := by
    rw [D.incl_ξ, inv_mul_cancel_right]
  have h2 := congrArg z.val.val h1
  rw [z.val.property, z.val.property, W.smul_def, W.smul_def, W.proj_incl, one_smul,
    D.proj_s] at h2
  rw [mul_right_comm, eq_mul_inv_iff_mul_eq, h2, mul_comm]

/-- **The obstruction of an equivariant homomorphism.** Let `α` be a level splitting at
`(E/F, n)` with `α^n = y_c` for a `2`-cocycle `c`, and `∑_b b λ = n ν`. Then on `ξ_s` the
descended evaluation `Ψ_λ` is the coboundary of `Ψ_λ ∘ α` times `ν(c)⁻¹`. -/
theorem levelEvalUOfNorm_levelProj_ξ {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : Level F K} {lam nu : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : ∑ b : i.Quot, LocalDuality.torusAction F K S (Quotient.out b) lam =
      (i.order : ℤ) • nu)
    {c : i.Quot → i.Quot → Kˣ} (hc : IsTwoCocycle fun σ τ : K ≃ₐ[F] K => c σ τ)
    {α : (K ≃ₐ[F] K) → LevelMaps i} (hα : D.IsLevelSplitting i α)
    (hpow : ∀ σ, α σ ^ (i.order : ℕ) = fundamentalMaps i c σ) (σ τ : K ≃ₐ[F] K) :
    levelEvalUOfNorm i lam nu hsum (levelProj i (D.ξ σ τ)) =
      σ • levelEval i lam (α τ) * (levelEval i lam (α (σ * τ)))⁻¹ * levelEval i lam (α σ) *
        (cocharacterEval nu (c σ τ))⁻¹ := by
  obtain ⟨f, c', hf, he⟩ := hα σ τ
  have hc' : c' ^ (i.order : ℕ) = c σ τ := by
    have h1 : (σ • α τ * (α (σ * τ))⁻¹ * α σ) ^ (i.order : ℕ) =
        (f.val * levelConstMap i c') ^ (i.order : ℕ) := by rw [he]
    have h2 : f.val ^ (i.order : ℕ) = 1 := funext fun x => f.property x
    simp only [mul_pow, inv_pow, ← smul_pow', hpow] at h1
    rw [fundamentalMaps_coboundary i hc σ τ, h2, one_mul] at h1
    exact (congrFun h1 1).symm
  rw [← hf, levelEvalUOfNorm_mk]
  have hfv : f.val = σ • α τ * (α (σ * τ))⁻¹ * α σ * (levelConstMap i c')⁻¹ := by
    rw [he, mul_inv_cancel_right]
  have hconst : levelEval i lam (levelConstMap i c') = cocharacterEval nu (c σ τ) := by
    rw [show levelConstMap i c' = (fun _ => c' : LevelMaps i) from rfl, levelEval_const, hsum,
      natCast_zsmul, cocharacterEval_nsmul, ← cocharacterEval_pow, hc']
  rw [hfv, map_mul, map_inv, hconst, map_mul, map_mul, map_inv, ← smul_levelEval hlam]

end Restriction

section Surjective

variable [IsSepClosure F K] [CharZero F] {W : UExtension F K} (D : W.SectionDatum)

/-- **`ι` is surjective.** Let `h` be a class with representative `z`. Its restriction `φ` to
`u` factors through a level `(E/F, n)` fixing `Y` and `Ȳ`, as `ψ` with `ψ(δ_e(x)) = λ(x)` and
`∑_b b λ = n ν` (hypothesis `hA`); since `φ` has values in `Z = ker q`, `q(λ) = n ȳ`
(hypothesis `hB`). The class of `φ(ξ_s)` vanishes, and comparing with the obstruction of a
level splitting shows that `(σ, τ) ↦ ν(c(σ, τ))` is a coboundary for a fundamental cocycle `c`,
so `ν = N y'` by the degree-zero Tate–Nakayama lemma. Then `λ' = λ - n y'` has norm zero and
`ȳ' = ȳ - q y'` gives `y₁ ∈ Ȳ_{+,tor}` with `ι(y₁)|_u = φ`, so `h ι(y₁)⁻¹` is inflated from
`H¹(Γ, S)`, hence equal to `ι(y₂)` for some `y₂` by Tate–Nakayama, and `h = ι(y₁ + y₂)`. -/
theorem iotaMap_surjective
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hD : D.HasCanonicalClass inv)
    {X : TorusObject F} (hX : X.IsValid K)
    (hA : ∀ (i : Level F K) (ψ : LevelU i →* affinePoints X.S.toGrp (CommAlgCat.of F K)),
      (∀ (σ : K ≃ₐ[F] K) (u : U F K), ψ (levelProj i (σ • u)) = σ • ψ (levelProj i u)) →
      ∃ lam nu : Ylat F K X.S, (∀ (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1),
        ψ (levelDelta i x hx) = cocharacterEval lam x) ∧
        ∑ τ : i.Quot, LocalDuality.torusAction F K X.S (Quotient.out τ) lam = (i.order : ℤ) • nu)
    (hB : ∀ (n : ℕ+) (lam : Ylat F K X.Sbar),
      (∀ x : Kˣ, x ^ (n : ℕ) = 1 → cocharacterEval lam x = 1) →
        ∃ m : Ylat F K X.Sbar, lam = (n : ℤ) • m) :
    Function.Surjective (iotaMap D hspl X hX) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have := finite_pointSubgroup X hX
  have hZ : pointSubgroup K X.z ≤ Subgroup.center (affinePoints X.S.toGrp (CommAlgCat.of F K)) :=
    fun g _ => Subgroup.mem_center_iff.mpr fun h => mul_comm h g
  have hZσ := smul_mem_pointSubgroup (K := K) X.z
  obtain ⟨dTN, hdTN⟩ := exists_isTateNakayamaMap hinv X.S hX.isTorus
  intro h
  obtain ⟨zc, rfl⟩ : ∃ zc, RigidH1.mk W zc = h := Quotient.exists_rep h
  -- a level fixing `Y` and `Ȳ` through which the restriction factors
  obtain ⟨i₀, ψ₀, hψ₀⟩ := isAlgebraicHom_restrictCocycle W zc
  obtain ⟨N₁, hN₁⟩ := exists_openNormalSubgroup_fixing (K := K) X.S hX.isTorus
  obtain ⟨N₂, hN₂⟩ := exists_openNormalSubgroup_fixing (K := K) X.Sbar hX.isTorus_bar
  obtain ⟨i, h₀, h₁⟩ : ∃ i : Level F K, i₀ ≤ i ∧ (⟨N₁ ⊓ N₂, 1⟩ : Level F K) ≤ i :=
    ⟨_, Level.le_sup_left _ _, Level.le_sup_right _ _⟩
  have hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m :=
    fun σ hσ m => hN₁ σ (h₁.1 hσ).1 m
  have hYbar : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.Sbar, LocalDuality.torusAction F K X.Sbar σ m = m :=
    fun σ hσ m => hN₂ σ (h₁.1 hσ).2 m
  obtain ⟨ψ, hφ⟩ : ∃ ψ : LevelU i →* affinePoints X.S.toGrp (CommAlgCat.of F K),
      restrictCocycle W zc = ψ.comp (levelProj i) :=
    ⟨ψ₀.comp (transitionU h₀), by
      rw [hψ₀]
      exact MonoidHom.ext fun x => congrArg ψ₀ (levelProj_eq_transitionU h₀ x)⟩
  have hψ : ∀ (σ : K ≃ₐ[F] K) (u : U F K), ψ (levelProj i (σ • u)) = σ • ψ (levelProj i u) := by
    intro σ u
    have h' := restrictCocycle_smul W hZ hZσ zc σ u
    rw [hφ] at h'
    exact h'
  obtain ⟨lam, nu, hδ, hsum⟩ := hA i ψ hψ
  have hlam : IsLevelFixed i lam := fun σ hσ => hY σ hσ lam
  have hψe := eq_levelEvalUOfNorm ψ hψ hlam hsum hδ
  -- `q(λ) = n ȳ`
  have hq1 : ∀ x : Kˣ, x ^ (i.order : ℕ) = 1 →
      cocharacterEval (latticeMap X.q lam) x = 1 := by
    intro x hx
    obtain ⟨u, hu⟩ := levelProj_surjective_of_charZero i (levelDelta i x hx)
    have hmem := restrictCocycle_mem W zc u
    rw [hφ, MonoidHom.comp_apply, hu, hδ x hx] at hmem
    rw [← affinePointsTarget_cocharacterEval]
    exact (hX.ker _).mpr hmem
  obtain ⟨ybar, hybar⟩ := hB i.order _ hq1
  -- the obstruction `ν(c)` is a coboundary
  obtain ⟨c, hc⟩ := exists_isFundamentalCocycle hinv i
  obtain ⟨α, hlc, hα, hpow⟩ := exists_isLevelSplitting_of_isFundamentalCocycle hinv D hD i hc
  obtain ⟨B, hBv, hBlc⟩ : ∃ B : (K ≃ₐ[F] K) → affinePoints X.S.toGrp (CommAlgCat.of F K),
      (∀ σ, B σ = levelEval i lam (α σ)) ∧ IsLocallyConstant B :=
    ⟨_, fun _ => rfl, hlc.comp _⟩
  obtain ⟨b, hbv, hblc⟩ : ∃ b : (K ≃ₐ[F] K) → affinePoints X.S.toGrp (CommAlgCat.of F K),
      (∀ σ, b σ = zc.val.val (D.s σ)) ∧ IsLocallyConstant b :=
    ⟨_, fun _ => rfl, zc.property.1.comp_continuous D.continuous_s⟩
  have hcb : IsTwoCoboundary fun σ τ : K ≃ₐ[F] K => cocharacterEval nu (c σ τ) := by
    refine ⟨fun σ => B σ * (b σ)⁻¹, hBlc.mul hblc.inv, fun σ τ => ?_⟩
    have e1 := levelEvalUOfNorm_levelProj_ξ D hlam hsum hc.2.1 hα hpow σ τ
    have e2 := restrictCocycle_ξ D zc σ τ
    rw [hφ, MonoidHom.comp_apply, hψe, e1] at e2
    simp only [← hBv, ← hbv] at e2
    have e3 : cocharacterEval nu (c σ τ) =
        (σ • b τ * (b (σ * τ))⁻¹ * b σ)⁻¹ * (σ • B τ * (B (σ * τ))⁻¹ * B σ) := by
      rw [← e2, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    show cocharacterEval nu (c σ τ) =
      σ • (B τ * (b τ)⁻¹) * (B (σ * τ) * (b (σ * τ))⁻¹)⁻¹ * (B σ * (b σ)⁻¹)
    rw [e3, smul_mul', smul_inv']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hnu : ∀ σ : K ≃ₐ[F] K, LocalDuality.torusAction F K X.S σ nu = nu := by
    intro σ
    refine ylat_smul_injective hX.isTorus (n := (i.order : ℤ))
      (by exact_mod_cast i.order.ne_zero) ?_
    show (i.order : ℤ) • LocalDuality.torusAction F K X.S σ nu = (i.order : ℤ) • nu
    rw [← map_zsmul, ← hsum, map_sum]
    exact sum_torusAction_smul_out hlam σ
  obtain ⟨y', hy'⟩ := Level.exists_eq_sum_of_isTwoCoboundary hinv i c hc hX.isTorus hY nu hnu hcb
  -- the corrected `λ' = λ - n y'` and `ȳ' = ȳ - q y'`
  obtain ⟨lam', hlam'⟩ : ∃ lam' : Ylat F K X.S, lam' = lam - (i.order : ℤ) • y' := ⟨_, rfl⟩
  obtain ⟨yb', hyb'⟩ : ∃ yb' : Ylat F K X.Sbar, yb' = ybar - latticeMap X.q y' := ⟨_, rfl⟩
  have hsum' : IsLevelNormZero i lam' := by
    show ∑ b : i.Quot, LocalDuality.torusAction F K X.S (Quotient.out b) lam' = 0
    rw [hlam']
    simp only [map_sub, map_zsmul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, ← hy', sub_self]
  have hq' : latticeMap X.q lam' = (i.order : ℤ) • yb' := by
    rw [hlam', hyb', map_sub, map_zsmul, hybar, smul_sub]
  have hfixb : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      LocalDuality.torusAction F K X.Sbar σ yb' = yb' := fun σ hσ => hYbar σ hσ yb'
  have hnormb : ∑ τ : i.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) yb' = 0 := by
    refine ylat_smul_injective hX.isTorus_bar (n := (i.order : ℤ))
      (by exact_mod_cast i.order.ne_zero) ?_
    show (i.order : ℤ) • ∑ τ : i.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) yb' =
      (i.order : ℤ) • 0
    have hsum0 : ∑ b : i.Quot, LocalDuality.torusAction F K X.S (Quotient.out b) lam' = 0 :=
      hsum'
    rw [smul_zero, Finset.smul_sum]
    calc ∑ τ : i.Quot, (i.order : ℤ) • LocalDuality.torusAction F K X.Sbar (Quotient.out τ) yb'
        = ∑ τ : i.Quot, latticeMap X.q
            (LocalDuality.torusAction F K X.S (Quotient.out τ) lam') :=
          Finset.sum_congr rfl fun τ _ => by rw [← map_zsmul, ← hq', torusAction_latticeMap]
      _ = 0 := by rw [← map_sum, hsum0, map_zero]
  have htor1 : YbarPlus.mk X.q yb' ∈ Submodule.torsion ℤ (YbarPlus (K := K) X.q) := by
    refine ybarPlus_mk_mem_torsion_of_smul_mem (k := (Nat.card i.Quot : ℤ) * (i.order : ℤ))
      (mul_ne_zero (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast i.order.ne_zero))
      (card_smul_mem_span hsum') ?_
    rw [map_nsmul, hq', mul_smul]
    exact (natCast_zsmul _ _).symm
  let y₁ : YbarPlusTor (K := K) X.q := ⟨YbarPlus.mk X.q yb', htor1⟩
  -- `ι(y₁)` has the same restriction to `u` as `h`
  obtain ⟨zc₁, hzc₁⟩ := Quotient.exists_rep (iotaMap D hspl X hX y₁)
  have hc1 := iotaMap_lifts D hspl hX y₁ yb' i rfl hfixb hnormb
    (LinearMap.mem_range.mpr ⟨lam', hq'⟩) zc₁ hzc₁
  have hc2 : CorrespondsAt X.q i yb' (restrictCocycle W zc) := by
    refine ⟨hfixb, hnormb, ψ, lam', hφ, hq', fun x hx => ?_⟩
    rw [hδ x hx, hlam', sub_eq_add_neg, cocharacterEval_add, cocharacterEval_neg, natCast_zsmul,
      cocharacterEval_eq_one_of_pow _ hx, inv_one, mul_one]
  have hres : restrictCocycle W zc₁ = restrictCocycle W zc :=
    correspondsAt_unique X.q (pointSubgroup K X.z) (fun g hg => (hX.ker g).mp hg)
      (restrictCocycle_smul W hZ hZσ zc₁) (restrictCocycle_smul W hZ hZσ zc) hc1 hc2
  -- so `h ι(y₁)⁻¹` is inflated, and it is `ι(y₂)` by Tate–Nakayama
  have hinf : RigidH1.mk W zc * (iotaMap D hspl X hX y₁)⁻¹ ∈
      Set.range (inflation (Z := pointSubgroup K X.z) W) := by
    rw [← hzc₁]
    refine (restriction_eq_one_iff W hZ hZσ _).mp (MonoidHom.ext fun x => ?_)
    show zc.val.val (W.incl x) * (zc₁.val.val (W.incl x))⁻¹ = 1
    rw [← restrictCocycle_apply, ← restrictCocycle_apply, hres, mul_inv_cancel]
  obtain ⟨x₀, hx₀⟩ := hinf
  obtain ⟨t, ht⟩ : ∃ t, dTN x₀ = Multiplicative.ofAdd t := ⟨Multiplicative.toAdd (dTN x₀), rfl⟩
  obtain ⟨lam0, hlam0⟩ := Representation.Coinvariants.mk_surjective
    (LocalDuality.torusAction F K X.S) t.val
  have htor2 : YbarPlus.mk X.q (latticeMap X.q lam0) ∈
      Submodule.torsion ℤ (YbarPlus (K := K) X.q) :=
    ybarPlus_mk_latticeMap_mem_torsion (hlam0 ▸ t.property)
  let y₂ : YbarPlusTor (K := K) X.q := ⟨_, htor2⟩
  have e2 := iotaMap_eq_inflation_symm D hspl hinv hD hX hdTN y₂ lam0 rfl
  have e3 : dTN.symm (Multiplicative.ofAdd
      ⟨_, coinvariants_mk_mem_torsion hX y₂ lam0 rfl⟩) = x₀ := by
    rw [← dTN.symm_apply_apply x₀, ht]
    exact congrArg (fun t' => dTN.symm (Multiplicative.ofAdd t')) (Subtype.ext hlam0)
  rw [e3] at e2
  refine ⟨y₁ + y₂, ?_⟩
  rw [iotaMap_add D hspl hX y₁ y₂, e2]
  change iotaMap D hspl X hX y₁ * inflation W x₀ = _
  rw [hx₀, mul_comm, inv_mul_cancel_right]

end Surjective

end Langlands.Endoscopy.Rigid
