import Langlands.Endoscopy.Rigid.TorusRigidCocycle
import Langlands.Endoscopy.Rigid.LevelCoboundary
import Langlands.Endoscopy.Rigid.LiftLevel

/-! # Independence of the class of `levelCocycle` from the choices

The class of the rigid cocycle `x · s(σ) ↦ Ψ_λ(x) Ψ_λ(α(σ))` of
`Langlands.Endoscopy.Rigid.TorusRigidCocycle` does not change when the level splitting `α` is
replaced by another one (for `λ ∈ [E : F] Y`), when `λ` is changed by `n m` with `m` in the
augmentation submodule `I Y`, or when the level is lowered along a transition map. The input is
`H¹(Γ, Maps(Γ_{E/F}, Kˣ)) = 0` (Shapiro's lemma and Hilbert 90). This is the well-definedness
part of the construction of Kaletha's isomorphism (*Rigid inner forms of real and p-adic
groups*, §4.2 and §4.6, Theorem 4.8). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy Transgression
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Shapiro

/-- `H¹(Γ, Maps(Γ_{E/F}, Kˣ)) = 0`: every locally constant `1`-cocycle
`y : Γ → Maps(Γ_{E/F}, Kˣ)` is `τ ↦ τ(b) b⁻¹` (Shapiro's lemma and Hilbert 90 for `K/E`). -/
theorem levelMaps_exists_coboundary (j : Level F K) (y : (K ≃ₐ[F] K) → LevelMaps j)
    (hyc : IsLocallyConstant y) (hcoc : ∀ σ τ, y (σ * τ) = y σ * σ • y τ) :
    ∃ b : LevelMaps j, ∀ τ, y τ = τ • b * b⁻¹ := by
  obtain ⟨β, hβ⟩ := exists_eq_of_crossedHom_openSubgroup j.subgroup.toOpenSubgroup
    (fun ν => y ν 1) ((hyc.comp_continuous continuous_subtype_val).comp fun f => f 1)
    (fun ν ρ => by
      change y ((ν : K ≃ₐ[F] K) * ρ) 1 = _
      rw [hcoc]
      change y ν 1 * Units.map ((ν : K ≃ₐ[F] K) : K →* K) (y ρ ((ν : K ≃ₐ[F] K)⁻¹ • 1)) = _
      rw [smul_one_quot_of_mem (inv_mem ν.2)])
  have hβ' : ∀ ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)),
      y ν 1 = Units.map (ν : K →* K) β * β⁻¹ := fun ν hν => hβ ⟨ν, hν⟩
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
  refine ⟨b, fun τ => ?_⟩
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

end Shapiro

section Torus

variable {W : UExtension F K} (D : W.SectionDatum) {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-! ### Algebra of the evaluation in `λ` -/

theorem levelEval_add (i : Level F K) (lam mu : Ylat F K S) (f : LevelMaps i) :
    levelEval i (lam + mu) f = levelEval i lam f * levelEval i mu f := by
  rw [levelEval_apply, levelEval_apply, levelEval_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_add, cocharacterEval_add]

theorem levelEval_neg (i : Level F K) (lam : Ylat F K S) (f : LevelMaps i) :
    levelEval i (-lam) f = (levelEval i lam f)⁻¹ := by
  rw [levelEval_apply, levelEval_apply, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_neg, cocharacterEval_neg]

theorem levelEval_zero (i : Level F K) (f : LevelMaps i) :
    levelEval i (0 : Ylat F K S) f = 1 := by
  rw [levelEval_apply]
  exact Finset.prod_eq_one fun b _ => by rw [map_zero, cocharacterEval_zero]

theorem levelEval_nsmul (i : Level F K) (lam : Ylat F K S) (k : ℕ) (f : LevelMaps i) :
    levelEval i (k • lam) f = levelEval i lam (f ^ k) := by
  rw [map_pow, levelEval_apply, levelEval_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_nsmul, cocharacterEval_nsmul]

theorem levelEval_zsmul (i : Level F K) (lam : Ylat F K S) (k : ℤ) (f : LevelMaps i) :
    levelEval i (k • lam) f = levelEval i lam f ^ k := by
  rw [levelEval_apply, levelEval_apply, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_zsmul, cocharacterEval_zsmul]

/-! ### Independence of the level splitting -/

/-- Two level splittings differ by a `1`-cocycle modulo constant maps. -/
theorem isLevelSplitting_ratio {i : Level F K} {α α' : (K ≃ₐ[F] K) → LevelMaps i}
    (hα : D.IsLevelSplitting i α) (hα' : D.IsLevelSplitting i α') (σ τ : K ≃ₐ[F] K) :
    ∃ d : Kˣ, σ • (α' τ * (α τ)⁻¹) * (α' (σ * τ) * (α (σ * τ))⁻¹)⁻¹ * (α' σ * (α σ)⁻¹) =
      levelConst i d := by
  obtain ⟨f, c, hf, he⟩ := hα σ τ
  obtain ⟨f', c', hf', he'⟩ := hα' σ τ
  have hff : (QuotientGroup.mk f : LevelU i) = QuotientGroup.mk f' := hf.trans hf'.symm
  obtain ⟨e, -, he₀⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hff)
  have hfe : f'.val = f.val * levelConst i e := by
    funext x
    have hx : (f.val x)⁻¹ * f'.val x = e := he₀ x
    change f'.val x = f.val x * e
    rw [← hx, mul_inv_cancel_left]
  refine ⟨e * c' * c⁻¹, ?_⟩
  have h1 : σ • (α' τ * (α τ)⁻¹) * (α' (σ * τ) * (α (σ * τ))⁻¹)⁻¹ * (α' σ * (α σ)⁻¹) =
      (σ • α' τ * (α' (σ * τ))⁻¹ * α' σ) * (σ • α τ * (α (σ * τ))⁻¹ * α σ)⁻¹ := by
    rw [smul_mul', smul_inv']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [h1, he, he', hfe, map_mul, map_mul, map_inv]
  change f.val * levelConst i e * levelConst i c' * (f.val * levelConst i c)⁻¹ = _
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- For `λ = [E : F] μ` with `N_{E/F} μ = 0`, the class of `levelCocycle` does not depend on the
level splitting: the ratio `β = α'/α` is a cocycle modulo constants, `β^{[E:F]}` divided by the
constant map of its norm is a cocycle in `Maps(Γ_{E/F}, Kˣ)`, hence a coboundary, and
`Ψ_λ(β) = Ψ_μ(β^{[E:F]})`. -/
theorem levelCocycle_eq_of_splitting {i : Level F K} {mu lam : Ylat F K S}
    (hmu : IsLevelFixed i mu) (hmusum : IsLevelNormZero i mu)
    (hlamdef : lam = Nat.card i.Quot • mu)
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z)
    {α α' : (K ≃ₐ[F] K) → LevelMaps i} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α)
    (hlc' : IsLocallyConstant α') (hα' : D.IsLevelSplitting i α') :
    RigidH1.mk W (levelCocycle D i lam hlam hsum Z hZ α hlc hα) =
      RigidH1.mk W (levelCocycle D i lam hlam hsum Z hZ α' hlc' hα') := by
  obtain ⟨β, hβdef⟩ : ∃ β : (K ≃ₐ[F] K) → LevelMaps i, ∀ σ, β σ = α' σ * (α σ)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hβlc : IsLocallyConstant β := by
    rw [show β = fun σ => α' σ * (α σ)⁻¹ from funext hβdef]
    exact hlc'.mul hlc.inv
  have hd0 : ∀ σ τ, ∃ d : Kˣ, σ • β τ * (β (σ * τ))⁻¹ * β σ = levelConst i d := by
    intro σ τ
    rw [hβdef, hβdef, hβdef]
    exact isLevelSplitting_ratio D hα hα' σ τ
  choose d hd using hd0
  have hgamlc : IsLocallyConstant fun σ =>
      β σ ^ Nat.card i.Quot * (levelConst i (levelNorm i (β σ)))⁻¹ :=
    (hβlc.comp fun f => f ^ Nat.card i.Quot).mul
      ((hβlc.comp (levelNorm i)).comp (levelConst i)).inv
  have hgam : ∀ σ τ, β (σ * τ) ^ Nat.card i.Quot *
      (levelConst i (levelNorm i (β (σ * τ))))⁻¹ =
      β σ ^ Nat.card i.Quot * (levelConst i (levelNorm i (β σ)))⁻¹ *
        σ • (β τ ^ Nat.card i.Quot * (levelConst i (levelNorm i (β τ)))⁻¹) := by
    intro σ τ
    have h2 : β (σ * τ) = σ • β τ * β σ * (levelConst i (d σ τ))⁻¹ := by
      rw [← hd σ τ]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [h2, map_mul (levelNorm i), map_mul (levelNorm i), map_inv (levelNorm i), levelNorm_smul,
      levelNorm_levelConst, smul_mul', smul_inv', smul_pow', smul_levelConst,
      map_mul (levelConst i), map_mul (levelConst i), map_inv (levelConst i), map_pow]
    apply Additive.ofMul.injective
    simp only [mul_pow, inv_pow, ofMul_mul, ofMul_inv]
    abel
  obtain ⟨g, hg⟩ := levelMaps_exists_coboundary i _ hgamlc hgam
  refine sectionCocycle_eq_of_ratio D (levelInvariantHom i lam hlam hsum Z hZ)
    (levelEval i mu g) ?_ _ _ _ _
  intro σ
  change levelEval i lam (α' σ) * (levelEval i lam (α σ))⁻¹ = _
  have hpow : (α' σ * (α σ)⁻¹) ^ Nat.card i.Quot =
      (β σ ^ Nat.card i.Quot * (levelConst i (levelNorm i (β σ)))⁻¹) *
        levelConst i (levelNorm i (β σ)) := by
    rw [inv_mul_cancel_right, hβdef]
  have hconst : levelEval i mu (levelConst i (levelNorm i (β σ))) = 1 :=
    levelEval_const_eq_one hmusum _
  rw [← map_inv, ← map_mul, hlamdef, levelEval_nsmul, hpow, map_mul, hconst, mul_one, hg σ,
    map_mul, map_inv, ← smul_levelEval hmu]
  exact mul_comm _ _

/-! ### Independence of the representative `ȳ` -/

/-- Right translation `f ↦ (b ↦ f(b τ⁻¹))` on `Maps(Γ_{E/F}, Kˣ)`. -/
def levelRight (i : Level F K) (τ : K ≃ₐ[F] K) : LevelMaps i →* LevelMaps i where
  toFun f := fun b => f (b * (τ : i.Quot)⁻¹)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsGalois F K] in
theorem levelRight_apply (i : Level F K) (τ : K ≃ₐ[F] K) (f : LevelMaps i) (b : i.Quot) :
    levelRight i τ f b = f (b * (τ : i.Quot)⁻¹) := rfl

omit [IsGalois F K] in
theorem levelRight_levelConst (i : Level F K) (τ : K ≃ₐ[F] K) (c : Kˣ) :
    levelRight i τ (levelConst i c) = levelConst i c := rfl

omit [IsGalois F K] in
/-- Right translation commutes with the Galois action. -/
theorem smul_levelRight (i : Level F K) (τ σ : K ≃ₐ[F] K) (f : LevelMaps i) :
    σ • levelRight i τ f = levelRight i τ (σ • f) := by
  funext b
  induction b using QuotientGroup.induction_on with
  | H ρ =>
    change Units.map (σ : K →* K) (f (σ⁻¹ • (ρ : i.Quot) * (τ : i.Quot)⁻¹)) =
      Units.map (σ : K →* K) (f (σ⁻¹ • ((ρ : i.Quot) * (τ : i.Quot)⁻¹)))
    rw [smul_quot_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      smul_quot_mk, mul_assoc]

/-- For a level acting trivially on `Y`, `Ψ_{τ y} = Ψ_y ∘ R_τ`. -/
theorem levelEval_torusAction {i : Level F K}
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    (τ : K ≃ₐ[F] K) (y : Ylat F K S) (f : LevelMaps i) :
    levelEval i (LocalDuality.torusAction F K S τ y) f = levelEval i y (levelRight i τ f) := by
  rw [levelEval_eq_prod, levelEval_eq_prod]
  refine (Finset.prod_congr rfl fun b _ => ?_).trans
    (Fintype.prod_equiv (Equiv.mulRight (τ : i.Quot))
      (fun b => levelEvalTerm i y (levelRight i τ f) (b * (τ : i.Quot)))
      (levelEvalTerm i y (levelRight i τ f)) fun b => rfl)
  rw [levelEvalTerm, levelEvalTerm, torusAction_out_mul hY, map_mul, Module.End.mul_apply,
    levelRight_apply, mul_inv_cancel_right]

/-- If `gam` is a locally constant `1`-cocycle modulo constant maps, then for `m` in the
augmentation submodule `I Y` the cochain `σ ↦ Ψ_m(gam(σ))` is a coboundary. -/
theorem exists_levelEval_coboundary {i : Level F K}
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    {gam : (K ≃ₐ[F] K) → LevelMaps i} (hgamlc : IsLocallyConstant gam)
    (hgam : ∀ σ τ, ∃ d : Kˣ, σ • gam τ * (gam (σ * τ))⁻¹ * gam σ = levelConst i d)
    {m : Ylat F K S} (hm : m ∈ Submodule.span ℤ
      {x | ∃ (τ : K ≃ₐ[F] K) (y : Ylat F K S), x = LocalDuality.torusAction F K S τ y - y}) :
    ∃ a : affinePoints S.toGrp (CommAlgCat.of F K), ∀ σ, levelEval i m (gam σ) = a⁻¹ * σ • a := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ, y, rfl⟩ := hx
    set del : (K ≃ₐ[F] K) → LevelMaps i := fun σ => levelRight i τ (gam σ) * (gam σ)⁻¹ with hdeldef
    have hdellc : IsLocallyConstant del := (hgamlc.comp (levelRight i τ)).mul hgamlc.inv
    have hdel : ∀ σ ρ, del (σ * ρ) = del σ * σ • del ρ := by
      intro σ ρ
      obtain ⟨e, he⟩ := hgam σ ρ
      have h2 : gam (σ * ρ) = σ • gam ρ * gam σ * (levelConst i e)⁻¹ := by
        rw [← he]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
      change levelRight i τ (gam (σ * ρ)) * (gam (σ * ρ))⁻¹ =
        levelRight i τ (gam σ) * (gam σ)⁻¹ * σ • (levelRight i τ (gam ρ) * (gam ρ)⁻¹)
      rw [h2, map_mul, map_mul, map_inv, ← smul_levelRight, levelRight_levelConst, smul_mul',
        smul_inv']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    obtain ⟨g, hg⟩ := levelMaps_exists_coboundary i del hdellc hdel
    refine ⟨levelEval i y g, fun σ => ?_⟩
    have hyfix : IsLevelFixed i y := fun ν hν => hY ν hν y
    rw [sub_eq_add_neg, levelEval_add, levelEval_neg, levelEval_torusAction hY, ← map_inv,
      ← map_mul]
    change levelEval i y (del σ) = _
    rw [hg σ, map_mul, map_inv, ← smul_levelEval hyfix]
    exact mul_comm _ _
  | zero => exact ⟨1, fun σ => by rw [levelEval_zero, inv_one, one_mul, smul_one]⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hz
    refine ⟨a * b, fun σ => ?_⟩
    rw [levelEval_add, ha, hb, smul_mul', mul_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a ^ r, fun σ => ?_⟩
    have hsm : σ • a ^ r = (σ • a) ^ r :=
      map_zpow (MulDistribMulAction.toMonoidHom (affinePoints S.toGrp (CommAlgCat.of F K)) σ) a r
    rw [levelEval_zsmul, ha, hsm, mul_zpow, inv_zpow]

/-- A level splitting raised to the order `n` of the level is a cocycle modulo constant
maps. -/
theorem isLevelSplitting_pow {i : Level F K} {α : (K ≃ₐ[F] K) → LevelMaps i}
    (hα : D.IsLevelSplitting i α) (σ τ : K ≃ₐ[F] K) :
    ∃ d : Kˣ, σ • (α τ ^ (i.order : ℕ)) * (α (σ * τ) ^ (i.order : ℕ))⁻¹ * α σ ^ (i.order : ℕ) =
      levelConst i d := by
  obtain ⟨f, c, -, he⟩ := hα σ τ
  refine ⟨c ^ (i.order : ℕ), ?_⟩
  have hf : f.val ^ (i.order : ℕ) = 1 := funext fun x => f.property x
  rw [smul_pow', ← inv_pow, ← mul_pow, ← mul_pow, he, mul_pow, hf, one_mul, map_pow]
  rfl

/-- Changing `λ` by `n m` with `m ∈ I Y` does not change the class of `levelCocycle`. -/
theorem levelCocycle_eq_of_sub {i : Level F K}
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    {lam lam' m : Ylat F K S} (hm : m ∈ Submodule.span ℤ
      {x | ∃ (τ : K ≃ₐ[F] K) (y : Ylat F K S), x = LocalDuality.torusAction F K S τ y - y})
    (hlamdef : lam' = lam + (i.order : ℤ) • m)
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hlam' : IsLevelFixed i lam') (hsum' : IsLevelNormZero i lam')
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (hZ' : ∀ x, levelHom i lam' hsum' x ∈ Z)
    {α : (K ≃ₐ[F] K) → LevelMaps i} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    RigidH1.mk W (levelCocycle D i lam hlam hsum Z hZ α hlc hα) =
      RigidH1.mk W (levelCocycle D i lam' hlam' hsum' Z hZ' α hlc hα) := by
  have hφ : levelHom i lam' hsum' = levelHom i lam hsum := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj i x)
    rw [levelHom_apply, levelHom_apply, ← hf, levelEvalU_mk, levelEvalU_mk, hlamdef,
      levelEval_add, levelEval_order_zsmul_eq_one, mul_one]
  have hnm : ∀ f : LevelMaps i,
      levelEval i ((i.order : ℤ) • m) f = levelEval i m (f ^ (i.order : ℕ)) := fun f => by
    rw [natCast_zsmul, levelEval_nsmul]
  obtain ⟨a, ha⟩ := exists_levelEval_coboundary hY (gam := fun σ => α σ ^ (i.order : ℕ))
    (hlc.comp fun f => f ^ (i.order : ℕ)) (isLevelSplitting_pow D hα) hm
  have hb' : D.IsSplitting (levelInvariantHom i lam hlam hsum Z hZ).val
      fun σ => levelEval i lam' (α σ) := by
    rw [levelInvariantHom_val, ← hφ]
    exact isSplitting_levelEval D hlam' hsum' hα
  refine (sectionCocycle_eq_of_ratio D (levelInvariantHom i lam hlam hsum Z hZ) a ?_
    (hlc.comp _) (isSplitting_levelEval D hlam hsum hα) (hlc.comp _) hb').trans ?_
  · intro σ
    change levelEval i lam' (α σ) * (levelEval i lam (α σ))⁻¹ = _
    rw [hlamdef, levelEval_add, mul_inv_cancel_comm, hnm]
    exact ha σ
  · exact congrArg (RigidH1.mk W) (sectionCocycle_congr D hφ.symm rfl _ _ _ _)

/-! ### Independence of the level -/

/-- The image of a level splitting under a transition map is a level splitting. -/
theorem isLevelSplitting_transitionMaps {i j : Level F K} (h : i ≤ j)
    {α : (K ≃ₐ[F] K) → LevelMaps j} (hα : D.IsLevelSplitting j α) :
    D.IsLevelSplitting i fun σ => transitionMaps h (α σ) := by
  intro σ τ
  obtain ⟨f, c, hf, he⟩ := hα σ τ
  refine ⟨transitionR h f, c ^ ((j.order : ℕ) / (i.order : ℕ) * (fibre h 1).card), ?_, ?_⟩
  · have ht : transitionU h (QuotientGroup.mk f) = QuotientGroup.mk (transitionR h f) :=
      QuotientGroup.map_mk _ _ _ _ f
    rw [← ht, hf]
    exact (D.ξ σ τ).property i j h
  · rw [← transitionMaps_smul, ← map_inv, ← map_mul, ← map_mul, he, map_mul]
    congr 1
    funext a
    change ∏ b ∈ fibre h a, c ^ ((j.order : ℕ) / (i.order : ℕ)) = _
    rw [Finset.prod_const, ← pow_mul, card_fibre h a 1]
    rfl

/-- Lowering the level along a transition map gives the same rigid cocycle: for
`λ_j = (n_j / n_i) λ_i` the cocycle of `(j, λ_j, α)` equals that of `(i, λ_i, p ∘ α)`. -/
theorem levelCocycle_transition {i j : Level F K} (h : i ≤ j) {lam lam' : Ylat F K S}
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hlamdef : lam' = ((j.order : ℕ) / (i.order : ℕ)) • lam)
    (hlam' : IsLevelFixed j lam') (hsum' : IsLevelNormZero j lam')
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (hZ' : ∀ x, levelHom j lam' hsum' x ∈ Z)
    {α : (K ≃ₐ[F] K) → LevelMaps j} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting j α) :
    levelCocycle D j lam' hlam' hsum' Z hZ' α hlc hα =
      levelCocycle D i lam hlam hsum Z hZ (fun σ => transitionMaps h (α σ))
        (hlc.comp (transitionMaps h)) (isLevelSplitting_transitionMaps D h hα) := by
  subst hlamdef
  exact sectionCocycle_congr D (levelHom_transition h hlam hsum hsum')
    (funext fun σ => (levelEval_transitionMaps h hlam (α σ)).symm) _ _ _ _

end Torus

end Langlands.Endoscopy.Rigid
