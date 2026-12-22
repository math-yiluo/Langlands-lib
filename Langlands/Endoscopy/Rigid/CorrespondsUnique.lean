import Langlands.Endoscopy.Rigid.LevelSurjective
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Uniqueness of the homomorphism attached to a level -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Eval

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem cocharacterEval_sub (a b : Ylat F K S) (x : Kˣ) :
    cocharacterEval (a - b) x = cocharacterEval a x / cocharacterEval b x := by
  unfold cocharacterEval
  rw [TensorProduct.tmul_sub, map_sub, toMul_sub]

end Eval

/-- A homomorphism from `Kˣ` with values in a finite subgroup is trivial, since `Kˣ` is
divisible. -/
theorem units_hom_eq_one [IsSepClosed K] [CharZero K] {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] (h : Kˣ →* G) (hH : ∀ x, h x ∈ H) (x : Kˣ) : h x = 1 := by
  set N := Nat.card H
  have hN : 0 < N := Nat.card_pos
  have : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (x : K) N
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hz
    exact x.ne_zero hz.symm
  have hx : x = (Units.mk0 z hz0) ^ N :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])
  rw [hx, map_pow]
  have h1 : (⟨h (Units.mk0 z hz0), hH _⟩ : H) ^ N = 1 := pow_card_eq_one'
  have h2 := congrArg Subtype.val h1
  simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at h2
  exact h2

variable [IsGalois F K]

open Classical in
/-- The map `Γ_{E/F} → μ_n` supported at the identity with value `x`. -/
def deltaR (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) : levelR i :=
  ⟨fun τ => if τ = 1 then x else 1, fun τ => by
    by_cases h : τ = 1
    · simp only [h, ite_true]
      exact hx
    · simp only [h, ite_false, one_pow]⟩

omit [IsGalois F K] in
theorem levelDelta_eq (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) :
    levelDelta i x hx = QuotientGroup.mk (deltaR i x hx) := rfl

omit [IsGalois F K] in
theorem inv_smul_eq_one_iff {i : Level F K} (σ : K ≃ₐ[F] K) (τ : i.Quot) :
    σ⁻¹ • τ = 1 ↔ τ = (σ : i.Quot) := by
  rw [inv_smul_eq_iff, ← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

omit [IsGalois F K] in
theorem LevelMaps.prod_apply {i : Level F K} {α : Type*} (s : Finset α) (g : α → LevelMaps i)
    (τ : i.Quot) : (∏ c ∈ s, g c) τ = ∏ c ∈ s, g c τ :=
  Finset.prod_apply (M := fun _ : i.Quot => Kˣ) τ s g

omit [IsGalois F K] in
theorem units_map_aut_inv_apply (σ : K ≃ₐ[F] K) (y : Kˣ) :
    Units.map (σ : K →* K) (Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) y) = y := by
  ext
  simp [AlgEquiv.aut_inv]

/-- Every element of `u_{E/F,n}(K)` is a product of Galois translates of the elements
`δ_e(x)`. -/
theorem levelU_mk_eq_prod (i : Level F K) (f : levelR i) :
    (QuotientGroup.mk f : LevelU i) = ∏ a : i.Quot, (Quotient.out a) • levelDelta i
      (Units.map (((Quotient.out a)⁻¹ : K ≃ₐ[F] K) : K →* K) (f.val a))
      (by rw [← map_pow, f.property a, map_one]) := by
  classical
  have key : f = ∏ a : i.Quot, levelRAction i (Quotient.out a) (deltaR i
      (Units.map (((Quotient.out a)⁻¹ : K ≃ₐ[F] K) : K →* K) (f.val a))
      (by rw [← map_pow, f.property a, map_one])) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]
    funext τ
    rw [LevelMaps.prod_apply]
    rw [Finset.prod_eq_single τ]
    · change f.val τ = Units.map _ (if _ = 1 then _ else 1)
      rw [ite_eq_left_of_eq_true _ _
          (eq_true ((inv_smul_eq_one_iff _ τ).mpr (QuotientGroup.out_eq' τ).symm)),
        units_map_aut_inv_apply]
    · intro a _ hne
      change Units.map _ (if _ = 1 then _ else 1) = 1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h =>
        hne (((inv_smul_eq_one_iff _ τ).mp h).trans (QuotientGroup.out_eq' a)).symm)), map_one]
    · intro h
      exact absurd (Finset.mem_univ τ) h
  calc (QuotientGroup.mk f : LevelU i)
      = QuotientGroup.mk' _ (∏ a : i.Quot, levelRAction i (Quotient.out a) (deltaR i
          (Units.map (((Quotient.out a)⁻¹ : K ≃ₐ[F] K) : K →* K) (f.val a))
          (by rw [← map_pow, f.property a, map_one]))) := congrArg _ key
    _ = _ := by
      rw [map_prod]
      rfl

/-- The homomorphism `φ : u → S(K)` of `CorrespondsAt q i ȳ φ` is determined by `ȳ` among
Galois-equivariant homomorphisms, as soon as the kernel of `q` on `K`-points lies in a finite
subgroup `H`. -/
theorem correspondsAt_unique [IsSepClosed K] [CharZero K]
    {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (H : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K))) [Finite H]
    (hker : ∀ g, affinePointsTarget S.toGrp (CommGroupScheme.groupHom q) (CommAlgCat.of F K) g = 1 →
      g ∈ H)
    {i : Level F K} {ybar : Ylat F K Sbar}
    {φ₁ φ₂ : U F K →* affinePoints S.toGrp (CommAlgCat.of F K)}
    (hφ₁ : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ₁ (σ • x) = σ • φ₁ x)
    (hφ₂ : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ₂ (σ • x) = σ • φ₂ x)
    (h₁ : CorrespondsAt q i ybar φ₁) (h₂ : CorrespondsAt q i ybar φ₂) : φ₁ = φ₂ := by
  obtain ⟨-, -, ψ₁, lam₁, rfl, hl₁, hδ₁⟩ := h₁
  obtain ⟨-, -, ψ₂, lam₂, rfl, hl₂, hδ₂⟩ := h₂
  have hequiv : ∀ (ψ : LevelU i →* affinePoints S.toGrp (CommAlgCat.of F K)),
      (∀ (σ : K ≃ₐ[F] K) (x : U F K),
        (ψ.comp (levelProj i)) (σ • x) = σ • (ψ.comp (levelProj i)) x) →
      ∀ (σ : K ≃ₐ[F] K) (u : LevelU i), ψ (σ • u) = σ • ψ u := by
    intro ψ hψ σ u
    obtain ⟨x, rfl⟩ := LevelSurjective.levelProj_surjective (F := F) i u
    exact hψ σ x
  have hlam : ∀ x : Kˣ, cocharacterEval lam₁ x = cocharacterEval lam₂ x := by
    intro x
    have hmem : ∀ y, cocharacterHom (lam₁ - lam₂) y ∈ H := by
      intro y
      apply hker
      change affinePointsTarget _ _ _ (cocharacterEval (lam₁ - lam₂) y) = 1
      rw [affinePointsTarget_cocharacterEval, map_sub, hl₁, hl₂, sub_self, cocharacterEval_zero]
    have h := units_hom_eq_one H _ hmem x
    change cocharacterEval (lam₁ - lam₂) x = 1 at h
    rwa [cocharacterEval_sub, div_eq_one] at h
  have hψ : ψ₁ = ψ₂ := by
    apply MonoidHom.ext
    intro u
    induction u using QuotientGroup.induction_on with
    | H f =>
      rw [levelU_mk_eq_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hequiv ψ₁ hφ₁, hequiv ψ₂ hφ₂, hδ₁, hδ₂, hlam]
  rw [hψ]

end Langlands.Endoscopy.Rigid
