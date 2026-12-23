import Langlands.Endoscopy.Rigid.TorusClassIndependence
import Langlands.Endoscopy.Rigid.TorusLevelSplitting
import Langlands.Endoscopy.Rigid.TorusObjectMultiple

/-! # The map `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

For a class `y ∈ Ȳ_{+,tor}` choose a representative `ȳ ∈ Ȳ`, a level `(E/F, n)` whose field
splits `S` with `N_{E/F} ȳ = 0`, an element `μ ∈ Y` with `N_{E/F} μ = 0` and
`q([E : F] μ) = n ȳ`, and a level splitting `α` of the image of `ξ_s` in
`Maps(Γ_{E/F}, Kˣ)/Kˣ`. The class of the rigid cocycle `x · s(σ) ↦ Ψ_λ(x) Ψ_λ(α(σ))`,
`λ = [E : F] μ`, does not depend on these choices; it defines `ι(y)` (Kaletha, *Rigid inner
forms of real and p-adic groups*, §4.6, proof of Theorem 4.8). The map is additive, natural,
lifts the map (4.2) to `Hom(u, Z)^Γ`, and for `Z = 1` it is the inflation of the
Tate–Nakayama class `c ∪ λ`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit Transgression
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Helpers

variable [IsGalois F K] {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem isLevelNormZero_nsmul {i : Level F K} {lam : Ylat F K S} (h : IsLevelNormZero i lam)
    (k : ℕ) : IsLevelNormZero i (k • lam) := by
  unfold IsLevelNormZero at h ⊢
  simp only [map_nsmul, ← Finset.smul_sum, h, smul_zero]

theorem isLevelNormZero_add {i : Level F K} {lam mu : Ylat F K S} (h : IsLevelNormZero i lam)
    (h' : IsLevelNormZero i mu) : IsLevelNormZero i (lam + mu) := by
  unfold IsLevelNormZero at h h' ⊢
  simp only [map_add, Finset.sum_add_distrib, h, h', add_zero]

/-- The norm of a level whose group acts trivially on `Y` kills the augmentation
submodule `I Y`. -/
theorem isLevelNormZero_of_mem_span {i : Level F K}
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    {v : Ylat F K S} (hv : v ∈ Submodule.span ℤ
      {x | ∃ (τ : K ≃ₐ[F] K) (y : Ylat F K S), x = LocalDuality.torusAction F K S τ y - y}) :
    IsLevelNormZero i v := by
  unfold IsLevelNormZero
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, m, rfl⟩ := hx
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [norm_smul_eq hY, sub_self]
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x _ hx => simp only [map_zsmul, ← Finset.smul_sum, hx, smul_zero]

/-- The norm condition passes to a higher level: each fibre of `Γ_{E'/F} → Γ_{E/F}` has
`[E' : E]` elements. -/
theorem isLevelNormZero_of_le {i j : Level F K} (h : i ≤ j) {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam) : IsLevelNormZero j lam := by
  classical
  unfold IsLevelNormZero at hsum ⊢
  rw [Finset.sum_congr rfl fun b _ => (torusAction_out_quotMap h hlam b).symm,
    ← Finset.sum_fiberwise' Finset.univ (quotMap h)
      (fun a => LocalDuality.torusAction F K S (Quotient.out a) lam)]
  have hsurj : ∀ a : i.Quot, a ∈ Set.range (quotMap h) := fun a => by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨(σ : j.Quot), rfl⟩
  have hc : ∀ a : i.Quot, (Finset.univ.filter fun b => quotMap h b = a).card =
      (Finset.univ.filter fun b => quotMap h b = 1).card := fun a =>
    MonoidHom.card_fiber_eq_of_mem_range (quotMap h) (hsurj a) (hsurj 1)
  simp only [Finset.sum_const, hc, ← Finset.smul_sum, hsum, smul_zero]

omit [IsGalois F K] in
theorem order_div_smul {i j : Level F K} (h : i ≤ j) {M : Type*} [AddCommGroup M] (v : M) :
    ((j.order : ℕ) / (i.order : ℕ)) • ((i.order : ℤ) • v) = (j.order : ℤ) • v := by
  obtain ⟨c, hc⟩ := h.2
  rw [← natCast_zsmul, smul_smul, hc, Nat.mul_div_cancel_left _ i.order.pos]
  congr 1
  push_cast
  ring

omit [IsGalois F K] in
/-- `I_q Ȳ = q(I Y)`. -/
theorem augmentationImage_eq_map {Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) :
    augmentationImage (K := K) q = (Submodule.span ℤ
      {x : Ylat F K S | ∃ (τ : K ≃ₐ[F] K) (y : Ylat F K S),
        x = LocalDuality.torusAction F K S τ y - y}).map (latticeMap q) := by
  rw [augmentationImage, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨σ, y, rfl⟩
    exact ⟨_, ⟨σ, y, rfl⟩, by rw [map_sub, torusAction_latticeMap]⟩
  · rintro ⟨_, ⟨σ, y, rfl⟩, rfl⟩
    exact ⟨σ, y, by rw [map_sub, torusAction_latticeMap]⟩

omit [IsGalois F K] in
/-- A torsion class of `Ȳ_+` is killed by a positive integer. -/
theorem exists_nsmul_mem_augmentationImage {Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (y : YbarPlusTor (K := K) q) {ybar : Ylat F K Sbar}
    (hy : YbarPlus.mk q ybar = y.val) :
    ∃ k : ℕ, 0 < k ∧ (k : ℤ) • ybar ∈ augmentationImage (K := K) q := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff y.val).mp y.property
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hy' : Submodule.Quotient.mk ybar = y.val := hy
  have h1 : (a : ℤ) • ybar ∈ augmentationImage (K := K) q := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hy']
    exact ha
  refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  rcases Int.natAbs_eq (a : ℤ) with h | h
  · rw [← h]
    exact h1
  · rw [show ((a : ℤ).natAbs : ℤ) = -(a : ℤ) by omega, neg_smul]
    exact Submodule.neg_mem _ h1

/-- An open normal subgroup of `Γ` acting trivially on `X_*(U)`, for a torus `U`. -/
theorem exists_openNormalSubgroup_fixing [IsSepClosure F K]
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsTorus U.toGrp) :
    ∃ N : OpenNormalSubgroup (K ≃ₐ[F] K), ∀ σ : K ≃ₐ[F] K, σ ∈ (N : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K U, LocalDuality.torusAction F K U σ m = m := by
  obtain ⟨L, hL⟩ := LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq F K
    U hU
  let N : OpenNormalSubgroup (K ≃ₐ[F] K) :=
    { toOpenSubgroup := ⟨L.toIntermediateField.fixingSubgroup,
        L.toIntermediateField.fixingSubgroup_isOpen⟩
      isNormal' := (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance }
  exact ⟨N, fun σ hσ m => hL σ hσ m⟩

/-- The level `(E/F, [E : F] k)` attached to the open normal subgroup `Gal(K/E)`. -/
def boundedLevel (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (k : ℕ+) : Level F K :=
  ⟨N, (⟨N, 1⟩ : Level F K).card * k⟩

theorem boundedLevel_order (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (k : ℕ+) :
    ((boundedLevel N k).order : ℕ) = Nat.card (boundedLevel N k).Quot * k := rfl

/-- Changing `λ` by `n m` does not change `levelHom λ`, since `Ψ_{n m}` kills
`R_{E/F}[n](K)`. -/
theorem levelHom_add_order_zsmul {i : Level F K} {a m : Ylat F K S} (ha : IsLevelNormZero i a)
    (h : IsLevelNormZero i (a + (i.order : ℤ) • m)) :
    levelHom i (a + (i.order : ℤ) • m) h = levelHom i a ha := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj i x)
  rw [levelHom_apply, levelHom_apply, ← hf, levelEvalU_mk, levelEvalU_mk, levelEval_add,
    levelEval_order_zsmul_eq_one, mul_one]

theorem levelHom_congr {i : Level F K} {a b : Ylat F K S} (h : a = b) (ha : IsLevelNormZero i a)
    (hb : IsLevelNormZero i b) : levelHom i a ha = levelHom i b hb := by
  subst h
  rfl

end Helpers

section Cocycle

variable [IsGalois F K] {W : UExtension F K} (D : W.SectionDatum)
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem levelCocycle_congr_lam {i : Level F K} {lam lam' : Ylat F K S} (h : lam = lam')
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hlam' : IsLevelFixed i lam') (hsum' : IsLevelNormZero i lam')
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (hZ' : ∀ x, levelHom i lam' hsum' x ∈ Z)
    {α : (K ≃ₐ[F] K) → LevelMaps i} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    levelCocycle D i lam hlam hsum Z hZ α hlc hα =
      levelCocycle D i lam' hlam' hsum' Z hZ' α hlc hα := by
  subst h
  rfl

/-- The class of `levelCocycle` is additive in `λ`. -/
theorem levelCocycle_mk_add {i : Level F K} {lam₁ lam₂ : Ylat F K S}
    (hlam₁ : IsLevelFixed i lam₁) (hsum₁ : IsLevelNormZero i lam₁)
    (hlam₂ : IsLevelFixed i lam₂) (hsum₂ : IsLevelNormZero i lam₂)
    (hlam : IsLevelFixed i (lam₁ + lam₂)) (hsum : IsLevelNormZero i (lam₁ + lam₂))
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ₁ : ∀ x, levelHom i lam₁ hsum₁ x ∈ Z) (hZ₂ : ∀ x, levelHom i lam₂ hsum₂ x ∈ Z)
    (hZ : ∀ x, levelHom i (lam₁ + lam₂) hsum x ∈ Z)
    {α : (K ≃ₐ[F] K) → LevelMaps i} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    RigidH1.mk W (levelCocycle D i (lam₁ + lam₂) hlam hsum Z hZ α hlc hα) =
      RigidH1.mk W (levelCocycle D i lam₁ hlam₁ hsum₁ Z hZ₁ α hlc hα) *
        RigidH1.mk W (levelCocycle D i lam₂ hlam₂ hsum₂ Z hZ₂ α hlc hα) := by
  have hφ : levelHom i (lam₁ + lam₂) hsum = levelHom i lam₁ hsum₁ * levelHom i lam₂ hsum₂ := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj i x)
    rw [MonoidHom.mul_apply, levelHom_apply, levelHom_apply, levelHom_apply, ← hf, levelEvalU_mk,
      levelEvalU_mk, levelEvalU_mk, levelEval_add]
  have hbb : (fun σ => levelEval i (lam₁ + lam₂) (α σ)) =
      (fun σ => levelEval i lam₁ (α σ)) * fun σ => levelEval i lam₂ (α σ) :=
    funext fun σ => levelEval_add i lam₁ lam₂ (α σ)
  exact sectionCocycle_mul D (levelInvariantHom i lam₁ hlam₁ hsum₁ Z hZ₁)
    (levelInvariantHom i lam₂ hlam₂ hsum₂ Z hZ₂) (levelInvariantHom i (lam₁ + lam₂) hlam hsum Z hZ)
    hφ hbb _ _ _ _ _ _

end Cocycle

section Datum

variable [IsGalois F K] {W : UExtension F K} (D : W.SectionDatum)

/-- The data from which `ι(y)` is built: a level `(E/F, n)` whose group `Gal(K/E)` acts
trivially on `Y`, a representative `ȳ` of `y`, an element `μ ∈ Y` with `N_{E/F} μ = 0` and
`q([E : F] μ) = n ȳ`, and a locally constant level splitting `α` at `(E/F, n)`. -/
structure IotaDatum (X : TorusObject F) (y : YbarPlusTor (K := K) X.q) where
  level : Level F K
  ybar : Ylat F K X.Sbar
  mu : Ylat F K X.S
  mk_ybar : YbarPlus.mk X.q ybar = y.val
  fixed : ∀ σ : K ≃ₐ[F] K, σ ∈ (level.subgroup : Subgroup (K ≃ₐ[F] K)) →
    ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m
  normZero : IsLevelNormZero level mu
  latticeMap_eq : latticeMap X.q (Nat.card level.Quot • mu) = (level.order : ℤ) • ybar
  splitting : (K ≃ₐ[F] K) → LevelMaps level
  isLocallyConstant : IsLocallyConstant splitting
  isLevelSplitting : D.IsLevelSplitting level splitting

namespace IotaDatum

variable {D} {X : TorusObject F} {y : YbarPlusTor (K := K) X.q} (d : IotaDatum D X y)

/-- `λ = [E : F] μ`. -/
def lam : Ylat F K X.S := Nat.card d.level.Quot • d.mu

theorem lam_def : d.lam = Nat.card d.level.Quot • d.mu := rfl

theorem isLevelFixed_mu : IsLevelFixed d.level d.mu := fun σ hσ => d.fixed σ hσ d.mu

theorem isLevelFixed_lam : IsLevelFixed d.level d.lam := fun σ hσ => d.fixed σ hσ d.lam

theorem isLevelNormZero_lam : IsLevelNormZero d.level d.lam :=
  isLevelNormZero_nsmul d.normZero _

theorem latticeMap_lam : latticeMap X.q d.lam = (d.level.order : ℤ) • d.ybar :=
  d.latticeMap_eq

theorem levelHom_mem (hX : X.IsValid K) (x : U F K) :
    levelHom d.level d.lam d.isLevelNormZero_lam x ∈ pointSubgroup K X.z :=
  levelHom_mem_pointSubgroup X hX d.level d.isLevelNormZero_lam d.latticeMap_lam x

/-- The rigid cocycle `x · s(σ) ↦ Ψ_λ(x) Ψ_λ(α(σ))` of the datum. -/
def cocycle (hX : X.IsValid K) :
    RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z) :=
  levelCocycle D d.level d.lam d.isLevelFixed_lam d.isLevelNormZero_lam (pointSubgroup K X.z)
    (d.levelHom_mem hX) d.splitting d.isLocallyConstant d.isLevelSplitting

/-- The class of the datum in `H¹(u → W, Z → S)`. -/
def toClass (hX : X.IsValid K) : SchemeRigidH1 W X.z := RigidH1.mk W (d.cocycle hX)

/-- The class of a datum can be computed at any higher level `(E'/F, m)`, with
`λ' = (m/n) λ` and any level splitting there. -/
theorem toClass_eq_levelCocycle (hX : X.IsValid K) {l : Level F K} (h : d.level ≤ l)
    {lam' : Ylat F K X.S} (hlam' : lam' = ((l.order : ℕ) / (d.level.order : ℕ)) • d.lam)
    (hfix' : IsLevelFixed l lam') (hsum' : IsLevelNormZero l lam')
    (hZ' : ∀ x, levelHom l lam' hsum' x ∈ pointSubgroup K X.z)
    {α : (K ≃ₐ[F] K) → LevelMaps l} (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting l α) :
    d.toClass hX = RigidH1.mk W (levelCocycle D l lam' hfix' hsum' _ hZ' α hlc hα) := by
  rw [levelCocycle_transition D h d.isLevelFixed_lam d.isLevelNormZero_lam hlam' hfix' hsum' _
    (d.levelHom_mem hX) hZ' hlc hα]
  exact levelCocycle_eq_of_splitting D d.isLevelFixed_mu d.normZero rfl d.isLevelFixed_lam
    d.isLevelNormZero_lam _ (d.levelHom_mem hX) d.isLocallyConstant d.isLevelSplitting
    (hlc.comp (transitionMaps h)) (isLevelSplitting_transitionMaps D h hα)

/-- The scaled element `(m/n) λ` at a higher level. -/
theorem isLevelNormZero_scaled {l : Level F K} (h : d.level ≤ l) :
    IsLevelNormZero l (((l.order : ℕ) / (d.level.order : ℕ)) • d.lam) :=
  isLevelNormZero_nsmul (isLevelNormZero_of_le h d.isLevelFixed_lam d.isLevelNormZero_lam) _

theorem latticeMap_scaled {l : Level F K} (h : d.level ≤ l) :
    latticeMap X.q (((l.order : ℕ) / (d.level.order : ℕ)) • d.lam) = (l.order : ℤ) • d.ybar := by
  rw [map_nsmul, d.latticeMap_lam, order_div_smul h]

theorem isLevelFixed_scaled {l : Level F K} (h : d.level ≤ l) :
    IsLevelFixed l (((l.order : ℕ) / (d.level.order : ℕ)) • d.lam) :=
  fun σ hσ => d.fixed σ (h.1 hσ) _

/-- Two representatives of `y` differ by `q(m)` with `m ∈ I Y`. -/
theorem exists_sub_eq (d' : IotaDatum D X y) :
    ∃ m ∈ Submodule.span ℤ {x : Ylat F K X.S | ∃ (τ : K ≃ₐ[F] K) (v : Ylat F K X.S),
        x = LocalDuality.torusAction F K X.S τ v - v},
      latticeMap X.q m = d'.ybar - d.ybar := by
  have h : d'.ybar - d.ybar ∈ augmentationImage (K := K) X.q :=
    (Submodule.Quotient.eq _).mp (d'.mk_ybar.trans d.mk_ybar.symm)
  rw [augmentationImage_eq_map] at h
  exact h

/-- **Well-definedness.** Any two data for `y` give the same class. -/
theorem toClass_eq [IsSepClosure F K] [CharZero F]
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    (hX : X.IsValid K) (d' : IotaDatum D X y) : d.toClass hX = d'.toClass hX := by
  have h₁ := Level.le_sup_left d.level d'.level
  have h₂ := Level.le_sup_right d.level d'.level
  obtain ⟨α, hlc, hα⟩ := hspl (d.level.sup d'.level)
  have hY : ∀ σ : K ≃ₐ[F] K, σ ∈ ((d.level.sup d'.level).subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m :=
    fun σ hσ m => d.fixed σ (h₁.1 hσ) m
  rw [d.toClass_eq_levelCocycle hX h₁ rfl (d.isLevelFixed_scaled h₁) (d.isLevelNormZero_scaled h₁)
      (levelHom_mem_pointSubgroup X hX _ _ (d.latticeMap_scaled h₁)) hlc hα,
    d'.toClass_eq_levelCocycle hX h₂ rfl (d'.isLevelFixed_scaled h₂)
      (d'.isLevelNormZero_scaled h₂)
      (levelHom_mem_pointSubgroup X hX _ _ (d'.latticeMap_scaled h₂)) hlc hα]
  obtain ⟨m, hm, hqm⟩ := d.exists_sub_eq d'
  have hlam : (((d.level.sup d'.level).order : ℕ) / (d'.level.order : ℕ)) • d'.lam =
      (((d.level.sup d'.level).order : ℕ) / (d.level.order : ℕ)) • d.lam +
        ((d.level.sup d'.level).order : ℤ) • m := by
    apply hX.latticeMap_injective
    rw [map_add, map_zsmul, d.latticeMap_scaled h₁, d'.latticeMap_scaled h₂, hqm, smul_sub]
    abel
  exact levelCocycle_eq_of_sub D hY hm hlam _ _ _ _ _ _ _ hlc hα

end IotaDatum

/-- Every representative `ȳ` of `y` is part of a datum whose level lies below any given open
normal subgroup. -/
theorem exists_iotaDatum [IsSepClosure F K] [CharZero F]
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q)
    {ybar : Ylat F K X.Sbar} (hy : YbarPlus.mk X.q ybar = y.val)
    (H : OpenNormalSubgroup (K ≃ₐ[F] K)) :
    ∃ d : IotaDatum D X y, d.ybar = ybar ∧
      (d.level.subgroup : Subgroup (K ≃ₐ[F] K)) ≤ H := by
  obtain ⟨k, hk0, hmem⟩ := exists_nsmul_mem_augmentationImage X.q y hy
  obtain ⟨N₁, hN₁⟩ := exists_openNormalSubgroup_fixing (K := K) X.S hX.isTorus
  obtain ⟨N₂, hN₂⟩ := exists_openNormalSubgroup_fixing (K := K) X.Sbar hX.isTorus_bar
  obtain ⟨lam0, hlam0⟩ := augmentationImage_le_range X.q hmem
  obtain ⟨kp, hkp⟩ : ∃ kp : ℕ+, (kp : ℕ) = k := ⟨⟨k, hk0⟩, rfl⟩
  have hmemi : ∀ σ : K ≃ₐ[F] K,
      σ ∈ ((boundedLevel (H ⊓ N₁ ⊓ N₂) kp : Level F K).subgroup :
        Subgroup (K ≃ₐ[F] K)) →
      σ ∈ (H : Subgroup (K ≃ₐ[F] K)) ∧ σ ∈ (N₁ : Subgroup (K ≃ₐ[F] K)) ∧
        σ ∈ (N₂ : Subgroup (K ≃ₐ[F] K)) :=
    fun σ hσ => ⟨hσ.1.1, hσ.1.2, hσ.2⟩
  have hnorm : ∑ τ : (boundedLevel (H ⊓ N₁ ⊓ N₂) kp : Level F K).Quot,
      LocalDuality.torusAction F K X.Sbar (Quotient.out τ) ybar = 0 := by
    have h0 := norm_eq_zero_of_mem (i := boundedLevel (H ⊓ N₁ ⊓ N₂) kp) X.q
      (fun σ hσ m => hN₂ σ (hmemi σ hσ).2.2 m) _ hmem
    simp only [map_zsmul, ← Finset.smul_sum] at h0
    exact ylat_smul_injective hX.isTorus_bar (n := (k : ℤ)) (by exact_mod_cast hk0.ne')
      (h0.trans (smul_zero _).symm)
  obtain ⟨α, hlc, hα⟩ := hspl (boundedLevel (H ⊓ N₁ ⊓ N₂) kp)
  refine ⟨⟨boundedLevel (H ⊓ N₁ ⊓ N₂) kp, ybar, lam0, hy,
    fun σ hσ m => hN₁ σ (hmemi σ hσ).2.1 m, ?_, ?_, α, hlc, hα⟩, rfl,
    fun σ hσ => (hmemi σ hσ).1⟩
  · unfold IsLevelNormZero
    apply hX.latticeMap_injective
    rw [map_sum, map_zero]
    simp only [← torusAction_latticeMap, hlam0, map_zsmul, ← Finset.smul_sum, hnorm, smul_zero]
  · rw [map_nsmul, hlam0, ← natCast_zsmul, smul_smul, boundedLevel_order, ← hkp, Nat.cast_mul]

theorem nonempty_iotaDatum [IsSepClosure F K] [CharZero F]
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q) :
    Nonempty (IotaDatum D X y) := by
  obtain ⟨ybar, hy⟩ := Submodule.Quotient.mk_surjective _ y.val
  obtain ⟨d, -, -⟩ := exists_iotaDatum D hspl hX y (ybar := ybar) hy Level.base.subgroup
  exact ⟨d⟩

/-- Kaletha's map `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)`: the class of any datum. -/
def iotaMap [IsSepClosure F K] [CharZero F]
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    (X : TorusObject F) (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q) : SchemeRigidH1 W X.z :=
  (Classical.choice (nonempty_iotaDatum D hspl hX y)).toClass hX

theorem iotaMap_eq [IsSepClosure F K] [CharZero F]
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) {y : YbarPlusTor (K := K) X.q}
    (d : IotaDatum D X y) : iotaMap D hspl X hX y = d.toClass hX :=
  IotaDatum.toClass_eq (Classical.choice (nonempty_iotaDatum D hspl hX y)) hspl hX d

end Datum

end Langlands.Endoscopy.Rigid
