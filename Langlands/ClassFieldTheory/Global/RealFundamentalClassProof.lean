import Langlands.ClassFieldTheory.Global.RealFundamentalClass
import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.ClassFieldTheory.Global.IdeleClassGaloisDescentProof
import Langlands.ClassFieldTheory.Global.IdeleClassNormGaloisProductProof
import Langlands.ClassFieldTheory.Global.ClassExtension

/-! # The restricted global fundamental class at a real decomposition group -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global

open NumberField FundamentalClass Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u v

attribute [local instance] relativeIdeleClassAction

/-- The idèle class of a one-place idèle at an infinite place corresponds, under the
comparison with Mathlib's idèle class group, to Mathlib's one-place class map. -/
theorem nyllIdeleClassEquiv_infinitePlaceIdeleClass (K : Type u) [Field K] [NumberField K]
    (v : InfinitePlace K) (x : v.Completionˣ) :
    Artin.nyllIdeleClassEquiv K (_root_.IdeleGroup.infinitePlaceIdeleClass v x) =
      NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v x := by
  classical
  rw [Artin.nyllIdeleClassEquiv_apply]
  change QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
      (_root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.infinitePlaceIdele v x)) =
    QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
      (NumberField.IdeleGroup.ofCompletion (𝓞 K) K v x)
  congr 1
  apply Units.ext
  apply Prod.ext
  · funext w
    change ((_root_.IdeleGroup.infiniteComponent w (_root_.IdeleGroup.infinitePlaceIdele v x) :
        w.Completionˣ) : w.Completion) =
      NumberField.InfiniteAdeleRing.ofCompletion v (x : v.Completion) w
    rw [NumberField.InfiniteAdeleRing.ofCompletion_apply]
    by_cases hw : w = v
    · subst hw
      rw [_root_.IdeleGroup.infinitePlaceIdele_infiniteComponent_same]
      simp
    · rw [_root_.IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne v w x hw]
      simp [hw]
  · change ((_root_.IdeleGroup.finiteEquivFiniteAdeleUnits (K := K) 1 :
        (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ) : IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) = 1
    rw [map_one, Units.val_one]

/-- At a real place of `K` ramified in the quadratic extension `L`, the sign class
`[-1]_v` is not an idèle-class norm from `L`. -/
theorem ofCompletion_neg_one_not_mem_range_ideleClassNorm {K L : Type u} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (v : InfinitePlace K) (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v (-1) ∉
      (Langlands.Global.AdelicFunctoriality.ideleClassNorm (K := K) (L := L)).toMonoidHom.range := by
  intro h
  rw [← Artin.arithmeticFiniteArtin_ker_ideleClassNorm, MonoidHom.mem_ker,
    ← nyllIdeleClassEquiv_infinitePlaceIdeleClass, Artin.arithmeticFiniteArtin_apply,
    ContinuousMulEquiv.symm_apply_apply] at h
  have h2 : quadraticIdeleNormObstruction K L
      (_root_.IdeleGroup.infinitePlaceIdele v (-1)) = 1 := h
  have h3 := quadraticIdeleNormSign_infinitePlaceIdele_neg_one K L v hv
  rw [quadraticIdeleNormSign, MonoidHom.comp_apply, h2, map_one] at h3
  norm_num at h3

/-- If `w` is the only infinite place of `E` above its restriction to `K`, the
idèle-class inclusion carries `[-1]` at the restricted place to `[-1]_w`. -/
theorem ideleClassInclusion_ofCompletion_neg_one {K E : Type u} [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] (w : InfinitePlace E)
    (huniq : ∀ p : InfinitePlace E,
      p.comap (algebraMap K E) = w.comap (algebraMap K E) → p = w) :
    ideleClassInclusion (K := K) (L := E)
        (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K (w.comap (algebraMap K E)) (-1)) =
      NumberField.IdeleClassGroup.ofCompletion (𝓞 E) E w (-1) := by
  classical
  change ideleClassInclusion (K := K) (L := E)
      (QuotientGroup.mk (NumberField.IdeleGroup.ofCompletion (𝓞 K) K _ (-1))) =
    QuotientGroup.mk (NumberField.IdeleGroup.ofCompletion (𝓞 E) E w (-1))
  rw [ideleClassInclusion_mk]
  congr 1
  apply Units.ext
  rw [ideleInclusion_val]
  apply Prod.ext
  · funext p
    rw [adeleInclusion_infinite_apply]
    by_cases hp : p = w
    · subst hp
      simp [NumberField.InfiniteAdeleRing.ofCompletion_apply]
    · have hne : p.comap (algebraMap K E) ≠ w.comap (algebraMap K E) :=
        fun h => hp (huniq p h)
      simp [NumberField.InfiniteAdeleRing.ofCompletion_apply, hp, hne]
  · change finiteAdeleInclusion (K := K) (L := E) 1 = 1
    exact map_one _

private theorem comm_identity {G : Type*} [CommGroup G] (x y p q r : G) :
    x * p * r = x * y⁻¹ * (p * q⁻¹) * (y * q * r) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- On a group `{1, τ}` of order two, the function equal to a `τ`-fixed element `a` at
`(τ, τ)` and to `1` elsewhere is a multiplicative 2-cocycle. -/
private theorem isMulCocycle₂_sign {G A : Type*} [Group G] [CommGroup A]
    [MulDistribMulAction G A] [DecidableEq G] (τ : G) (hτ1 : τ ≠ 1)
    (hG : ∀ g : G, g = 1 ∨ g = τ) (hττ : τ * τ = 1) (a : A) (ha : τ • a = a) :
    groupCohomology.IsMulCocycle₂
      (fun gh : G × G => if gh.1 = τ ∧ gh.2 = τ then a else 1) := by
  have hτ1' : (1 : G) ≠ τ := Ne.symm hτ1
  intro g h j
  rcases hG g with rfl | rfl <;> rcases hG h with rfl | rfl <;>
    rcases hG j with rfl | rfl <;> simp [hττ, hτ1', ha]

/-- The constant function `1` is a multiplicative 2-cocycle. -/
private theorem isMulCocycle₂_one {G A : Type*} [Group G] [CommGroup A]
    [MulDistribMulAction G A] :
    groupCohomology.IsMulCocycle₂ (fun _ : G × G => (1 : A)) := by
  intro g h j
  simp

/-- If a cochain `b` relates two normalized 2-cocycles `c` and `d` on a group, and
`τ * τ = 1`, then `c (τ, τ) = b τ · τ(b τ) · d (τ, τ)`; the action is given as a function
`act` fixing everything at `1`. -/
private theorem cochain_eval {G A : Type*} [Group G] [CommGroup A]
    (act : G → A → A) (hact : ∀ x, act 1 x = x) (τ : G) (hττ : τ * τ = 1)
    (c d : G × G → A) (hc : c (1, 1) = 1) (hd : d (1, 1) = 1) (b : G → A)
    (hb : ∀ g h : G, c (g, h) * b (g * h) = b g * act g (b h) * d (g, h)) :
    c (τ, τ) = b τ * act τ (b τ) * d (τ, τ) := by
  have h1 := hb 1 1
  rw [hc, hd, mul_one (1 : G), hact, one_mul, mul_one] at h1
  have hb1 : b 1 = 1 := mul_left_cancel (h1.symm.trans (mul_one (b 1)).symm)
  have h2 := hb τ τ
  rw [hττ, hb1, mul_one] at h2
  exact h2

/-- Changing a coboundary witness `b₀` by `bσ⁻¹` trades the factor `y'σ` for `yσ`. -/
private theorem eq_mul_inv_mul_map_mul {A : Type*} [CommGroup A] (φ : A ≃* A)
    {a b₀ bσ yσ y'σ : A} (hb₀ : a = b₀ * φ b₀ * y'σ) (hbσ : yσ = bσ * φ bσ * y'σ) :
    a = b₀ * bσ⁻¹ * φ (b₀ * bσ⁻¹) * yσ := by
  subst hb₀ hbσ
  rw [map_mul, map_inv]
  exact comm_identity _ _ _ _ _

/-- For a group of order two `{1, τ}` and a `τ`-fixed class `a` which is not of the
form `b · τ(b)`, every cocycle representing a generator of order two of the
second cohomology takes the value `a` at `(τ, τ)` up to such a coboundary. -/
theorem exists_eq_mul_aut_mul_of_sign {K : Type u} {E : Type v} [Field K] [Field E]
    [NumberField E] [Algebra K E] (τ : E ≃ₐ[K] E) (hτ1 : τ ≠ 1)
    (hG : ∀ g : E ≃ₐ[K] E, g = 1 ∨ g = τ) (hττ : τ * τ = 1)
    (a : NumberField.IdeleClassGroup (𝓞 E) E) (ha : relativeIdeleClassAut K E τ a = a)
    (hnorm : ∀ b : NumberField.IdeleClassGroup (𝓞 E) E,
      a ≠ b * relativeIdeleClassAut K E τ b)
    (u : relativeIdeleClassCohomology K E 2) (hu : addOrderOf u = 2)
    (hgen : AddSubgroup.zmultiples u = ⊤)
    (y : RelativeIdeleCocycle K E) (hy : y.cohomologyClass = u) :
    ∃ b : NumberField.IdeleClassGroup (𝓞 E) E,
      a = b * relativeIdeleClassAut K E τ b * y (τ, τ) := by
  classical
  have hτ1' : (1 : E ≃ₐ[K] E) ≠ τ := Ne.symm hτ1
  have hsmul : τ • a = a := ha
  let f : (E ≃ₐ[K] E) × (E ≃ₐ[K] E) → NumberField.IdeleClassGroup (𝓞 E) E :=
    fun gh => if gh.1 = τ ∧ gh.2 = τ then a else 1
  have hf : groupCohomology.IsMulCocycle₂ f := isMulCocycle₂_sign τ hτ1 hG hττ a hsmul
  let s : RelativeIdeleCocycle K E := ⟨f, hf, by simp [f, hτ1']⟩
  have hsττ : s (τ, τ) = a := by simp [s, f]
  let one : RelativeIdeleCocycle K E := ⟨fun _ => 1, isMulCocycle₂_one, rfl⟩
  have hone : one.cohomologyClass = 0 := by
    have h0 : NormalizedTwoCocycle.toCocycle₂ one = 0 := rfl
    change groupCohomology.H2π _ (NormalizedTwoCocycle.toCocycle₂ one) = 0
    rw [h0, map_zero]
  have hs0 : s.cohomologyClass ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ :=
      RelativeIdeleCocycle.exists_cochain_of_cohomologyClass_eq (h0.trans hone.symm)
    have h2 : s (τ, τ) = b τ * τ • b τ * one (τ, τ) :=
      cochain_eval (fun g x => g • x) (fun x => one_smul _ x) τ hττ s.toFun one.toFun
        s.normalized one.normalized b hb
    exact hnorm (b τ)
      (hsττ.symm.trans (h2.trans (mul_one (b τ * relativeIdeleClassAut K E τ (b τ)))))
  have hsu : s.cohomologyClass = u := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hgen ▸ AddSubgroup.mem_top s.cohomologyClass)
    rw [← hn, ← mod_addOrderOf_zsmul, hu, Nat.cast_ofNat] at hs0 ⊢
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [h] at hs0 ⊢
    · simp at hs0
    · simp
  obtain ⟨b, hb⟩ := RelativeIdeleCocycle.exists_cochain_of_cohomologyClass_eq (hsu.trans hy.symm)
  have h2 : s (τ, τ) = b τ * τ • b τ * y (τ, τ) :=
    cochain_eval (fun g x => g • x) (fun x => one_smul _ x) τ hττ s.toFun y.toFun
      s.normalized y.normalized b hb
  exact ⟨b τ, hsττ.symm.trans h2⟩

/-- At a complex place with nontrivial conjugation over the base, the restricted
fundamental class is represented by the single-place sign cocycle. -/
theorem realFundamentalClassStatement : RealFundamentalClassStatement.{u} := by
  intro c hgen hres F E _ _ _ _ _ _ w σ hσ hσ1 y hy
  classical
  have hσσ : σ * σ = 1 := Reciprocity.conjugation_mul_self w hσ
  have hord : orderOf σ = 2 := orderOf_eq_prime (by rw [sq]; exact hσσ) hσ1
  set K : IntermediateField F E := IntermediateField.fixedField (Subgroup.zpowers σ) with hK
  have : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  have hfin : Module.finrank K E = 2 := by
    rw [hK, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord]
  obtain ⟨σK, hσK⟩ : ∃ σK : E ≃ₐ[K] E, σK.toRingEquiv = σ.toRingEquiv :=
    ⟨{ σ.toRingEquiv with
        commutes' := fun r =>
          (IntermediateField.mem_fixedField_iff _ _).1 r.2 σ (Subgroup.mem_zpowers σ) }, rfl⟩
  have hfun : ∀ x, σK x = σ x := fun x => congrArg (fun e : E ≃+* E => e x) hσK
  have hrs : σK.restrictScalars F = σ := AlgEquiv.ext hfun
  have hrs1 : (1 : E ≃ₐ[K] E).restrictScalars F = 1 := AlgEquiv.ext fun _ => rfl
  have hσK1 : σK ≠ 1 := by
    intro h
    apply hσ1
    rw [← hrs, h, hrs1]
  have hσKσK : σK * σK = 1 := by
    ext x
    rw [AlgEquiv.mul_apply, hfun, hfun, ← AlgEquiv.mul_apply, hσσ, AlgEquiv.one_apply,
      AlgEquiv.one_apply]
  have hG : ∀ τ : E ≃ₐ[K] E, τ = 1 ∨ τ = σK := by
    intro τ
    have hmem : τ.restrictScalars F ∈ Subgroup.zpowers σ := by
      rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers σ), ← hK]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => τ.commutes ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have hk2 : σ ^ (k % 2) = τ.restrictScalars F := by
      rw [← hk, ← zpow_mod_orderOf σ k, hord]
      rfl
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] at hk2
    · left
      ext x
      simpa using (congrArg (fun e : E ≃ₐ[F] E => e x) hk2).symm
    · right
      ext x
      rw [hfun]
      simpa using (congrArg (fun e : E ≃ₐ[F] E => e x) hk2).symm
  have hσKconj : ComplexEmbedding.IsConj w.embedding σK := by
    have h : (σK : E →+* E) = (σ : E →+* E) := RingHom.ext hfun
    unfold ComplexEmbedding.IsConj
    rw [h]
    exact hσ
  have hσKw : σK • w = w := by
    have h := (InfinitePlace.mem_stabilizer_mk_iff w.embedding σK).2 (Or.inr hσKconj)
    rw [InfinitePlace.mk_embedding] at h
    exact MulAction.mem_stabilizer_iff.1 h
  have hwfix : ∀ τ : E ≃ₐ[K] E, τ • w = w := by
    intro τ
    rcases hG τ with rfl | rfl
    · exact one_smul _ _
    · exact hσKw
  have huniq : ∀ p : InfinitePlace E,
      p.comap (algebraMap K E) = w.comap (algebraMap K E) → p = w := by
    intro p hp
    obtain ⟨τ, hτ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hp.symm
    rw [← hτ, hwfix]
  have : Algebra.IsQuadraticExtension K E := ⟨hfin⟩
  have : IsAbelianGalois K E :=
    { is_comm := ⟨fun x y => by
        rcases hG x with rfl | rfl <;> rcases hG y with rfl | rfl <;> simp⟩ }
  have hram : (chosenInfinitePlaceAbove (L := E) (w.comap (algebraMap K E))).IsRamified K := by
    rw [huniq _ (chosenInfinitePlaceAbove_comap _)]
    intro hunr
    rw [← InfinitePlace.mk_embedding w] at hunr
    exact hσK1 (hσKconj.isUnramified_mk_iff.1 hunr)
  have hincl := ideleClassInclusion_ofCompletion_neg_one (K := K) w huniq
  have ha : relativeIdeleClassAut K E σK
      (NumberField.IdeleClassGroup.ofCompletion (𝓞 E) E w (-1)) =
      NumberField.IdeleClassGroup.ofCompletion (𝓞 E) E w (-1) := by
    rw [← hincl]
    exact ((ideleClassGaloisDescent K E).2 _).2 ⟨_, rfl⟩ σK
  have hnorm : ∀ b : NumberField.IdeleClassGroup (𝓞 E) E,
      NumberField.IdeleClassGroup.ofCompletion (𝓞 E) E w (-1) ≠
        b * relativeIdeleClassAut K E σK b := by
    intro b hb
    letI : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
    have hprod := ideleClassNormGaloisProduct K E b
    have huniv : (Finset.univ : Finset (E ≃ₐ[K] E)) = {1, σK} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hG τ
    rw [huniv, Finset.prod_pair hσK1.symm, map_one, MulAut.one_apply, ← hb, ← hincl] at hprod
    apply ofCompletion_neg_one_not_mem_range_ideleClassNorm (K := K) (L := E)
      (w.comap (algebraMap K E)) hram
    exact MonoidHom.mem_range.2 ⟨b, (ideleClassGaloisDescent K E).1 hprod⟩
  obtain ⟨y', hy'⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (c K E)
  obtain ⟨b, hb⟩ := hres F K E y y' hy hy'
  obtain ⟨b₀, hb₀⟩ := exists_eq_mul_aut_mul_of_sign σK hσK1 hG hσKσK _ ha hnorm (c K E)
    (by rw [(hgen K E).1, hfin]) (hgen K E).2 y' hy'
  have hbσ : y (σK.restrictScalars F, σK.restrictScalars F) =
      b σK * relativeIdeleClassAut K E σK (b σK) * y' (σK, σK) :=
    cochain_eval (fun g x => relativeIdeleClassAut K E g x) (fun x => one_smul (E ≃ₐ[K] E) x)
      σK hσKσK (fun gh => y (gh.1.restrictScalars F, gh.2.restrictScalars F)) y'.toFun
      (by
        show y ((1 : E ≃ₐ[K] E).restrictScalars F, (1 : E ≃ₐ[K] E).restrictScalars F) = 1
        rw [hrs1]
        exact y.normalized)
      y'.normalized b hb
  rw [hrs] at hbσ
  have haut : relativeIdeleClassAut F E σ = relativeIdeleClassAut K E σK := by
    change (ideleClassEquiv σ.toRingEquiv).toMulEquiv =
      (ideleClassEquiv σK.toRingEquiv).toMulEquiv
    rw [hσK]
  refine ⟨b₀ * (b σK)⁻¹, ?_⟩
  rw [haut]
  exact eq_mul_inv_mul_map_mul (A := NumberField.IdeleClassGroup (𝓞 E) E)
    (relativeIdeleClassAut K E σK) hb₀ hbσ

end Langlands.ClassFieldTheory.Global
