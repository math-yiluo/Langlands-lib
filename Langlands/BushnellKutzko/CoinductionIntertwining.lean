import Langlands.Representation.Clifford.Coinduction
import Langlands.Weil.Representation.InductionDual
import Langlands.Weil.Representation.Induction
import Langlands.BushnellKutzko.RepresentationIntertwining

/-!
# Intertwining of coinduced representations of subgroups
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.Clifford Langlands.FiniteRepresentation.Induction

universe uG uW uW' uW₁ uW₁' uW₂ uW₂'

variable {G : Type uG} [Group G] {K U : Subgroup G} (hKU : K ≤ U)
variable {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W)

/-- The representation of `K` regarded as a representation of `K ∩ U = K` inside `U`. -/
abbrev subgroupOfRep : Representation ℂ (K.subgroupOf U) W :=
  ρ.comp (Subgroup.subgroupOfEquivOfLe hKU).toMonoidHom

/-- The representation of `U` coinduced from a representation of a subgroup `K ≤ U`. -/
abbrev coindOfLe : Representation ℂ U (coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ)) :=
  Representation.coind (K.subgroupOf U).subtype (subgroupOfRep hKU ρ)

variable {hKU ρ}

theorem coindOfLe_apply_apply (u : U) (f : coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ))
    (x : U) : (coindOfLe hKU ρ u f).1 x = f.1 (x * u) :=
  rfl

theorem coindV_apply_mul (f : coindV (K.subgroupOf U).subtype (subgroupOfRep hKU ρ)) (k : K)
    (x : U) : f.1 (⟨k, hKU k.2⟩ * x) = ρ k (f.1 x) :=
  f.2 ⟨⟨k, hKU k.2⟩, k.2⟩ x

theorem coindOfLe_extendByZero (k : K) (w : W) :
    coindOfLe hKU ρ ⟨k, hKU k.2⟩ (extendByZero (K.subgroupOf U) (subgroupOfRep hKU ρ) w) =
      extendByZero (K.subgroupOf U) (subgroupOfRep hKU ρ) (ρ k w) :=
  coind_extendByZero (θ := subgroupOfRep hKU ρ) ⟨⟨k, hKU k.2⟩, k.2⟩ w

/-- **Intertwining descends from a coinduced representation.** If `y` intertwines the
representation of `U` coinduced from `ρ` with itself, then some element of `U y U` intertwines
`ρ` with itself. -/
theorem exists_intertwines_of_intertwines_coindOfLe [(K.subgroupOf U).FiniteIndex] {y : G}
    (hy : Intertwines (coindOfLe hKU ρ) (coindOfLe hKU ρ) y) :
    ∃ a ∈ U, ∃ b ∈ U, Intertwines ρ ρ (a * y * b) := by
  classical
  set θ := subgroupOfRep hKU ρ
  set π := coindOfLe hKU ρ
  obtain ⟨Φ, hΦ⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, Φ F ≠ 0 := by
    by_contra! h
    exact hΦ (IntertwiningMap.ext (LinearMap.ext h))
  rw [← sum_coind_extendByZero F, map_sum] at hF
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
  set b : U := (q.out)⁻¹ with hb
  set w := F.1 q.out
  change Φ (π b (extendByZero _ θ w)) ≠ 0 at hq
  obtain ⟨a, ha⟩ : ∃ a : U, (Φ (π b (extendByZero _ θ w))).1 a ≠ 0 := by
    by_contra! h
    exact hq (Subtype.ext (funext h))
  refine ⟨(b : G)⁻¹, U.inv_mem b.2, (a : G)⁻¹, U.inv_mem a.2, ?_⟩
  set x : G := (b : G)⁻¹ * y * (a : G)⁻¹ with hx
  let S : W →ₗ[ℂ] W := (LinearMap.proj a).comp ((coindV _ θ).subtype.comp
    (Φ.toLinearMap.comp ((π b).comp (extendByZero _ θ))))
  have hS (v : W) : S v = (Φ (π b (extendByZero _ θ v))).1 a := rfl
  refine ⟨⟨S, fun h => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidHom.coe_comp]
    set k := intertwiningDomainConj K K x h
    have hk : (k : G) = x * h * x⁻¹ := rfl
    have hhK : ((h : G)) ∈ K := h.2.2
    set hK : K := intertwiningDomainIncl K K x h
    have hhK' : (hK : G) = h := rfl
    have hh'U : (a : G)⁻¹ * h * a ∈ U := U.mul_mem (U.mul_mem (U.inv_mem a.2) (hKU hhK)) a.2
    have hgen : ∀ g : G, y * ((a : G)⁻¹ * g * a) * y⁻¹ =
        b * (((b : G)⁻¹ * y * (a : G)⁻¹) * g * ((b : G)⁻¹ * y * (a : G)⁻¹)⁻¹) * (b : G)⁻¹ := by
      intro g
      group
    have hconj : y * ((a : G)⁻¹ * h * a) * y⁻¹ = b * k * (b : G)⁻¹ := by
      rw [hk]
      exact hgen h
    have hdU : y * ((a : G)⁻¹ * h * a) * y⁻¹ ∈ U := by
      rw [hconj]
      exact U.mul_mem (U.mul_mem b.2 (hKU k.2)) (U.inv_mem b.2)
    let d : intertwiningDomain U U y := ⟨(a : G)⁻¹ * h * a, hdU, hh'U⟩
    have hbk : b * (⟨k, hKU k.2⟩ : U) = intertwiningDomainConj U U y d * b := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, coe_intertwiningDomainConj]
      change (b : G) * k = y * ((a : G)⁻¹ * h * a) * y⁻¹ * b
      rw [hconj]
      group
    have hah : a * intertwiningDomainIncl U U y d = (⟨hK, hKU hK.2⟩ : U) * a := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, coe_intertwiningDomainIncl]
      change (a : G) * ((a : G)⁻¹ * h * a) = h * a
      group
    rw [hS, hS, ← coindOfLe_extendByZero, ← Module.End.mul_apply, ← map_mul, hbk, map_mul,
      Module.End.mul_apply]
    have h1 := IntertwiningMap.isIntertwining _ _ Φ d (π b (extendByZero _ θ v))
    change Φ (π (intertwiningDomainConj U U y d) (π b (extendByZero _ θ v))) =
      π (intertwiningDomainIncl U U y d) (Φ (π b (extendByZero _ θ v))) at h1
    rw [h1, coindOfLe_apply_apply, hah, coindV_apply_mul]
  · intro h0
    apply ha
    have h1 := congrArg (fun f : intertwiningSpace ρ ρ x => f w) h0
    simpa [hS] using h1

/-- **Intertwining lifts to a coinduced representation.** If `y` intertwines `ρ` with itself and
`y⁻¹ K y ∩ K` has finite index in `K`, then `y` intertwines the representation of `U` coinduced
from `ρ` with itself. -/
theorem intertwines_coindOfLe_of_intertwines {y : G}
    [hfin : ((intertwiningDomain K K y).subgroupOf K).FiniteIndex]
    (hy : Intertwines ρ ρ y) : Intertwines (coindOfLe hKU ρ) (coindOfLe hKU ρ) y := by
  classical
  set θ := subgroupOfRep hKU ρ
  set π := coindOfLe hKU ρ
  set D := (intertwiningDomain K K y).subgroupOf K
  have : Finite (Cosets D) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel D).symm
  let : Fintype (Cosets D) := Fintype.ofFinite _
  obtain ⟨S, hS⟩ := hy
  have hSd (d : intertwiningDomain K K y) (v : W) :
      S (ρ (intertwiningDomainConj K K y d) v) = ρ (intertwiningDomainIncl K K y d) (S v) :=
    IntertwiningMap.isIntertwining _ _ S d v
  let T : K → coindV (K.subgroupOf U).subtype θ → U → W := fun s F x =>
    if hx : y * s * x * y⁻¹ ∈ U then ρ s⁻¹ (S (F.1 ⟨_, hx⟩)) else 0
  -- invariance under the left action of `D`
  have hT_left (d : D) (s : K) (F : coindV (K.subgroupOf U).subtype θ) (x : U) :
      T (d * s) F x = T s F x := by
    have hdK : y * ((d : K) : G) * y⁻¹ ∈ K := d.2.1
    have heq : y * ((d * s : K) : G) * x * y⁻¹ =
        (y * ((d : K) : G) * y⁻¹) * (y * s * x * y⁻¹) := by
      simp only [Subgroup.coe_mul]
      group
    by_cases hx : y * s * x * y⁻¹ ∈ U
    · have hx' : y * ((d * s : K) : G) * x * y⁻¹ ∈ U := heq ▸ U.mul_mem (hKU hdK) hx
      simp only [T, hx, hx', ↓reduceDIte]
      let dd : intertwiningDomain K K y := ⟨(d : K), hdK, (d : K).2⟩
      let kd : K := ⟨_, hdK⟩
      have hsplit : (⟨_, hx'⟩ : U) = (⟨kd, hKU kd.2⟩ : U) * ⟨_, hx⟩ := Subtype.ext heq
      rw [hsplit, coindV_apply_mul]
      have := hSd dd (F.1 ⟨_, hx⟩)
      change S (ρ ⟨_, hdK⟩ (F.1 ⟨_, hx⟩)) = ρ (d : K) (S (F.1 ⟨_, hx⟩)) at this
      rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    · have hx' : y * ((d * s : K) : G) * x * y⁻¹ ∉ U := by
        intro h
        apply hx
        have := U.mul_mem (U.inv_mem (hKU hdK)) h
        rwa [heq, ← mul_assoc, inv_mul_cancel, one_mul] at this
      simp only [T, hx, hx', ↓reduceDIte]
  -- equivariance under `K`
  have hT_mul (s k : K) (F : coindV (K.subgroupOf U).subtype θ) (x : U) :
      T s F (⟨k, hKU k.2⟩ * x) = ρ k (T (s * k) F x) := by
    have heq : y * (s : G) * ((⟨k, hKU k.2⟩ * x : U) : G) * y⁻¹ =
        y * ((s * k : K) : G) * x * y⁻¹ := by
      simp only [Subgroup.coe_mul]
      group
    by_cases hx : y * ((s * k : K) : G) * x * y⁻¹ ∈ U
    · have hx' : y * (s : G) * ((⟨k, hKU k.2⟩ * x : U) : G) * y⁻¹ ∈ U := heq ▸ hx
      simp only [T, hx, hx', ↓reduceDIte]
      have hpt : (⟨_, hx'⟩ : U) = ⟨_, hx⟩ := Subtype.ext heq
      rw [hpt, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
    · have hx' : y * (s : G) * ((⟨k, hKU k.2⟩ * x : U) : G) * y⁻¹ ∉ U := heq ▸ hx
      simp only [T, hx, hx', ↓reduceDIte, map_zero]
  -- the sum over the cosets of `D`
  have hT_out (s : K) (F : coindV (K.subgroupOf U).subtype θ) (x : U) :
      T (coset D s).out F x = T s F x := by
    conv_rhs => rw [← factor_mul_out D s]
    rw [hT_left]
  let Φf : coindV (K.subgroupOf U).subtype θ → U → W := fun F x =>
    ∑ q : Cosets D, T q.out F x
  have hΦmem (F : coindV (K.subgroupOf U).subtype θ) :
      Φf F ∈ coindV (K.subgroupOf U).subtype θ := by
    intro k x
    set k' : K := Subgroup.subgroupOfEquivOfLe hKU k
    have hk : (K.subgroupOf U).subtype k = (⟨k', hKU k'.2⟩ : U) := rfl
    change ∑ q : Cosets D, T q.out F ((K.subgroupOf U).subtype k * x) =
      ρ k' (∑ q : Cosets D, T q.out F x)
    rw [hk, map_sum]
    simp only [hT_mul]
    calc ∑ q : Cosets D, ρ k' (T (q.out * k') F x)
        = ∑ q : Cosets D, ρ k' (T (cosetRightMul D k' q).out F x) :=
          Finset.sum_congr rfl fun q _ => by rw [cosetRightMul_apply, hT_out]
      _ = ∑ q : Cosets D, ρ k' (T q.out F x) :=
          Equiv.sum_comp (cosetRightMul D k') (fun q => ρ k' (T q.out F x))
  let Φl : coindV (K.subgroupOf U).subtype θ →ₗ[ℂ] coindV (K.subgroupOf U).subtype θ :=
    { toFun := fun F => ⟨Φf F, hΦmem F⟩
      map_add' := fun F F' => by
        apply Subtype.ext
        funext x
        simp only [Φf, T, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      map_smul' := fun c F => by
        apply Subtype.ext
        funext x
        simp only [Φf, T, Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp }
  have hΦl (F : coindV (K.subgroupOf U).subtype θ) (x : U) :
      (Φl F).1 x = ∑ q : Cosets D, T q.out F x := rfl
  -- right translation
  have hT_right (s : K) (F : coindV (K.subgroupOf U).subtype θ) (x : U)
      (d : intertwiningDomain U U y) :
      T s (π (intertwiningDomainConj U U y d) F) x = T s F (x * intertwiningDomainIncl U U y d) := by
    have hc : y * ((d : G)) * y⁻¹ ∈ U := d.2.1
    have heq : y * (s : G) * ((x * intertwiningDomainIncl U U y d : U) : G) * y⁻¹ =
        (y * s * x * y⁻¹) * (y * (d : G) * y⁻¹) := by
      simp only [Subgroup.coe_mul, coe_intertwiningDomainIncl]
      group
    by_cases hx : y * (s : G) * (x : G) * y⁻¹ ∈ U
    · have hx' : y * (s : G) * ((x * intertwiningDomainIncl U U y d : U) : G) * y⁻¹ ∈ U :=
        heq ▸ U.mul_mem hx hc
      simp only [T, hx, hx', ↓reduceDIte]
      congr 2
      change F.1 (⟨_, hx⟩ * intertwiningDomainConj U U y d) = _
      refine congrArg F.1 (Subtype.ext ?_)
      simp only [Subgroup.coe_mul, coe_intertwiningDomainConj]
      exact heq.symm
    · have hx' : y * (s : G) * ((x * intertwiningDomainIncl U U y d : U) : G) * y⁻¹ ∉ U := by
        intro h
        apply hx
        have := U.mul_mem h (U.inv_mem hc)
        rwa [heq, mul_inv_cancel_right] at this
      simp only [T, hx, hx', ↓reduceDIte]
  obtain ⟨w, hw⟩ : ∃ w, S w ≠ 0 := by
    by_contra! h
    exact hS (IntertwiningMap.ext (LinearMap.ext h))
  refine ⟨⟨Φl, fun d => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext x
    change (Φl (π (intertwiningDomainConj U U y d) F)).1 x =
      (π (intertwiningDomainIncl U U y d) (Φl F)).1 x
    rw [hΦl, coindOfLe_apply_apply, hΦl]
    exact Finset.sum_congr rfl fun q _ => hT_right _ _ _ _
  · intro h0
    apply hw
    have h1 := congrArg (fun f : intertwiningSpace (coindOfLe hKU ρ) (coindOfLe hKU ρ) y =>
      (f (extendByZero (K.subgroupOf U) θ w)).1 1) h0
    change (Φl (extendByZero (K.subgroupOf U) θ w)).1 1 = 0 at h1
    rw [hΦl, Finset.sum_eq_single (coset D 1)] at h1
    · rw [hT_out] at h1
      have h11 : y * ((1 : K) : G) * ((1 : U) : G) * y⁻¹ ∈ U := by simp
      simp only [T, h11, ↓reduceDIte] at h1
      have hpt : (⟨y * ((1 : K) : G) * ((1 : U) : G) * y⁻¹, h11⟩ : U) = 1 :=
        Subtype.ext (by simp)
      rw [hpt, extendByZero_apply_one, inv_one, map_one, Module.End.one_apply] at h1
      exact h1
    · intro q _ hq
      simp only [T]
      split_ifs with hx
      · rw [extendByZero_apply_of_not_mem, map_zero, map_zero]
        intro hmem
        apply hq
        rw [← coset_out D q]
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [one_mul]
        refine D.inv_mem ⟨?_, q.out.2⟩
        simpa [Subgroup.mem_subgroupOf] using hmem
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

section Dimension

variable {X : Type uW'} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- A representation coinduced from a finite-index subgroup of a finite-dimensional
representation is finite-dimensional. -/
theorem finiteDimensional_coindV (H : Subgroup U) [H.FiniteIndex] (σ : Representation ℂ H X) :
    FiniteDimensional ℂ (coindV H.subtype σ) :=
  FiniteRepresentation.finite_coindV H (FiniteRepresentation.of σ)

/-- The dimension of a coinduced representation is the index times the original dimension. -/
theorem finrank_coindV (H : Subgroup U) [H.FiniteIndex] (σ : Representation ℂ H X) :
    Module.finrank ℂ (coindV H.subtype σ) = H.index * Module.finrank ℂ X :=
  FiniteRepresentation.rank_induce H (FiniteRepresentation.of σ)

end Dimension

section Transport

variable {K₁ K₂ : Subgroup G} {W₁ : Type uW₁} {W₁' : Type uW₁'} {W₂ : Type uW₂} {W₂' : Type uW₂'}
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₁'] [Module ℂ W₁']
  [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₂'] [Module ℂ W₂']

/-- Intertwining is invariant under equivalence of the two representations. -/
theorem intertwines_of_equiv {ρ₁ : Representation ℂ K₁ W₁} {ρ₁' : Representation ℂ K₁ W₁'}
    {ρ₂ : Representation ℂ K₂ W₂} {ρ₂' : Representation ℂ K₂ W₂'} (E₁ : ρ₁.Equiv ρ₁')
    (E₂ : ρ₂.Equiv ρ₂') {y : G} (h : Intertwines ρ₁ ρ₂ y) : Intertwines ρ₁' ρ₂' y := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨E₂.toLinearMap ∘ₗ f.toLinearMap ∘ₗ E₁.symm.toLinearMap, fun d => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    change E₂ (f (E₁.symm (ρ₁' (intertwiningDomainConj K₁ K₂ y d) v))) =
      ρ₂' (intertwiningDomainIncl K₁ K₂ y d) (E₂ (f (E₁.symm v)))
    have h1 := IntertwiningMap.isIntertwining _ _ E₁.symm.toIntertwiningMap
      (intertwiningDomainConj K₁ K₂ y d) v
    have h2 := IntertwiningMap.isIntertwining _ _ f d (E₁.symm v)
    have h3 := IntertwiningMap.isIntertwining _ _ E₂.toIntertwiningMap
      (intertwiningDomainIncl K₁ K₂ y d) (f (E₁.symm v))
    simp only [Representation.Equiv.coe_toIntertwiningMap] at h1 h3
    change f (ρ₁ (intertwiningDomainConj K₁ K₂ y d) (E₁.symm v)) =
      ρ₂ (intertwiningDomainIncl K₁ K₂ y d) (f (E₁.symm v)) at h2
    rw [h1, h2, h3]
  · intro h0
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have h1 := congrArg (fun g : intertwiningSpace ρ₁' ρ₂' y => E₂.symm (g (E₁ v))) h0
    simpa using h1

/-- Intertwining of a representation of `K ≤ Γ`, regarded as a representation of a subgroup of
`Γ`, gives intertwining in the ambient group. -/
theorem intertwines_of_intertwines_subgroupOfRep {Γ K : Subgroup G} (hKΓ : K ≤ Γ)
    {ρ : Representation ℂ K W} {x : Γ}
    (h : Intertwines (subgroupOfRep hKΓ ρ) (subgroupOfRep hKΓ ρ) x) :
    Intertwines ρ ρ (x : G) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨f.toLinearMap, fun d => ?_⟩, fun h0 => hf ?_⟩
  · let d' : intertwiningDomain (K.subgroupOf Γ) (K.subgroupOf Γ) x :=
      ⟨⟨d, hKΓ d.2.2⟩, d.2.1, d.2.2⟩
    exact f.isIntertwining' d'
  · apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun
      (congrArg (fun g : intertwiningSpace ρ ρ (x : G) => g.toLinearMap) h0) v

end Transport

section Split

variable {Γ H : Subgroup G} {X : Type uW'} [AddCommGroup X] [Module ℂ X]

/-- A representation of `Γ` whose restriction to `U` is equivalent to the representation
coinduced from `σ` on `H ≤ U` contains `σ` on `H` as a direct summand: extension by zero gives
the inclusion and evaluation at `1` the retraction. -/
theorem exists_split_of_equiv_coindOfLe (hHU : H ≤ U) (hUΓ : U ≤ Γ) {σ : Representation ℂ H W}
    {π : Representation ℂ Γ X}
    (R : Representation.Equiv (π.comp (Subgroup.inclusion hUΓ)) (coindOfLe hHU σ)) :
    ∃ (i : (subgroupOfRep (hHU.trans hUΓ) σ).IntertwiningMap (π.comp (H.subgroupOf Γ).subtype))
      (p : Representation.IntertwiningMap (π.comp (H.subgroupOf Γ).subtype)
        (subgroupOfRep (hHU.trans hUΓ) σ)), ∀ v, p (i v) = v := by
  set θ := subgroupOfRep hHU σ
  have hu (h : H.subgroupOf Γ) : Subgroup.inclusion hUΓ
      ⟨(Subgroup.subgroupOfEquivOfLe (hHU.trans hUΓ) h : H),
        hHU (Subgroup.subgroupOfEquivOfLe (hHU.trans hUΓ) h).2⟩ = (H.subgroupOf Γ).subtype h :=
    rfl
  refine ⟨⟨R.symm.toLinearMap ∘ₗ extendByZero (H.subgroupOf U) θ, fun h => ?_⟩,
    ⟨(LinearMap.proj 1).comp ((coindV _ θ).subtype.comp R.toLinearMap), fun h => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    set h₀ : H := Subgroup.subgroupOfEquivOfLe (hHU.trans hUΓ) h
    change R.symm (extendByZero _ θ (σ h₀ v)) =
      π ((H.subgroupOf Γ).subtype h) (R.symm (extendByZero _ θ v))
    rw [← coindOfLe_extendByZero, ← hu]
    exact IntertwiningMap.isIntertwining _ _ R.symm.toIntertwiningMap _ _
  · apply LinearMap.ext
    intro f
    set h₀ : H := Subgroup.subgroupOfEquivOfLe (hHU.trans hUΓ) h
    change (R (π ((H.subgroupOf Γ).subtype h) f)).1 1 = σ h₀ ((R f).1 1)
    rw [← hu]
    have h1 := IntertwiningMap.isIntertwining _ _ R.toIntertwiningMap
      (⟨h₀, hHU h₀.2⟩ : U) f
    simp only [Representation.Equiv.coe_toIntertwiningMap] at h1
    change R (π (Subgroup.inclusion hUΓ ⟨h₀, hHU h₀.2⟩) f) = _ at h1
    rw [h1, coindOfLe_apply_apply, one_mul, ← mul_one (⟨h₀, hHU h₀.2⟩ : U), coindV_apply_mul]
  · intro v
    change (R (R.symm (extendByZero _ θ v))).1 1 = v
    rw [Representation.Equiv.apply_symm_apply, extendByZero_apply_one]

end Split

section Mackey

variable {Γ P Q : Subgroup G} {X : Type uW'} [AddCommGroup X] [Module ℂ X]

/-- **Mackey restriction for a single double coset.** If `Γ = P U` and `P ∩ U = Q`, the
restriction to `U` of the representation of `Γ` coinduced from `σ` on `P` is equivalent to the
representation of `U` coinduced from the restriction of `σ` to `Q`. The map restricts functions
from `Γ` to `U`. -/
def coindRestrictEquiv (hPΓ : P ≤ Γ) (hUΓ : U ≤ Γ) (hQP : Q ≤ P) (hQU : Q ≤ U)
    (hQ : ∀ x ∈ P, x ∈ U → x ∈ Q) (hΓ : ∀ γ ∈ Γ, ∃ p ∈ P, ∃ u ∈ U, γ = p * u)
    (σ : Representation ℂ P X) :
    Representation.Equiv ((coindOfLe hPΓ σ).comp (Subgroup.inclusion hUΓ))
      (coindOfLe hQU (σ.comp (Subgroup.inclusion hQP))) := by
  classical
  have hdec : ∀ γ : Γ, ∃ p : P, ∃ u : U, (γ : G) = p * u := fun γ => by
    obtain ⟨p, hp, u, hu, h⟩ := hΓ γ γ.2
    exact ⟨⟨p, hp⟩, ⟨u, hu⟩, h⟩
  choose pp uu hpu using hdec
  set σQ := σ.comp (Subgroup.inclusion hQP)
  -- well-definedness of the extension
  have hwd (g : coindV (Q.subgroupOf U).subtype (subgroupOfRep hQU σQ)) (p p' : P) (u u' : U)
      (h : (p : G) * u = p' * u') : σ p (g.1 u) = σ p' (g.1 u') := by
    have hcP : (p' : G)⁻¹ * p ∈ P := P.mul_mem (P.inv_mem p'.2) p.2
    have hcU : (p' : G)⁻¹ * p ∈ U := by
      have : (p' : G)⁻¹ * p = u' * (u : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
      rw [this]
      exact U.mul_mem u'.2 (U.inv_mem u.2)
    let c : Q := ⟨_, hQ _ hcP hcU⟩
    have hu' : u' = (⟨c, hQU c.2⟩ : U) * u := by
      apply Subtype.ext
      change (u' : G) = (p' : G)⁻¹ * p * u
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hu', coindV_apply_mul]
    change σ p (g.1 u) = σ p' (σ (Subgroup.inclusion hQP c) (g.1 u))
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    apply Subtype.ext
    change (p : G) = p' * ((p' : G)⁻¹ * p)
    group
  let ext (g : coindV (Q.subgroupOf U).subtype (subgroupOfRep hQU σQ)) :
      coindV (P.subgroupOf Γ).subtype (subgroupOfRep hPΓ σ) :=
    ⟨fun γ => σ (pp γ) (g.1 (uu γ)), by
      intro p γ
      set p₀ : P := Subgroup.subgroupOfEquivOfLe hPΓ p
      change σ (pp ((P.subgroupOf Γ).subtype p * γ)) (g.1 (uu ((P.subgroupOf Γ).subtype p * γ))) =
        σ p₀ (σ (pp γ) (g.1 (uu γ)))
      rw [← Module.End.mul_apply, ← map_mul]
      apply hwd
      rw [← hpu, Subgroup.coe_mul, hpu γ]
      simp only [Subgroup.coe_mul, mul_assoc]
      rfl⟩
  have hext (g : coindV (Q.subgroupOf U).subtype (subgroupOfRep hQU σQ)) (γ : Γ) (p : P) (u : U)
      (h : (γ : G) = p * u) : (ext g).1 γ = σ p (g.1 u) :=
    hwd g _ _ _ _ ((hpu γ).symm.trans h)
  let res (f : coindV (P.subgroupOf Γ).subtype (subgroupOfRep hPΓ σ)) :
      coindV (Q.subgroupOf U).subtype (subgroupOfRep hQU σQ) :=
    ⟨fun u => f.1 (Subgroup.inclusion hUΓ u), by
      intro q u
      set q₀ : Q := Subgroup.subgroupOfEquivOfLe hQU q
      have hq : Subgroup.inclusion hUΓ ((Q.subgroupOf U).subtype q * u) =
          (⟨Subgroup.inclusion hQP q₀, hPΓ (hQP q₀.2)⟩ : Γ) * Subgroup.inclusion hUΓ u :=
        Subtype.ext rfl
      change f.1 (Subgroup.inclusion hUΓ ((Q.subgroupOf U).subtype q * u)) =
        σ (Subgroup.inclusion hQP q₀) (f.1 (Subgroup.inclusion hUΓ u))
      rw [hq, coindV_apply_mul]⟩
  refine Representation.Equiv.mk
    { toFun := res
      invFun := ext
      map_add' := fun f f' => by apply Subtype.ext; rfl
      map_smul' := fun c f => by apply Subtype.ext; rfl
      left_inv := fun f => ?_
      right_inv := fun g => ?_ } fun u => ?_
  · apply Subtype.ext
    funext γ
    change σ (pp γ) (f.1 (Subgroup.inclusion hUΓ (uu γ))) = f.1 γ
    rw [← coindV_apply_mul]
    refine congrArg f.1 (Subtype.ext ?_)
    exact (hpu γ).symm
  · apply Subtype.ext
    funext u
    change (ext g).1 (Subgroup.inclusion hUΓ u) = g.1 u
    rw [hext g _ 1 u (by simp), map_one, Module.End.one_apply]
  · rfl

end Mackey

end Langlands.BushnellKutzko
