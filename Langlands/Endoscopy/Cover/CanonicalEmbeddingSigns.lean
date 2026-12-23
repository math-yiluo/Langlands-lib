import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction

/-! # Root signs on the dual torus and the sign identity behind the change of pinning -/

noncomputable section

open scoped Classical

namespace Langlands.Endoscopy.Cover.CanonicalEmbedding

open TransferFactor

section Signs

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y)

/-- The transport `t ↦ t ∘ ψ^∨` of a point of the dual torus `Hom(Y, ℂˣ)` by an automorphism `ψ`
of the root pairing, with `ψ^∨` its contravariant coweight map. -/
def autDual (ψ : P.Aut) : (Multiplicative Y →* ℂˣ) →* (Multiplicative Y →* ℂˣ) where
  toFun t := t.comp ψ.coweightMap.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem autDual_apply (ψ : P.Aut) (t : Multiplicative Y →* ℂˣ) (y : Y) :
    autDual P ψ t (Multiplicative.ofAdd y) = t (Multiplicative.ofAdd (ψ.coweightMap y)) := rfl

theorem autDual_mul (ψ ψ' : P.Aut) (t : Multiplicative Y →* ℂˣ) :
    autDual P (ψ * ψ') t = autDual P ψ (autDual P ψ' t) := rfl

theorem autDual_one (t : Multiplicative Y →* ℂˣ) : autDual P 1 t = t := rfl

theorem indexEquiv_mul_apply (ψ ψ' : P.Aut) (k : ι) :
    (ψ * ψ').indexEquiv k = ψ.indexEquiv (ψ'.indexEquiv k) := rfl

theorem indexEquiv_inv_apply (ψ : P.Aut) (k : ι) :
    (ψ⁻¹).indexEquiv k = ψ.indexEquiv.symm k := rfl

/-- The index of the negative of a root. -/
def negIdx (k : ι) : ι := P.reflectionPerm k k

theorem root_negIdx (k : ι) : P.root (negIdx P k) = -P.root k := by
  rw [negIdx, P.root_reflectionPerm, P.reflection_apply_self]

theorem negIdx_negIdx (k : ι) : negIdx P (negIdx P k) = k :=
  P.root.injective (by rw [root_negIdx, root_negIdx, neg_neg])

theorem indexEquiv_negIdx (ψ : P.Aut) (k : ι) :
    ψ.indexEquiv (negIdx P k) = negIdx P (ψ.indexEquiv k) := by
  apply P.root.injective
  rw [root_negIdx, RootPairing.Equiv.root_indexEquiv_eq_smul,
    RootPairing.Equiv.root_indexEquiv_eq_smul, root_negIdx, smul_neg]

/-- The sign `y ↦ (-1)^⟨α_k, y⟩` of the root `α_k`, the point `α_k(-1)` of the dual torus. -/
def rootSign (k : ι) : Multiplicative Y →* ℂˣ := tensorPoint P.toLinearMap (-1) (P.root k)

theorem rootSign_apply (k : ι) (y : Y) :
    rootSign P k (Multiplicative.ofAdd y) = (-1 : ℂˣ) ^ (P.toLinearMap (P.root k) y) := rfl

theorem rootSign_mul_self (k : ι) : rootSign P k * rootSign P k = 1 := by
  ext y
  change (rootSign P k (Multiplicative.ofAdd (Multiplicative.toAdd y)) *
    rootSign P k (Multiplicative.ofAdd (Multiplicative.toAdd y)) : ℂˣ).val = 1
  rw [rootSign_apply, ← zpow_add, ← two_mul, zpow_mul]
  simp

theorem rootSign_negIdx (k : ι) : rootSign P (negIdx P k) = rootSign P k := by
  ext y
  change (rootSign P _ (Multiplicative.ofAdd (Multiplicative.toAdd y)) : ℂˣ).val =
    (rootSign P k (Multiplicative.ofAdd (Multiplicative.toAdd y)) : ℂˣ).val
  rw [rootSign_apply, rootSign_apply, root_negIdx, map_neg, LinearMap.neg_apply, zpow_neg]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by rw [← zpow_add, ← two_mul, zpow_mul]; simp)

theorem autDual_rootSign (ψ : P.Aut) (k : ι) :
    autDual P ψ (rootSign P k) = rootSign P (ψ.indexEquiv k) := by
  ext y
  change (rootSign P k (Multiplicative.ofAdd (ψ.coweightMap (Multiplicative.toAdd y))) : ℂˣ).val =
    (rootSign P _ (Multiplicative.ofAdd (Multiplicative.toAdd y)) : ℂˣ).val
  have h : P.toLinearMap (P.root k) (ψ.coweightMap (Multiplicative.toAdd y)) =
      P.toLinearMap (P.root (ψ.indexEquiv k)) (Multiplicative.toAdd y) := by
    rw [← RootPairing.Equiv.coweightEquiv_apply, ← RootPairing.Equiv.toLinearMap_weightEquiv,
      RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply]
  rw [rootSign_apply, rootSign_apply, h]

theorem basePositive_root_iff (b : P.Base) (k : ι) :
    basePositive P b (P.root k) ↔ P.coroot k ∈ AddSubmonoid.closure (P.coroot '' b.support) := by
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [P.root.injective hi] at h
  · exact fun h => ⟨k, rfl, h⟩

/-- Positivity for a base is transported by an automorphism carrying the simple roots of one
base onto those of another. -/
theorem basePositive_transport (ψ : P.Aut) (b b' : P.Base)
    (hb : ∀ a, a ∈ b'.support ↔ ψ.indexEquiv a ∈ b.support) (k : ι) :
    basePositive P b' (P.root k) ↔ basePositive P b (P.root (ψ.indexEquiv k)) := by
  have hco : ∀ j, P.coroot (ψ.indexEquiv j) = ψ.coweightEquiv.symm (P.coroot j) := fun j => by
    rw [LinearEquiv.eq_symm_apply, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]
  have himg : ψ.coweightEquiv.symm '' (P.coroot '' b'.support) = P.coroot '' b.support := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨ψ.indexEquiv a, (hb a).mp ha, hco a⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨P.coroot (ψ.indexEquiv.symm a),
        ⟨ψ.indexEquiv.symm a, (hb _).mpr (by rwa [Equiv.apply_symm_apply]), rfl⟩, ?_⟩
      rw [← hco, Equiv.apply_symm_apply]
  rw [basePositive_root_iff, basePositive_root_iff, hco, ← himg,
    ← AddMonoidHom.map_mclosure ψ.coweightEquiv.symm (P.coroot '' b'.support),
    AddSubmonoid.mem_map_iff_mem ψ.coweightEquiv.symm.injective]

variable [Fintype ι]

/-- The product of the root signs over the indices satisfying `S`. -/
def signProd (S : ι → Prop) : Multiplicative Y →* ℂˣ :=
  ∏ k ∈ Finset.univ.filter S, rootSign P k

theorem signProd_eq_prod_ite (S : ι → Prop) :
    signProd P S = ∏ k, if S k then rootSign P k else 1 := by
  rw [signProd, Finset.prod_filter]

theorem signProd_congr {S S' : ι → Prop} (h : ∀ k, S k ↔ S' k) : signProd P S = signProd P S' := by
  rw [signProd_eq_prod_ite, signProd_eq_prod_ite]
  exact Finset.prod_congr rfl fun k _ => by rw [if_congr (h k) rfl rfl]

theorem signProd_mul (S S' : ι → Prop) :
    signProd P S * signProd P S' = signProd P (fun k => ¬ (S k ↔ S' k)) := by
  rw [signProd_eq_prod_ite, signProd_eq_prod_ite, signProd_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : S k <;> by_cases h' : S' k <;> simp [h, h', rootSign_mul_self]

theorem signProd_false : signProd P (fun _ => False) = 1 := by
  rw [signProd_eq_prod_ite]
  simp

theorem signProd_mul_self (S : ι → Prop) : signProd P S * signProd P S = 1 := by
  rw [signProd_mul, ← signProd_false P]
  exact signProd_congr P fun k => by simp

theorem autDual_signProd (ψ : P.Aut) (S : ι → Prop) :
    autDual P ψ (signProd P S) = signProd P (fun k => S (ψ⁻¹.indexEquiv k)) := by
  rw [signProd_eq_prod_ite, signProd_eq_prod_ite, map_prod]
  refine Fintype.prod_equiv ψ.indexEquiv _ _ fun k => ?_
  rw [indexEquiv_inv_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp [autDual_rootSign]

/-- Folding a product of root signs onto the positive roots of a positivity predicate. -/
theorem signProd_fold (pos : ι → Prop) (hpos : ∀ k, pos (negIdx P k) ↔ ¬ pos k) (S : ι → Prop) :
    signProd P S = signProd P (fun k => pos k ∧ ¬ (S k ↔ S (negIdx P k))) := by
  have hneg : ∏ k ∈ Finset.univ.filter (fun k => ¬ pos k),
      (if S k then rootSign P k else 1) =
      ∏ k ∈ Finset.univ.filter pos, (if S (negIdx P k) then rootSign P k else 1) := by
    refine Finset.prod_nbij' (negIdx P) (negIdx P) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [← hpos] at hk
      exact hk
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hpos, not_not]
      exact hk
    · intro k _
      exact negIdx_negIdx P k
    · intro k _
      exact negIdx_negIdx P k
    · intro k _
      rw [negIdx_negIdx, rootSign_negIdx]
  calc signProd P S = ∏ k, (if S k then rootSign P k else 1) := signProd_eq_prod_ite P S
    _ = (∏ k ∈ Finset.univ.filter pos, (if S k then rootSign P k else 1)) *
          ∏ k ∈ Finset.univ.filter (fun k => ¬ pos k), (if S k then rootSign P k else 1) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ pos _).symm
    _ = ∏ k ∈ Finset.univ.filter pos, ((if S k then rootSign P k else 1) *
          (if S (negIdx P k) then rootSign P k else 1)) := by
        rw [hneg, ← Finset.prod_mul_distrib]
    _ = ∏ k ∈ Finset.univ.filter pos,
          (if pos k ∧ ¬ (S k ↔ S (negIdx P k)) then rootSign P k else 1) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases h : S k <;> by_cases h' : S (negIdx P k)
        · rw [ite_eq_left h, ite_eq_left h', ite_eq_right (fun h'' => h''.2 (iff_of_true h h')),
            rootSign_mul_self]
        · rw [ite_eq_left h, ite_eq_right h', ite_eq_left ⟨hk, fun h'' => h' (h''.mp h)⟩]
          exact mul_one (rootSign P k)
        · rw [ite_eq_right h, ite_eq_left h', ite_eq_left ⟨hk, fun h'' => h (h''.mpr h')⟩]
          exact one_mul (rootSign P k)
        · rw [ite_eq_right h, ite_eq_right h', ite_eq_right (fun h'' => h''.2 (iff_of_false h h'))]
          exact one_mul (1 : Multiplicative Y →* ℂˣ)
    _ = ∏ k, (if pos k ∧ ¬ (S k ↔ S (negIdx P k)) then rootSign P k else 1) := by
        refine Finset.prod_filter_of_ne fun k _ hk => ?_
        by_contra h
        exact hk (ite_eq_right_iff.mpr fun h' => absurd h'.1 h)
    _ = signProd P (fun k => pos k ∧ ¬ (S k ↔ S (negIdx P k))) := by
        rw [signProd_eq_prod_ite]
        exact Finset.prod_congr rfl fun k _ => by split_ifs <;> rfl

omit [Fintype ι] in
theorem indexEquiv_symm_negIdx (ψ : P.Aut) (k : ι) :
    ψ.indexEquiv.symm (negIdx P k) = negIdx P (ψ.indexEquiv.symm k) :=
  indexEquiv_negIdx P ψ⁻¹ k

/-- The product of the root signs `α(-1)` over the roots `α` positive for `pos` with `x⁻¹α`
negative and `(xy)⁻¹α` positive: the sign in the product law of Tits elements
`n(x) n(y) = (∏ α(-1)) n(xy)`. -/
def titsSigns (pos : ι → Prop) (x y : P.Aut) : Multiplicative Y →* ℂˣ :=
  signProd P (fun k => pos k ∧ ¬ pos (x⁻¹.indexEquiv k) ∧ pos ((x * y)⁻¹.indexEquiv k))

/-- The sign identity behind the change of pinning. For a positivity predicate `pos` on the
roots, automorphisms `μ ω σ` with `τ = ω⁻¹σ` preserving `pos`, `ν = μσμ⁻¹τ⁻¹` and `v = τμτ⁻¹`,
the transport by `μ` of the gauge change between `pos` and `pos ∘ μ`, of the `σ`-transport of
`u = ∏_{α > 0, μα < 0} α(-1)` and of `u` itself multiply to the product of the Tits signs of
the pairs `(μ, ω)` and `(ν, v)`. -/
theorem autDual_gauge_mul_eq_titsSigns (pos : ι → Prop) (hpos : ∀ k, pos (negIdx P k) ↔ ¬ pos k)
    (μ ω σ ν v : P.Aut) (hτ : ∀ k, pos ((ω⁻¹ * σ).indexEquiv k) ↔ pos k)
    (hν : ν = μ * σ * μ⁻¹ * (ω⁻¹ * σ)⁻¹) (hv : v = (ω⁻¹ * σ) * μ * (ω⁻¹ * σ)⁻¹) :
    autDual P μ (signProd P (fun k =>
        (pos k ∧ ¬ pos (σ⁻¹.indexEquiv k) ∧ pos (μ.indexEquiv k) ∧
          pos (μ.indexEquiv (σ⁻¹.indexEquiv k))) ∨
        (pos k ∧ pos (σ⁻¹.indexEquiv k) ∧ ¬ pos (μ.indexEquiv k) ∧
          pos (μ.indexEquiv (σ⁻¹.indexEquiv k))))) *
      autDual P μ (autDual P σ (signProd P (fun k => pos k ∧ ¬ pos (μ.indexEquiv k)))) *
      autDual P μ (signProd P (fun k => pos k ∧ ¬ pos (μ.indexEquiv k))) =
    titsSigns P pos μ ω * titsSigns P pos ν v := by
  have hω : ∀ z, pos (ω.indexEquiv.symm z) ↔ pos (σ.indexEquiv.symm z) := fun z => by
    have h := hτ (σ.indexEquiv.symm z)
    rwa [indexEquiv_mul_apply, Equiv.apply_symm_apply] at h
  have hνv : ν * v = μ * ω := by
    subst hν hv
    group
  simp only [autDual_signProd]
  rw [titsSigns, titsSigns, hνv, signProd_mul, signProd_mul, signProd_mul]
  refine (signProd_fold P pos hpos _).trans
    ((signProd_congr P fun k => ?_).trans (signProd_fold P pos hpos _).symm)
  subst hν
  simp only [mul_inv_rev, inv_inv, indexEquiv_mul_apply, indexEquiv_inv_apply, indexEquiv_negIdx,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, hpos, hω]
  by_cases hK : pos k <;> by_cases hA : pos (μ.indexEquiv.symm k) <;>
    by_cases hB : pos (σ.indexEquiv.symm (μ.indexEquiv.symm k)) <;>
    by_cases hC : pos (μ.indexEquiv (σ.indexEquiv.symm (μ.indexEquiv.symm k))) <;>
    simp only [hK, hA, hB, hC, and_true, and_false, not_true, not_false_iff, or_true, or_false,
      iff_true, iff_false, iff_self]

end Signs

end Langlands.Endoscopy.Cover.CanonicalEmbedding
