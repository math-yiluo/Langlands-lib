import Langlands.Covering.KazhdanPatterson.KPPrincipalDiagonalBound
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Compact.Definitions
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Langlands.Group.GL.UpperUnipotent

/-! # Uniform lower bound at deep principal levels -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix ValuativeRel Conductor Filter Topology

namespace PrincipalLayer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {u : 𝒪[F]} {r : ℕ}

theorem card_layer (hu : Irreducible u) {j m : ℕ} (hj : j ≤ m) :
    Nat.card ((ideal (u ^ j)).map (reduction (u ^ m))) = Nat.card 𝓀[F] ^ (m-j) := by
  let I := (ideal (u ^ j)).map (reduction (u ^ m))
  let f : (𝒪[F] ⧸ ideal (u ^ (m-j))) → I := fun x =>
    ⟨reduction (u ^ m) (u ^ j * Quotient.out x), Ideal.mem_map_of_mem _
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
  have he (x y : 𝒪[F]) : reduction (u ^ m) (u ^ j * x) = reduction (u ^ m) (u ^ j * y) ↔
      reduction (u ^ (m-j)) x = reduction (u ^ (m-j)) y := by
    rw [reduction, reduction, Ideal.Quotient.eq, Ideal.Quotient.eq, ideal, ideal,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← mul_sub,
      show u ^ m = u ^ j * u ^ (m-j) by rw [← pow_add, Nat.add_sub_of_le hj]]
    exact mul_dvd_mul_iff_left (pow_ne_zero _ hu.ne_zero)
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      exact (Ideal.Quotient.mk_out x).symm.trans
        (((he _ _).mp (congrArg Subtype.val h)).trans (Ideal.Quotient.mk_out y))
    · rintro ⟨x,hx⟩
      obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective (reduction (u ^ m))
        Ideal.Quotient.mk_surjective).mp hx
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨reduction (u ^ (m-j)) b, Subtype.ext ((he _ _).mpr (Ideal.Quotient.mk_out _))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb), ideal, ← Ideal.span_singleton_pow,
    ← hu.maximalIdeal_eq, ← Submodule.cardQuot_apply,
    cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field 𝒪[F]), Submodule.cardQuot_apply]
  rfl

theorem principal_eq (hu : Irreducible u) (r m : ℕ) :
    principalLevelSubgroup F r m = (level r (u ^ m)).map (GeneralLinearGroup.map 𝒪[F].subtype) := by
  rw [principalLevelSubgroup, hu.maximalIdeal_eq, Ideal.span_singleton_pow]
  rfl

variable {E : Type} [Group E] [TopologicalSpace E]
  (p : E →* GeneralLinearGroup (Fin (r+1)) F) (S : OpenSubgroup E)

/-- The part above the principal subgroup in a fixed open subgroup of the cover. -/
def upstairs (m : ℕ) : Subgroup E :=
  S.toSubgroup ⊓ (principalLevelSubgroup F r m).comap p

theorem upstairs_open (hp : Continuous p) (m : ℕ) : IsOpen (upstairs p S m : Set E) :=
  S.isOpen.inter ((principalLevelOpenSubgroup F r m).isOpen.preimage hp)

theorem exists_lift (hu : Irreducible u) (hp : Set.InjOn p (S : Set E))
    {j : ℕ} (hj : (principalLevelSubgroup F r j : Set _) ⊆ p '' (S : Set E)) :
    ∃ σ : level r (u ^ j) →* E, (∀ x, σ x ∈ S) ∧
      ∀ x, p (σ x) = GeneralLinearGroup.map 𝒪[F].subtype x.val := by
  rw [principal_eq hu] at hj
  choose f hf hf' using fun x : level r (u ^ j) =>
    show ∃ y ∈ S, p y = GeneralLinearGroup.map 𝒪[F].subtype x.val from
      hj (Subgroup.mem_map.mpr ⟨x.val,x.property,rfl⟩)
  exact ⟨{ toFun := f
           map_one' := hp (hf _) S.one_mem (by rw [hf',Subgroup.coe_one,map_one,map_one])
           map_mul' := fun x y => hp (hf _) (S.mul_mem (hf x) (hf y))
             (by rw [hf',Subgroup.coe_mul,map_mul,map_mul,hf',hf']) }, hf, hf'⟩


theorem fixed_eq (hu : Irreducible u) (hp : Set.InjOn p (S : Set E))
    {j m : ℕ} (hj : j ≤ m) (σ : level r (u ^ j) →* E) (hS : ∀ x, σ x ∈ S)
    (hσ : ∀ x, p (σ x) = GeneralLinearGroup.map 𝒪[F].subtype x.val)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V) :
    fixedVectors (ρ.comp σ) ((level r ((u ^ m)^2)).subgroupOf (level r (u ^ j))) =
      fixedVectors ρ (upstairs p S (m * 2)) := by
  have hd : u ^ j ∣ (u ^ m)^2 := (pow_dvd_pow u hj).trans (dvd_pow_self _ (by decide))
  have he (g : E) : g ∈ upstairs p S (m * 2) ↔ g ∈ S ∧
      p g ∈ (level r ((u ^ m)^2)).map (GeneralLinearGroup.map 𝒪[F].subtype) := by
    change g ∈ S ∧ p g ∈ principalLevelSubgroup F r (m * 2) ↔ _
    rw [principal_eq hu, pow_mul]
  ext w
  constructor
  · intro h g
    obtain ⟨hg,x,hx,hx'⟩ := (he g.val).mp g.property
    let y : level r (u ^ j) := ⟨x,level_le hd hx⟩
    have hy : σ y = g.val := hp (hS y) hg ((hσ y).trans hx')
    change ρ g.val w = w
    rw [← hy]
    exact h ⟨y,hx⟩
  · intro h x
    exact h ⟨σ x.val,(he _).mpr ⟨hS _,x.val.val,x.property,(hσ _).symm⟩⟩


theorem eventually_mem (hp : Set.InjOn p (S : Set E)) (hop : IsOpenMap p)
    {N : Set E} (hN : N ∈ 𝓝 (1 : E)) :
    ∀ᶠ m : ℕ in atTop, ∀ g ∈ S, p g ∈ principalLevelSubgroup F r m → g ∈ N := by
  have h : p '' ((S : Set E) ∩ N) ∈ 𝓝 (1 : GeneralLinearGroup (Fin (r+1)) F) := by
    simpa using hop.image_mem_nhds (inter_mem (S.isOpen.mem_nhds S.one_mem) hN)
  obtain ⟨k,_,hk⟩ := principalLevelCofinal F r _ h
  filter_upwards [eventually_ge_atTop k] with m hm g hg hg'
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := hk (principalLevelSubgroup_antitone F r hm hg')
  exact hp hy hg he ▸ hy'

omit [TopologicalSpace E] in
theorem projected_mem (hu : Irreducible u) {j m : ℕ} (σ : level r (u ^ j) →* E)
    (hσ : ∀ x, p (σ x) = GeneralLinearGroup.map 𝒪[F].subtype x.val)
    (x : level r (u ^ j)) (hx : x.val ∈ level r (u ^ m)) :
    p (σ x) ∈ principalLevelSubgroup F r m := by
  rw [hσ, principal_eq hu]
  exact Subgroup.mem_map.mpr ⟨x.val,hx,rfl⟩

end PrincipalLayer

open PrincipalLayer
set_option maxHeartbeats 900000 in
private theorem uniform_aux {O F E : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
    [Field F] [Group E] (ι : O →+* F) (hi : Function.Injective ι) (Φ : AddChar F ℂˣ)
    (hΦ : ∀ a, Φ (ι a) = 1) (hc : ∀ y : F, (∀ a, Φ (y * ι a) = 1) → ∃ d, ι d = y)
    (r : ℕ) (u s : O) (hu : u ≠ 0) (hs : ¬ IsUnit s) (m : ℕ) (hst : s ∣ u ^ m)
    (p : E →* GeneralLinearGroup (Fin (r+1)) F) (S : Set E) (hinj : Set.InjOn p S)
    (b : E) (hb : (p b).val = diagonal (fun i => ι u ^ i.val))
    (σ : level r s →* E) (hS : ∀ x, σ x ∈ S) (hσ : ∀ x, p (σ x) = GeneralLinearGroup.map ι x.val)
    (U : Set E) (hU : ∀ x ∈ U, b * x * b⁻¹ ∈ U)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V)
    (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : ℓ v ≠ 0)
    (hl : ∀ g ∈ U, ∀ w, ℓ (ρ g w) = (Φ (∑ i : Fin r, (p g).val i.castSucc i.succ) : ℂ) * ℓ w)
    (ho : ∀ w, (Compact.orbit (ρ.comp σ) w).Finite)
    (hτ' : ∀ x : level r s, x.val ∈ level r (u ^ m) → let g := σ x
      ρ g v = v ∧ b * g * b⁻¹ ∈ S ∧ (p g ∈ GeneralLinear.upperUnipotent (r+1) F → g ∈ U))
    (q e : ℕ) (hq : q ≠ 0) (hI : Nat.card ((ideal s).map (reduction (u ^ m))) = q ^ e)
    (W : Submodule ℂ V) (hW : fixedVectors (ρ.comp σ)
      ((level r ((u ^ m)^2)).subgroupOf (level r s)) = W) (hw : Module.Finite ℂ W) :
    q ^ (e*((r+1)*r)) ≤ Module.finrank ℂ W := by
  let I := (ideal s).map (reduction (u ^ m))
  have : Finite I := Nat.finite_of_card_ne_zero (by rw [hI]; exact pow_ne_zero _ hq)
  let : Fintype I := Fintype.ofFinite I
  subst W
  rw [pow_mul, ← hI, Nat.card_eq_fintype_card]
  have ht := pow_ne_zero m hu
  let τ := Subgroup.inclusion (level_le (r := r) hst)
  have hτ (x : level r (u ^ m)) := hτ' ⟨x.val,level_le hst x.property⟩ x.property
  obtain ⟨ψ,hψ,_,hχ⟩ := kpPrincipalAdditiveCharacter O F ι hi Φ hΦ hc (u ^ m) ht
  let a := b ^ (m * 2)
  refine kpPrincipalWhittakerBound O r s (u ^ m) hs ht hst ψ hψ V (ρ.comp σ)
    (ρ a⁻¹ v) (ℓ.comp (ρ a)) ?_ ?_ ?_ ?_
  · simpa only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply] using hv
  · apply (ho (ρ a⁻¹ v)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨τ x,rfl⟩
  · intro x hx
    have H (k : ℕ) : ∃ y : level r (u ^ m), (∀ i j, i < j → y.val.val i j = 0) ∧
        b ^ k * σ (τ x) * (b ^ k)⁻¹ = σ (τ y) := by
      induction k with
      | zero => exact ⟨x,hx,by simp⟩
      | succ k ih =>
        obtain ⟨z,hz,hk⟩ := ih
        obtain ⟨y,hy,hy'⟩ := lower_step ι (fun h => hs (isUnit_of_dvd_unit hst h)) ht (p b) hb z hz
        refine ⟨y,hy,?_⟩
        rw [show b ^ (k+1) * σ (τ x) * (b ^ (k+1))⁻¹ = b * σ (τ z) * b⁻¹ by
          rw [← hk]; simp [pow_succ', mul_assoc]]
        apply hinj (hτ z).2.1 (hS _)
        rw [map_mul,map_mul,map_inv,hσ,hσ]
        exact hy'
    obtain ⟨y,_,hy⟩ := H (m * 2)
    change a * σ (τ x) * a⁻¹ = σ (τ y) at hy
    change ρ (σ (τ x)) (ρ a⁻¹ v) = ρ a⁻¹ v
    rw [← Module.End.mul_apply, ← map_mul, show σ (τ x) * a⁻¹ = a⁻¹ * σ (τ y) by
      rw [← hy]; simp [mul_assoc], map_mul, Module.End.mul_apply]
    exact congrArg (ρ a⁻¹) (hτ y).1
  · intro x hx w
    have H (k : ℕ) : b ^ k * σ (τ x) * (b ^ k)⁻¹ ∈ U := by
      induction k with
      | zero =>
        simp only [pow_zero, one_mul, inv_one, mul_one]
        apply (hτ x).2.2
        rw [hσ]
        constructor
        · intro i j hij
          change ι (x.val.val i j) = 0
          have h : j < i := hij
          rw [hx _ _ h.le, Matrix.one_apply_ne h.ne', map_zero]
        · intro i
          change ι (x.val.val i i) = 1
          rw [hx _ _ le_rfl, Matrix.one_apply_eq, map_one]
      | succ k ih => simpa only [pow_succ', _root_.mul_inv_rev, mul_assoc] using hU _ ih
    change ℓ (ρ a (ρ (σ (τ x)) w)) = _ * ℓ (ρ a w)
    have heq := hl _ (H (m * 2)) (ρ a w)
    change ℓ (ρ (a * σ (τ x) * a⁻¹) (ρ a w)) = _ at heq
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at heq
    rw [← Module.End.mul_apply, ← map_mul, heq, hχ]
    have hz : ι u ≠ 0 := (map_ne_zero_iff ι hi).mpr hu
    simp only [adjacent_conj p b _ hz hb, hσ, map_pow, pow_mul (ι u)]
    rfl

/-- The depth loss `j` depends only on the splitting subgroup. The threshold for
`m` can depend on the representation and its Whittaker data. -/
def KPUniformPrincipalBoundStatement : Prop :=
  ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (r : ℕ) (p : E →* GeneralLinearGroup (Fin (r+1)) F), Continuous p → IsOpenMap p →
  ∀ (S : OpenSubgroup E), IsCompact (S : Set E) → Set.InjOn p (S : Set E) →
  ∀ (j : ℕ), 0 < j → (principalLevelSubgroup F r j : Set _) ⊆ p '' (S : Set E) →
  ∀ (u : 𝒪[F]), Irreducible u → ∀ (b : E),
    (p b).val = diagonal (fun i => (u : F) ^ i.val) →
  ∀ (Φ : AddChar F ℂˣ), (∀ a : 𝒪[F], Φ (a : F) = 1) →
    (∀ y : F, (∀ a : 𝒪[F], Φ (y * (a : F)) = 1) → ∃ d : 𝒪[F], (d : F) = y) →
  ∀ (U : Set E), (∀ x ∈ U, b * x * b⁻¹ ∈ U) →
    (∀ᶠ x in 𝓝 (1 : E), p x ∈ GeneralLinear.upperUnipotent (r+1) F → x ∈ U) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V), IsAdmissible ρ →
  ∀ (ℓ : V →ₗ[ℂ] ℂ), ℓ ≠ 0 →
    (∀ g ∈ U, ∀ w, ℓ (ρ g w) = (Φ (∑ i : Fin r, (p g).val i.castSucc i.succ) : ℂ) * ℓ w) →
    ∀ᶠ m : ℕ in atTop, (Nat.card 𝓀[F]) ^ ((m-j)*((r+1)*r)) ≤
      Module.finrank ℂ (fixedVectors ρ (upstairs p S (m * 2)))

set_option maxHeartbeats 400000 in
theorem kpUniformPrincipalBound : KPUniformPrincipalBoundStatement := by
  intro F E _ _ _ _ _ _ _ r p hp hop S hSc hinj j hj hSj u hu b hb Φ hΦ hc U hU hloc V _ _ ρ hρ ℓ hℓ hl
  obtain ⟨σ,hS,hσ⟩ := exists_lift p S hu hinj hSj
  obtain ⟨v,hv⟩ : ∃ v, ℓ v ≠ 0 := not_forall.mp (fun h => hℓ (LinearMap.ext h))
  obtain ⟨T,hT⟩ := hρ.1 v
  have hN : ∀ᶠ x in 𝓝 (1 : E), x ∈ T ∧ b * x * b⁻¹ ∈ S ∧
      (p x ∈ GeneralLinear.upperUnipotent (r+1) F → x ∈ U) := by
    have ho : IsOpen {x : E | b * x * b⁻¹ ∈ S} := S.isOpen.preimage (by fun_prop)
    exact inter_mem (T.isOpen.mem_nhds T.one_mem) (inter_mem (ho.mem_nhds (by simp)) hloc)
  filter_upwards [eventually_ge_atTop j, eventually_mem p S hinj hop hN] with m hm hsmall
  have hs : ¬ IsUnit (u ^ j) := fun h => hu.not_isUnit ((isUnit_pow_iff hj.ne').mp h)
  have hst := pow_dvd_pow u hm
  let ι := 𝒪[F].subtype
  have hi : Function.Injective ι := Subtype.val_injective
  as_aux_lemma =>
    refine uniform_aux ι hi Φ hΦ hc r u (u ^ j) hu.ne_zero hs m hst p S hinj b hb σ hS hσ
      U hU ρ v ℓ hv hl ?_ ?_ _ _ Nat.card_pos.ne' (card_layer hu hm) _
      (fixed_eq p S hu hinj hm σ hS hσ ρ) (hρ.2 ⟨_,upstairs_open p S hp (m * 2)⟩)
    · as_aux_lemma =>
        intro w
        apply (Set.finite_coe_iff.mp (Compact.finite_orbit_of_smooth ρ hρ.1 S hSc w)).subset
        rintro _ ⟨x,rfl⟩
        exact ⟨⟨σ x,hS _⟩,rfl⟩
    · as_aux_lemma =>
        intro x hx
        have hg := hsmall _ (hS x) (projected_mem p hu σ hσ x hx)
        exact ⟨hT ⟨_,hg.1⟩, hg.2⟩

end Langlands.KazhdanPatterson
