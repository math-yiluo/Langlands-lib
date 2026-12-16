import Langlands.Covering.KazhdanPatterson.KPSectionLongestAverage

/-! # Realizing the longest-cell average in a spherical representation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Longest

open GeneralLinear GeneralLinear.PositiveSpherical Conductor Multiplicative
open GeneralLinear.IntegralReduction GeneralLinear.TorusConjugateIntegral CoverSphericalModel

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The finite average can be taken inside any invariant subspace. Its orbit
is constant on reduction fibers, and it retains the symmetries of the input. -/
theorem exists_average_vector {G D : Type*} [Group G] [Group D]
    (ρ : G →* D) (U : Subgroup G) [U.FiniteIndex] [U.Normal]
    (π : Representation ℂ G V) (S : Submodule ℂ V) (hS : ∀ g, ∀ x ∈ S, π g x ∈ S)
    (x : V) (hx : x ∈ S) (hU : ∀ a ∈ U, π a x = x) :
    ∃ y ∈ S, (∀ k : G, ∀ f : V →ₗ[ℂ] ℂ, f (π k y) =
      sphericalFiniteAverage ρ.ker U (fun p => f (π (p * k) x))) ∧
      ∀ k l : G, ρ k = ρ l → π l x = x → π k y = y := by
  let Q := ρ.ker ⧸ U.subgroupOf ρ.ker
  let : Fintype Q := Fintype.ofFinite _
  let y := (Nat.card Q : ℂ)⁻¹ • ∑ i : Q, π i.out.val x
  have hconst (a b : G) (hab : a⁻¹ * b ∈ U) : π a x = π b x := by
    calc
      _ = π a (π (a⁻¹ * b) x) := by rw [hU _ hab]
      _ = π b x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hy (k : G) (f : V →ₗ[ℂ] ℂ) : f (π k y) =
      sphericalFiniteAverage ρ.ker U (fun p => f (π (p * k) x)) := by
    have h := sphericalFiniteAverage.conj ρ.ker U (fun a => f (π k (π a x)))
      (fun a b hab => by rw [hconst a b hab]) k
    simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h
    rw [h]
    simp only [sphericalFiniteAverage, LinearMap.coe_mk, AddHom.coe_mk,
      finsum_eq_sum_of_fintype, y, map_smul, map_sum, map_mul, Module.End.mul_apply, smul_eq_mul, Q]
  refine ⟨y, S.smul_mem _ (S.sum_mem fun i _ => hS _ _ hx), hy, ?_⟩
  intro k l hkl hl
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro f
  simp only [Module.Dual.eval_apply]
  rw [hy k, sphericalFiniteAverage.fiber ρ.ker U ρ rfl (fun a => f (π a x))
    (fun a b hab => congrArg f (hconst a b hab)) hkl]
  simpa only [map_mul, Module.End.mul_apply, hl, map_one, Module.End.one_apply, mul_one]
    using (hy 1 f).symm

variable {m : ℕ} {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (π : Representation ℂ E V) (S : Subrepresentation π) (x : V) (hx : x ∈ S.toSubmodule)
  (hK : ∀ k, π (M.κ k) x = x)

local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O m
local notation "W" => Equiv.Perm (Fin (m+1))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hK in
lemma cartan_fixed (b : SphericalDominantExponents m) (k : K) (hk : k ∈ M.cartanStabilizer b) :
    π (M.κ k) (π (M.t (ofAdd b.val)) x) = π (M.t (ofAdd b.val)) x := by
  have hb : Antitone (M.n • b.val) := fun _ _ hij => nsmul_le_nsmul_right (b.property.1 hij) _
  have he := M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) hb ⟨k.val, hk⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
  change M.κ k * M.t (ofAdd b.val) = _ at he
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hK]

local notation "R" => integralPerm v (Fin.revPerm : W)

/-- The upper Iwahori as a subgroup of the integral group. -/
def residueIwahori (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) :
    Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m) :=
  Subgroup.comap (reduction (ValuativeRel.valuation F).integer m)
    (upperTriangularSubgroup (m+1) (IsLocalRing.ResidueField (ValuativeRel.valuation F).integer))

local notation "I" => residueIwahori F m

section

lemma exists_lower_of_upper (k : K) (hk : k ∈ I) :
    ∃ l : K, (∀ i j, i < j → l.val i j = 0) ∧
      reduction O m ((R)⁻¹ * k * R) = reduction O m l := by
  refine ⟨lift O m (reduction O m ((R)⁻¹ * k * R)), ?_, (reduction_lift _ _ _).symm⟩
  have hu := (mem_upperTriangularSubgroup_iff (reduction O m k)).mp hk
  intro i j hij
  rw [lift_apply, map_mul, map_mul, map_inv, reduction_integralPerm,
    permutation_inv, show (Fin.revPerm : W)⁻¹ = Fin.revPerm from rfl]
  have h := permutation_conjugate_entry _ _ (Fin.revPerm : W) (reduction O m k) i j
  rw [permutation_inv, show (Fin.revPerm : W)⁻¹ = Fin.revPerm from rfl] at h
  rw [h, hu (Fin.revPerm i) (Fin.revPerm j) (Fin.rev_lt_rev.mpr hij)]
  simp

lemma reduction_zero (k : K) (i j : Fin (m+1)) (h : k.val i j = 0) :
    reduction O m k i j = 0 := by
  rw [reduction_apply]
  have he : (integralEquiv O m).symm k i j = 0 :=
    Subtype.ext ((integralEquiv_symm_apply_val _ _ _ _ _).trans h)
  rw [he, map_zero]

lemma upper_of_rev {k u l : K} (hu : u.val ∈ upperUnipotent (m+1) F)
    (hl : ∀ i j, i < j → l.val i j = 0)
    (hk : reduction O m (k * R) = reduction O m (u * R * l)) : k ∈ I := by
  have he : reduction O m k = reduction O m u *
      (reduction O m (R) * reduction O m l * (reduction O m (R))⁻¹) := by
    rw [map_mul, map_mul, map_mul] at hk
    rw [← mul_assoc, ← mul_assoc, ← hk, mul_inv_cancel_right]
  rw [residueIwahori, Subgroup.mem_comap, he]
  apply mul_mem
  · rw [mem_upperTriangularSubgroup_iff]
    exact fun i j hij => reduction_zero _ i j
      ((mem_upperTriangularSubgroup_iff _).mp (upperUnipotent_le_upperTriangular _ _ hu) i j hij)
  · rw [mem_upperTriangularSubgroup_iff, reduction_integralPerm]
    intro i j hij
    rw [permutation_conjugate_entry]
    exact reduction_zero l _ _ (hl _ _ (Fin.rev_lt_rev.mpr hij))

end

set_option maxHeartbeats 900000

variable (z : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)
  (f : V →ₗ[ℂ] ℂ) (hf : ∀ g, f (π g x) = M.sphericalVector (z * M.latticeModulus) g)

include hz in
lemma modulus_condition : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
  rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one, hz]

include hx hK hf hz in
lemma exists_cartan_vector (b : SphericalDominantExponents m) (U : Subgroup (K))
    [U.FiniteIndex] [U.Normal] (hU : U ≤ M.cartanStabilizer b) :
    ∃ y ∈ S.toSubmodule, (∀ k ∈ I, π (M.κ k) y = y) ∧
      ∀ (k u l : K) (w : W), u.val ∈ upperUnipotent (m+1) F →
        (∀ i j, i < j → l.val i j = 0) →
        reduction O m (k * R) = reduction O m (u * integralPerm v w * l) →
        f (π (M.κ k) y) = M.permAverage b U z w := by
  let a := (M.cartanFactor b)⁻¹ • π (M.t (ofAdd b.val)) x
  have ha : a ∈ S.toSubmodule := S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule _ hx)
  have ha' (k : K) (hk : k ∈ M.cartanStabilizer b) : π (M.κ k) a = a := by
    unfold a
    rw [map_smul, cartan_fixed M π x hK b k hk]
  obtain ⟨y, hy, hyf, hyk⟩ := exists_average_vector (reduction O m) U (π.comp M.κ)
    S.toSubmodule (fun k _ h => S.apply_mem_toSubmodule _ h) a ha (fun k h => ha' k (hU h))
  refine ⟨π (M.κ (R)) y, S.apply_mem_toSubmodule _ hy, ?_, ?_⟩
  · intro k hk
    obtain ⟨l, hl, he⟩ := exists_lower_of_upper k hk
    have hj : π (M.κ ((R)⁻¹ * k * R)) y = y :=
      hyk _ _ he (ha' l (M.lower_mem_cartanStabilizer b l hl))
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, show k * R = R * ((R)⁻¹ * k * R) by group,
      map_mul, map_mul, Module.End.mul_apply, hj]
  · intro k u l w hu hl he
    have hω := modulus_condition M z hz
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, permAverage,
      ← M.congruenceAverage_perm b _ hω U hU hu hl he]
    refine (hyf (k * R) f).trans (sphericalFiniteAverage.congr _ _ ?_)
    intro p _
    change f (π (M.κ (p * (k * R))) a) = M.cartanIntegrand b _ _ p
    unfold a
    rw [map_smul, map_smul, ← Module.End.mul_apply, ← map_mul, hf,
      smul_eq_mul, cartanIntegrand, div_eq_inv_mul]

include hx hK hf hz in
/-- An ordered spherical parameter gives the characteristic function of the
upper Iwahori on the integral subgroup, in every subrepresentation containing `x`. -/
theorem exists_iwahori_vector [TopologicalSpace E] [IsTopologicalGroup E]
    (hc : IsCompact (M.κ.range : Set E)) (hop : IsOpen (M.κ.range : Set E))
    (hM : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (hord : Monotone fun i => ‖coord z i‖) :
    ∃ d ∈ S.toSubmodule, (∀ k ∈ I, π (M.κ k) d = d) ∧ f d = 1 ∧
      ∀ k ∉ I, f (π (M.κ k) d) = 0 := by
  classical
  let (b : SphericalDominantExponents m) : Finite (K ⧸ M.cartanStabilizer b) :=
    M.finite_cartanQuotient b hc hop
  let (b : SphericalDominantExponents m) : (M.cartanStabilizer b).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let U := fun b => (M.cartanStabilizer b).normalCore
  have hU : ∀ b, U b ≤ M.cartanStabilizer b := fun _ => Subgroup.normalCore_le _
  choose y hy hyk hyf using fun b => exists_cartan_vector M π S x hx hK z hz f hf b (U b) (hU b)
  let Y := ∑ s ∈ (pairs (m+1)).powerset, coeff z s • y (weight s)
  have hY (k u l : K) (w : W) (hu : u.val ∈ upperUnipotent (m+1) F)
      (hl : ∀ i j, i < j → l.val i j = 0)
      (he : reduction O m (k * R) = reduction O m (u * integralPerm v w * l)) :
      f (π (M.κ k) Y) = average M U z 1 w := by
    unfold Y average
    rw [map_sum, map_sum, permute_one]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [map_smul, map_smul, smul_eq_mul, hyf _ k u l w hu hl he]
  have h1 : f Y = average M U z 1 Fin.revPerm := by
    have h := hY 1 1 1 Fin.revPerm (one_mem _) (fun i j hij => by
      change (1 : GeneralLinear (m+1) F) i j = 0
      simp [hij.ne]) (by rw [mul_one])
    simpa only [map_one, Module.End.one_apply] using h
  refine ⟨(f Y)⁻¹ • Y, S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun s _ =>
    S.toSubmodule.smul_mem _ (hy _)), ?_, ?_, ?_⟩
  · intro k hk
    simp only [Y, map_smul, map_sum, hyk _ k hk]
  · rw [map_smul, smul_eq_mul, h1, inv_mul_cancel₀ (average_rev_ne_zero M U hU hM ho z hz hord)]
  · intro k hk
    obtain ⟨u, hu, w, l, hl, he⟩ := exists_reduction_upper_perm_lower v (k * R)
    have hw : w ≠ Fin.revPerm := by
      rintro rfl
      exact hk (upper_of_rev hu hl he)
    rw [map_smul, map_smul, hY k u l w hu hl he, average_eq M U hU hM ho z hz,
      ite_eq_right hw, smul_zero]

end Langlands.KazhdanPatterson.Longest
