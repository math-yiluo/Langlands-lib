import Langlands.Endoscopy.Rigid.Global.GlobalVanishingDual
import Langlands.Endoscopy.Rigid.Global.GlobalVanishingReduction
import Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceStatement
import Langlands.Galois.FrobeniusDensity

/-! # Global vanishing at one finite level

Let `c` be a continuous crossed homomorphism from the absolute Galois group to the global rigid
band, and assume local vanishing at every finite place. For every index `h` containing a finite
place `v₀`, the projection of `c` to the level of `h` is principal
(`exists_level_coboundary_of_mem`).

The free coordinates `free v₀ i` of a refinement `i` of `h` map to the characters of a further
refinement `j` (`toCharacters`), so `c` gives a crossed homomorphism `z` into the dual of the
free coordinates. That dual is coinduced from the subgroup of `i`. The crossed homomorphism `z`
is trivial on that subgroup: by Chebotarev density, every element of it lies in the same coset
of a small open set as a conjugate of the image of a local Galois group at a finite place, where
local vanishing applies. Hence `z = ∂q`. The point `q` takes values `±1` on the elements of the
kernel of `balance` supported on one pair `{θ, θ c}` at a real place, because a conjugate of the
local complex conjugation fixes such an element and inverts roots of unity. Since the exponent
of `i` is four times that of `h`, `q` is trivial on the inflation of the kernel of `balance`
from `h`, and evaluating `q` on inflated lifts of characters gives the required point at `h`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois GaloisRepresentation

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}

section Frobenius

/-- The chosen global Frobenius at `v` is conjugate to the image of the local Frobenius lift
under the decomposition map of `ι`. -/
theorem exists_frobenius_eq_conj_decomp (v : HeightOneSpectrum (𝓞 F)) :
    ∃ s : Gal(AlgebraicClosure F/F), globalGeometricFrobenius v =
      s * decomp ι (.inr v) (geometricFrobeniusLift v) * s⁻¹ := by
  obtain ⟨s, hs⟩ := exists_eq_comp_of_normal ((PlaceEmbeddings.standard F).finite v) (ι.finite v)
  let g : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) :=
    geometricFrobeniusLift v
  have he := decompositionHom_comp ((PlaceEmbeddings.standard F).finite v) s g
  rw [← hs, PlaceEmbeddings.decompositionHom_standard_finite] at he
  refine ⟨s, ?_⟩
  change _ = s * decompositionHom (v.adicCompletion F) (ι.finite v) g * s⁻¹
  rw [he]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  exact (mul_inv_cancel_left s _).symm

/-- Every nonempty open subset of the Galois group contains a conjugate of the image of a local
Galois element at a finite place. -/
theorem exists_conj_decomp_mem {O : Set Gal(AlgebraicClosure F/F)} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ (v : HeightOneSpectrum (𝓞 F))
      (g : Gal(AlgebraicClosure (Completion (F := F) (.inr v))/Completion (F := F) (.inr v)))
      (t : Gal(AlgebraicClosure F/F)), t * decomp ι (.inr v) g * t⁻¹ ∈ O := by
  obtain ⟨_, hx, v, -, -, t, rfl⟩ := dense_iff_inter_open.mp
    (dense_conjugates_globalGeometricFrobenius_degreeOne ∅) O hO hne
  obtain ⟨s, hs⟩ := exists_frobenius_eq_conj_decomp (ι := ι) v
  let t' : Gal(AlgebraicClosure F/F) := t
  refine ⟨v, geometricFrobeniusLift v, t' * s, ?_⟩
  rw [hs] at hx
  have he : t' * s * decomp ι (.inr v) (geometricFrobeniusLift v) * (t' * s)⁻¹ =
      t' * (s * decomp ι (.inr v) (geometricFrobeniusLift v) * s⁻¹) * t'⁻¹ := by group
  rw [he]
  exact hx

end Frobenius

section Roots

/-- The elements of an open normal subgroup fixing the `n`-th roots of unity. -/
def rootsSubgroup (U : OpenNormalSubgroup Gal(AlgebraicClosure F/F)) (n : ℕ+) :
    OpenNormalSubgroup Gal(AlgebraicClosure F/F) where
  carrier := {σ | σ ∈ U ∧ ∀ x : AlgebraicClosure F, x ^ (n : ℕ) = 1 → σ x = x}
  mul_mem' {σ τ} hσ hτ := ⟨mul_mem hσ.1 hτ.1, fun x hx => by
    rw [AlgEquiv.mul_apply, hτ.2 x hx, hσ.2 x hx]⟩
  one_mem' := ⟨one_mem U, fun _ _ => rfl⟩
  inv_mem' {σ} hσ := ⟨inv_mem hσ.1, fun x hx => by
    rw [AlgEquiv.aut_inv]
    exact (AlgEquiv.symm_apply_eq σ).mpr (hσ.2 x hx).symm⟩
  isOpen' := by
    classical
    convert U.isOpen.inter (isOpen_biInter_finset fun x
      (_ : x ∈ (Polynomial.nthRoots (n : ℕ) (1 : AlgebraicClosure F)).toFinset) =>
        stabilizer_isOpen_of_isIntegral (K := F) x) using 1
    ext σ
    simp [Polynomial.mem_nthRoots n.pos, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact fun _ => Iff.rfl
  isNormal' := ⟨fun σ hσ g => ⟨U.isNormal'.conj_mem σ hσ.1 g, fun x hx => by
    have hy : (g⁻¹ x) ^ (n : ℕ) = 1 := by rw [← map_pow, hx, map_one]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ.2 _ hy, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]⟩⟩

/-- The refinement of `h` fixing the `4N`-th roots of unity, `N` the exponent of `h`, with
exponent `4N` and the same places. -/
def rootIndex (h : Index F) : Index F :=
  ⟨⟨rootsSubgroup h.level.subgroup (4 * h.level.order), 4 * h.level.order⟩, h.places⟩

omit [NumberField F] in
theorem le_rootIndex (h : Index F) : h ≤ rootIndex h :=
  ⟨⟨fun _ hσ => hσ.1, dvd_mul_left (h.level.order : ℕ) ((4 : ℕ+) : ℕ)⟩, subset_rfl⟩

omit [NumberField F] in
theorem rootIndex_order (h : Index F) :
    ((rootIndex h).level.order : ℕ) = 4 * h.level.order := rfl

omit [NumberField F] in
theorem rootIndex_fix {h : Index F} {σ : Gal(AlgebraicClosure F/F)}
    (hσ : σ ∈ (rootIndex h).level.subgroup) {x : AlgebraicClosure F}
    (hx : x ^ ((rootIndex h).level.order : ℕ) = 1) : σ x = x :=
  hσ.2 x hx

end Roots

section Quarter

theorem exists_four_nsmul_eq (x : AddCircle (1 : ℚ)) : ∃ y, 4 • y = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((r / 4 : ℚ) : AddCircle (1 : ℚ)), ?_⟩
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  ring

open Classical in
/-- A chosen quarter of an element of `ℚ/ℤ`, with `quarter 0 = 0`. -/
def quarter (x : AddCircle (1 : ℚ)) : AddCircle (1 : ℚ) :=
  if x = 0 then 0 else Classical.choose (exists_four_nsmul_eq x)

theorem quarter_zero : quarter 0 = 0 := by
  simp [quarter]

theorem four_nsmul_quarter (x : AddCircle (1 : ℚ)) : 4 • quarter x = x := by
  unfold quarter
  split_ifs with h
  · rw [smul_zero, h]
  · exact Classical.choose_spec (exists_four_nsmul_eq x)

end Quarter

variable {v₀ : HeightOneSpectrum (𝓞 F)}

section Trivial

variable {i : Index F}

theorem smul_free_of_mem {σ : Gal(AlgebraicClosure F/F)} (hσ : σ ∈ i.level.subgroup)
    (ψ : free v₀ i) : σ • ψ = ψ := by
  ext v θ
  rw [free.smul_val, smul_quot_eq_mul, (QuotientGroup.eq_one_iff _).mpr (inv_mem hσ), one_mul]

theorem nsmul_free_eq_zero (ψ : free v₀ i) : (i.level.order : ℕ) • ψ = 0 :=
  Subtype.ext (funext fun v => funext fun θ => ψ.property.2 v θ)

theorem eval_pow_order (y : Dual F (free v₀ i)) (ψ : free v₀ i) :
    ((y.eval ψ : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) ^ (i.level.order : ℕ) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← Dual.eval_nsmul, nsmul_free_eq_zero, Dual.eval_zero,
    Units.val_one]

theorem smul_dual_of_mem
    (hroots : ∀ σ ∈ i.level.subgroup, ∀ x : AlgebraicClosure F,
      x ^ (i.level.order : ℕ) = 1 → σ x = x)
    {σ : Gal(AlgebraicClosure F/F)} (hσ : σ ∈ (i.level.subgroup : Subgroup _))
    (y : Dual F (free v₀ i)) : σ • y = y := by
  ext ψ : 1
  rw [Dual.smul_eval, smul_free_of_mem (inv_mem hσ)]
  exact Units.ext (hroots σ hσ _ (eval_pow_order y ψ))

end Trivial

section Cocycle

variable {i j : Index F}

/-- The crossed homomorphism into the dual of the free coordinates induced by `c`. -/
def freeCocycle (Θ : free v₀ i →+ M ι j) (c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F)) : Dual F (free v₀ i) :=
  pull Θ (proj ι j _ (c σ))

theorem freeCocycle_mul (Θ : free v₀ i →+ M ι j)
    (hΘ : ∀ (σ : Gal(AlgebraicClosure F/F)) ψ, Θ (σ • ψ) = σ • Θ ψ)
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)}
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) (σ τ : Gal(AlgebraicClosure F/F)) :
    freeCocycle Θ c (σ * τ) = freeCocycle Θ c σ * σ • freeCocycle Θ c τ := by
  rw [freeCocycle, freeCocycle, freeCocycle, hcoc, map_mul, proj_smul, map_mul, pull_smul Θ hΘ]

/-- Local vanishing at `v` makes the crossed homomorphism trivial on the image of the local
Galois group inside the subgroup of `i`. -/
theorem freeCocycle_decomp_eq_one (Θ : free v₀ i →+ M ι j)
    (hΘ : ∀ (σ : Gal(AlgebraicClosure F/F)) ψ, Θ (σ • ψ) = σ • Θ ψ)
    (hroots : ∀ σ ∈ i.level.subgroup, ∀ x : AlgebraicClosure F,
      x ^ (i.level.order : ℕ) = 1 → σ x = x)
    {v : HeightOneSpectrum (𝓞 F)} (hloc : LocalBandH1Vanishes ι (.inr v))
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)} (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ)
    (g : Gal(AlgebraicClosure (Completion (F := F) (.inr v))/Completion (F := F) (.inr v)))
    (hg : decomp ι (.inr v) g ∈ i.level.subgroup) :
    freeCocycle Θ c (decomp ι (.inr v) g) = 1 := by
  obtain ⟨p, hp⟩ := hloc (fun g => c (decomp ι (.inr v) g)) (hc.comp (decomp ι (.inr v)).continuous)
    (fun σ τ => by
      rw [map_mul]
      exact hcoc _ _)
  rw [freeCocycle, hp g, map_mul, map_inv, proj_smul, map_mul, map_inv, pull_smul Θ hΘ,
    smul_dual_of_mem hroots hg, inv_mul_cancel]

/-- The crossed homomorphism is trivial on the subgroup of `i`. -/
theorem freeCocycle_eq_one_of_mem (Θ : free v₀ i →+ M ι j)
    (hΘ : ∀ (σ : Gal(AlgebraicClosure F/F)) ψ, Θ (σ • ψ) = σ • Θ ψ)
    (hroots : ∀ σ ∈ i.level.subgroup, ∀ x : AlgebraicClosure F,
      x ^ (i.level.order : ℕ) = 1 → σ x = x)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), LocalBandH1Vanishes ι (.inr v))
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)} (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) (u : Gal(AlgebraicClosure F/F))
    (hu : u ∈ (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F))) :
    freeCocycle Θ c u = 1 := by
  have hact : ∀ u ∈ (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F)),
      ∀ y : Dual F (free v₀ i), u • y = y := fun u hu y => smul_dual_of_mem hroots hu y
  have hz := freeCocycle_mul Θ hΘ hcoc
  let W : Set Gal(AlgebraicClosure F/F) :=
    (i.level.subgroup : Set Gal(AlgebraicClosure F/F)) ∩ (fun σ => proj ι j _ (c σ)) ⁻¹' {1}
  have hW : IsOpen W := i.level.subgroup.isOpen.inter
    ((isOpen_discrete _).preimage ((proj ι j _).continuous.comp hc))
  have hO : IsOpen {x | u⁻¹ * x ∈ W} := hW.preimage (continuous_const_mul u⁻¹)
  have huO : u ∈ {x | u⁻¹ * x ∈ W} := by
    change u⁻¹ * u ∈ W
    rw [inv_mul_cancel]
    exact ⟨one_mem _, by
      change proj ι j _ (c 1) = 1
      rw [cocycle_one hcoc, map_one]⟩
  obtain ⟨v, g, t, hx⟩ := exists_conj_decomp_mem (ι := ι) hO ⟨u, huO⟩
  have hxU : t * decomp ι (.inr v) g * t⁻¹ ∈ i.level.subgroup := by
    have := mul_mem hu hx.1
    rwa [mul_inv_cancel_left] at this
  have hdU : decomp ι (.inr v) g ∈ i.level.subgroup := by
    have := i.level.subgroup.isNormal'.conj_mem _ hxU t⁻¹
    rwa [show t⁻¹ * (t * decomp ι (.inr v) g * t⁻¹) * t⁻¹⁻¹ = decomp ι (.inr v) g by group]
      at this
  have hzx : freeCocycle Θ c (t * decomp ι (.inr v) g * t⁻¹) = 1 := by
    rw [cocycle_conj hact hz t hdU,
      freeCocycle_decomp_eq_one Θ hΘ hroots (hloc v) hc hcoc g hdU, smul_one]
  have hzk : freeCocycle Θ c (u⁻¹ * (t * decomp ι (.inr v) g * t⁻¹)) = 1 := by
    have h2 : proj ι j _ (c (u⁻¹ * (t * decomp ι (.inr v) g * t⁻¹))) = 1 := hx.2
    rw [freeCocycle, h2, map_one]
  have key := cocycle_mul_of_mem hact hz hu (u⁻¹ * (t * decomp ι (.inr v) g * t⁻¹))
  rw [mul_inv_cancel_left, hzx, hzk, mul_one] at key
  exact key.symm

/-- The crossed homomorphism is principal, the dual being coinduced. -/
theorem exists_freeCocycle_eq (Θ : free v₀ i →+ M ι j)
    (hΘ : ∀ (σ : Gal(AlgebraicClosure F/F)) ψ, Θ (σ • ψ) = σ • Θ ψ)
    (hroots : ∀ σ ∈ i.level.subgroup, ∀ x : AlgebraicClosure F,
      x ^ (i.level.order : ℕ) = 1 → σ x = x)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), LocalBandH1Vanishes ι (.inr v))
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)} (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ q : Dual F (free v₀ i), ∀ σ, freeCocycle Θ c σ = q⁻¹ * σ • q :=
  exists_coboundary_of_coinduced (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F))
    (fun _ hu y => smul_dual_of_mem hroots hu y) (freeCocycle Θ c) (freeCocycle_mul Θ hΘ hcoc)
    (freeCocycle_eq_one_of_mem Θ hΘ hroots hloc hc hcoc) dualAtOne prod_dualAtOne

end Cocycle

section Kernel

variable {i j : Index F}

/-- On an element killed by `Θ` and fixed by an element inverting the roots of unity, the
coboundary `q` takes a value of square one. -/
theorem sq_eval_eq_one (Θ : free v₀ i →+ M ι j)
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)} (q : Dual F (free v₀ i))
    (hq : ∀ σ, freeCocycle Θ c σ = q⁻¹ * σ • q) (T : free v₀ i) (hT : Θ T = 0)
    (σ : Gal(AlgebraicClosure F/F)) (hσT : σ⁻¹ • T = T)
    (hσ : ∀ x : AlgebraicClosure F, x ^ (i.level.order : ℕ) = 1 → σ x = x⁻¹) :
    q.eval T ^ 2 = 1 := by
  have h1 : (freeCocycle Θ c σ).eval T = 1 := by
    rw [freeCocycle, pull_eval, hT, LevelPoints.eval_zero]
  have h3 : σ • q.eval T = (q.eval T)⁻¹ :=
    Units.ext ((hσ _ (eval_pow_order q T)).trans (Units.val_inv_eq_inv_val _).symm)
  rw [hq σ, Dual.mul_eval, Dual.inv_eval, Dual.smul_eval, hσT, h3] at h1
  calc q.eval T ^ 2 = ((q.eval T)⁻¹ * (q.eval T)⁻¹)⁻¹ := by rw [mul_inv, inv_inv, sq]
    _ = 1 := by rw [h1, inv_one]

theorem quarterFun_mem {h : Index F} (hhi : h ≤ i)
    (hord : (i.level.order : ℕ) = 4 * h.level.order) (φ : free v₀ h) :
    (fun v θ => quarter (φ.val v (quotMap hhi.1 θ))) ∈ free v₀ i := by
  refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
  · have hv' : v ∉ freePlaces v₀ h := fun h' => hv (freePlaces_mono hhi h')
    change quarter (φ.val v _) = 0
    rw [φ.property.1 v hv' _, quarter_zero]
  · change (i.level.order : ℕ) • quarter _ = 0
    rw [hord, mul_comm, mul_smul, four_nsmul_quarter, φ.property.2]

/-- The coboundary `q` is trivial on the inflation of the kernel of `balance` from an index
whose exponent is a quarter of that of `i`. -/
theorem eval_inflFree_eq_one {h : Index F} (hhi : h ≤ i)
    (hord : (i.level.order : ℕ) = 4 * h.level.order) (Θ : free v₀ i →+ M ι j)
    (hΘ0 : ∀ T : free v₀ i, (∀ v θ, balance ι v₀ i T.val v θ = 0) → Θ T = 0)
    {c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)} (q : Dual F (free v₀ i))
    (hq : ∀ σ, freeCocycle Θ c σ = q⁻¹ * σ • q) (φ : free v₀ h)
    (hφ : ∀ v θ, balance ι v₀ h φ.val v θ = 0) :
    q.eval (inflFree v₀ hhi φ) = 1 := by
  let κ : free v₀ i := ⟨_, quarterFun_mem hhi hord φ⟩
  have hval (v : Place F) (θ : i.level.Quot) :
      κ.val v θ = quarter (φ.val v (quotMap hhi.1 θ)) := rfl
  have hfour : 4 • κ = inflFree v₀ hhi φ := by
    ext v θ
    exact four_nsmul_quarter _
  have hsym (w : InfinitePlace F) (θ : i.level.Quot) :
      κ.val (.inl w) (θ * conjQ ι i w) = κ.val (.inl w) θ := by
    rw [hval, hval, map_mul, quotMap_conjQ ι hhi w, free_inl_mul_conjQ_of_balance_eq_zero hφ]
  have hfin (u : HeightOneSpectrum (𝓞 F)) (θ : i.level.Quot) : κ.val (.inr u) θ = 0 := by
    rw [hval, free_inr_of_balance_eq_zero hφ, quarter_zero]
  have hpart (w : InfinitePlace F) (θ₀ : i.level.Quot) : q.eval (pairPart ι κ w θ₀) ^ 2 = 1 := by
    by_cases hw : (.inl w : Place F) ∈ freePlaces v₀ i
    · have hreal : w.IsReal := ((mem_freePlaces v₀).mp hw).2.2 w rfl
      exact sq_eval_eq_one Θ q hq _ (hΘ0 _ (balance_pairPart κ w θ₀)) (pairConj w θ₀)
        (pairConj_smul_pairPart κ w θ₀)
        (fun x hx => pairConj_apply w hreal θ₀ i.level.order.pos hx)
    · have h0 : pairPart ι κ w θ₀ = 0 := by
        ext v θ
        rw [pairPart_val, κ.property.1 _ hw θ₀]
        simp
      rw [h0, Dual.eval_zero, one_pow]
  calc q.eval (inflFree v₀ hhi φ) = (q.eval (2 • κ)) ^ 2 := by
        rw [← hfour, Dual.eval_nsmul, Dual.eval_nsmul, ← pow_mul]
    _ = (∏ w : InfinitePlace F, ∏ θ₀ : i.level.Quot, q.eval (pairPart ι κ w θ₀)) ^ 2 := by
        rw [← sum_pairPart κ hsym hfin, Dual.eval_sum]
        simp_rw [Dual.eval_sum]
    _ = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun w _ => ?_
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun θ₀ _ => hpart w θ₀

end Kernel

section Assembly

theorem balance_sub {i : Index F} (ψ φ : Place F → i.level.Quot → AddCircle (1 : ℚ))
    (v : Place F) (θ : i.level.Quot) :
    balance ι v₀ i (ψ - φ) v θ = balance ι v₀ i ψ v θ - balance ι v₀ i φ v θ := by
  refine eq_sub_of_add_eq ?_
  rw [← balance_add, sub_add_cancel]

/-- The lift of characters is equivariant up to the kernel of `balance`. -/
theorem balance_smul_lift_sub {h : Index F} (hv₀ : .inr v₀ ∈ h.places)
    (σ : Gal(AlgebraicClosure F/F)) (κ : M ι h) (v : Place F) (θ : h.level.Quot) :
    balance ι v₀ h (σ • lift v₀ κ - lift v₀ (σ • κ)).val v θ = 0 := by
  rw [AddSubgroup.coe_sub, balance_sub, balance_lift v₀ (σ • κ) hv₀, sub_eq_zero]
  change balance ι v₀ h (fun v θ => (lift v₀ κ).val v (σ⁻¹ • θ)) v θ = _
  rw [balance_smul, balance_lift v₀ κ hv₀, M.smul_val]

/-- At an index containing a finite place, the projection of a continuous crossed homomorphism
to the global rigid band is principal, given local vanishing at the finite places. -/
theorem exists_level_coboundary_of_mem
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), LocalBandH1Vanishes ι (.inr v))
    (c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)) (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) (h : Index F) (hv₀ : .inr v₀ ∈ h.places) :
    ∃ r : LevelPoints ι h (AlgebraicClosure F), ∀ σ, proj ι h _ (c σ) = r⁻¹ * σ • r := by
  have hhi : h ≤ rootIndex h := le_rootIndex h
  have hv₀i : .inr v₀ ∈ (rootIndex h).places := hv₀
  obtain ⟨j, hij, hplj, -, hdivj⟩ := exists_index_dvd_card_fibre ι (rootIndex h)
    ((rootIndex h).places.preimage Sum.inr Sum.inr_injective.injOn)
    (rootIndex h).level.order.pos
  have hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ (rootIndex h).places →
      ∀ τ, ((rootIndex h).level.order : ℕ) ∣
        (fibre (Index.atPlace_le ι hij (.inr u)) τ).card :=
    fun u hu τ => hdivj u (Finset.mem_preimage.mpr hu) τ
  obtain ⟨Θ, hΘ, hΘval⟩ : ∃ Θ : free v₀ (rootIndex h) →+ M ι j,
      (∀ (σ : Gal(AlgebraicClosure F/F)) ψ, Θ (σ • ψ) = σ • Θ ψ) ∧
      ∀ ψ v θ, (Θ ψ).val v θ = balance ι v₀ (rootIndex h) ψ.val v (quotMap hij.1 θ) :=
    ⟨toCharacters hij hplj hv₀i hdiv, toCharacters_smul hij hplj hv₀i hdiv,
      fun _ _ _ => rfl⟩
  have hΘ0 : ∀ T : free v₀ (rootIndex h),
      (∀ v θ, balance ι v₀ (rootIndex h) T.val v θ = 0) → Θ T = 0 :=
    fun T hT => Subtype.ext (funext fun v => funext fun θ => (hΘval T v θ).trans (hT v _))
  obtain ⟨q, hq⟩ := exists_freeCocycle_eq Θ hΘ (fun σ hσ x hx => rootIndex_fix hσ hx) hloc hc
    hcoc
  have hker := eval_inflFree_eq_one hhi (rootIndex_order h) Θ hΘ0 q hq
  let r : LevelPoints ι h (AlgebraicClosure F) :=
    LevelPoints.ofEval (fun κ => q.eval (inflFree v₀ hhi (lift v₀ κ)))
      (by rw [map_zero, map_zero, Dual.eval_zero])
      (fun a b => by rw [map_add, map_add, Dual.eval_add])
  have hr (κ : M ι h) : r.eval κ = q.eval (inflFree v₀ hhi (lift v₀ κ)) := rfl
  have hhj : h ≤ j := Index.trans hhi hij
  have hinf (κ : M ι h) : Θ (inflFree v₀ hhi (lift v₀ κ)) = inflate ι hhj κ := by
    ext v θ
    rw [hΘval, balance_inflFree hhi rfl, balance_lift v₀ κ hv₀, inflate_apply]
    obtain ⟨σ', rfl⟩ := QuotientGroup.mk_surjective θ
    rfl
  refine ⟨r, fun σ => ?_⟩
  ext κ : 1
  rw [← proj_transition hhj, LevelPoints.transition_eval, ← hinf]
  change (freeCocycle Θ c σ).eval (inflFree v₀ hhi (lift v₀ κ)) = _
  rw [hq σ, Dual.mul_eval, Dual.inv_eval, Dual.smul_eval, LevelPoints.mul_eval,
    LevelPoints.smul_eval]
  change _ = (r.eval κ)⁻¹ * _
  rw [hr, hr, ← inflFree_smul,
    show σ⁻¹ • lift v₀ κ = lift v₀ (σ⁻¹ • κ) + (σ⁻¹ • lift v₀ κ - lift v₀ (σ⁻¹ • κ)) by abel,
    map_add, Dual.eval_add, hker _ (balance_smul_lift_sub hv₀ σ⁻¹ κ), mul_one]

/-- Given local vanishing at the finite places, cofinally many finite-level projections of a
continuous crossed homomorphism to the global rigid band are principal. -/
theorem exists_level_coboundary
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), LocalBandH1Vanishes ι (.inr v))
    (c : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F)) (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) (h : Index F) :
    ∃ j, h ≤ j ∧ ∃ r : LevelPoints ι j (AlgebraicClosure F),
      ∀ σ, proj ι j _ (c σ) = r⁻¹ * σ • r := by
  classical
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (𝓞 F)
  let v₀ : HeightOneSpectrum (𝓞 F) :=
    ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩
  let h' : Index F := ⟨h.level, insert (Sum.inr v₀ : Place F) h.places⟩
  exact ⟨h', ⟨⟨le_rfl, dvd_rfl⟩, Finset.subset_insert _ _⟩,
    exists_level_coboundary_of_mem hloc c hc hcoc h'
      (Finset.mem_insert_self (Sum.inr v₀ : Place F) h.places)⟩

/-- Local vanishing at the finite places implies global vanishing for the global rigid band. -/
theorem globalBandH1Vanishes_of_localBandH1Vanishes
    (hloc : ∀ v : HeightOneSpectrum (𝓞 F), LocalBandH1Vanishes ι (.inr v)) :
    GlobalBandH1Vanishes ι :=
  globalBandH1Vanishes_of_forall_level fun c hc hcoc => exists_level_coboundary hloc c hc hcoc

end Assembly

end Langlands.Endoscopy.Rigid.Global
