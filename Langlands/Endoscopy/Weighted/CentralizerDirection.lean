import Langlands.Endoscopy.Weighted.TwistedHeight
import Langlands.Endoscopy.Weighted.CentralizerWall

/-! # Direction of the height of a unipotent point in an adjacent chamber

Elementary inputs of the direction half of the positivity of negative heights: a character of
the Levi factor that extends to a group containing both unipotent radicals and trivial on them
and on the compact points pairs to zero with the height; a nonnegative quadratic form built from
the roots detects multiples of a vector; and a linear form vanishing on the lattice cocharacters
of the closed common wall of two adjacent chambers vanishes on the whole wall. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Plancherel Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

section Height

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance directionHeightTopology (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

variable {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E}

namespace TwistedHeightData

/-- A fixed character of the Levi factor whose absolute value extends, through a homomorphism
`incl : H → G(F)`, to a real character `w` of `H` that is trivial on the points of `H` lying over
the unipotent groups of two chambers `S`, `S'` and over the compact subgroup, pairs to zero with
the height in `S` of every point of the unipotent group of `S'`. -/
theorem pair_height_eq_zero_of_hom (D : TwistedHeightData B U M R a) {S S' : Finset E}
    (hS : S ∈ parabolics R a) {H : Type w'} [Group H] (incl : H →* rationalPoints G)
    (wt : H →* ℝ) (hN : ∀ u ∈ D.N S, ∃ h, incl h = u ∧ wt h = 1)
    (hN' : ∀ n ∈ D.N S', ∃ h, incl h = n ∧ wt h = 1) (hK : ∀ h, incl h ∈ U.K → wt h = 1)
    (χ : fixedCharacters M D.θ)
    (hχ : ∀ m, ∃ h, incl h = D.embedM m ∧
      wt h = LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χ.val m : F))
    {n : rationalPoints G} (hn : n ∈ D.N S') : D.pair χ (D.height n S) = 0 := by
  obtain ⟨m, u, hu, k, hk, rfl⟩ := D.factor S hS n
  obtain ⟨hu', hinclu, hwu⟩ := hN u hu
  obtain ⟨hn', hincln, hwn⟩ := hN' _ hn
  obtain ⟨hm', hinclm, hwm⟩ := hχ m
  have hinclk : incl ((hu' * hm')⁻¹ * hn') = k := by
    rw [map_mul, map_inv, map_mul, hinclu, hinclm, hincln]
    group
  have hwk := hK _ (hinclk ▸ hk)
  have hsplit : hn' = hu' * hm' * ((hu' * hm')⁻¹ * hn') := by group
  have hwm1 : wt hm' = 1 := by
    have h := congrArg wt hsplit
    rw [map_mul, map_mul, hwn, hwu, hwk] at h
    linarith
  have h := D.height_pair hS hu m hk χ
  rw [← hwm, hwm1] at h
  exact Real.exp_eq_one_iff _ |>.1 h

/-- A fixed character of absolute value at most one on the Levi component pairs nonpositively
with the height. -/
theorem pair_height_nonpos (D : TwistedHeightData B U M R a) {S : Finset E}
    (hS : S ∈ parabolics R a) {u : rationalPoints G} (hu : u ∈ D.N S) (m : rationalPoints M)
    {k : rationalPoints G} (hk : k ∈ U.K) (χ : fixedCharacters M D.θ)
    (hχ : LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χ.val m : F) ≤ 1) :
    D.pair χ (D.height (u * D.embedM m * k) S) ≤ 0 := by
  rw [← Real.exp_le_one_iff, D.height_pair hS hu m hk χ]
  exact hχ

end TwistedHeightData

end Height

section Linear

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `x` of a subspace `a` is a multiple of a nonzero `v ∈ a` when the nonnegative form
`B(y, z) = ∑_{β ∈ R} m_β ⟪β, y⟫ ⟪β, z⟫` (with positive weights `m_β`) pairs `x` and `v` to zero
with every vector of `a` orthogonal to `v`, and every vector of `a` orthogonal to all of `R` is
orthogonal to `x` and to `v`. -/
theorem exists_eq_smul_of_rootForm {a : Submodule ℝ E} (R : Finset E) (mβ : E → ℝ)
    (hm : ∀ β ∈ R, 0 < mβ β) {x v : E} (hx : x ∈ a) (hv : v ∈ a) (hv0 : v ≠ 0)
    (h1 : ∀ q ∈ a, ⟪v, q⟫ = 0 → ∑ β ∈ R, mβ β * ⟪β, q⟫ * ⟪β, x⟫ = 0)
    (h2 : ∀ q ∈ a, ⟪v, q⟫ = 0 → ∑ β ∈ R, mβ β * ⟪β, q⟫ * ⟪β, v⟫ = 0)
    (h3 : ∀ z ∈ a, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, x⟫ = 0 ∧ ⟪z, v⟫ = 0) :
    ∃ t : ℝ, x = t • v := by
  set t : ℝ := ⟪v, x⟫ / ⟪v, v⟫ with ht
  refine ⟨t, ?_⟩
  have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv0
  set y := x - t • v with hy
  have hya : y ∈ a := a.sub_mem hx (a.smul_mem t hv)
  have hvy : ⟪v, y⟫ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, ht, div_mul_cancel₀ _ hvv, sub_self]
  have hsq : ∑ β ∈ R, mβ β * ⟪β, y⟫ ^ 2 = 0 := by
    have e : ∀ β ∈ R, mβ β * ⟪β, y⟫ ^ 2 =
        mβ β * ⟪β, y⟫ * ⟪β, x⟫ - t * (mβ β * ⟪β, y⟫ * ⟪β, v⟫) := by
      intro β _
      rw [hy, inner_sub_right, inner_smul_right]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, h1 y hya hvy,
      h2 y hya hvy]
    ring
  have hβ : ∀ β ∈ R, ⟪β, y⟫ = 0 := by
    intro β hβR
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun β hβ => mul_nonneg (hm β hβ).le (sq_nonneg ⟪β, y⟫))).1 hsq β hβR
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (hm β hβR).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  obtain ⟨hyx, hyv⟩ := h3 y hya hβ
  have hyy : ⟪y, y⟫ = 0 := by
    conv_lhs => rw [hy]
    rw [inner_sub_right, inner_smul_right, hyx, hyv]
    ring
  have hy0 : y = 0 := inner_self_eq_zero.1 hyy
  rw [hy, sub_eq_zero] at hy0
  exact hy0

/-- If a linear form `φ` takes integer values on a family of vectors indexed by an additive
group, a linear form `g` vanishing on the members of the family in `ker φ` vanishes on
`ker φ ∩ span`. -/
theorem eq_zero_of_int_kernel {Λ : Type*} [AddCommGroup Λ] (V : Λ →+ E) (φ : E →ₗ[ℝ] ℝ)
    (hφ : ∀ y, ∃ z : ℤ, φ (V y) = z) (g : E →ₗ[ℝ] ℝ) (hg : ∀ y, φ (V y) = 0 → g (V y) = 0)
    {q : E} (hq : q ∈ Submodule.span ℝ (Set.range V)) (hφq : φ q = 0) : g q = 0 := by
  by_cases h0 : ∀ y, φ (V y) = 0
  · have hle : Submodule.span ℝ (Set.range V) ≤ LinearMap.ker g := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact hg y (h0 y)
    exact hle hq
  · obtain ⟨y₀, hy₀⟩ := not_forall.1 h0
    obtain ⟨z₀, hz₀⟩ := hφ y₀
    have hz₀' : (z₀ : ℝ) ≠ 0 := hz₀ ▸ hy₀
    set c : ℝ := g (V y₀) / z₀ with hc
    have hle : Submodule.span ℝ (Set.range V) ≤ LinearMap.ker (g - c • φ) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hφ y
      have hy' := hg (z₀ • y - z • y₀) (by
        rw [map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, hz, hz₀]
        simp only [zsmul_eq_mul]
        ring)
      rw [map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul] at hy'
      simp only [zsmul_eq_mul] at hy'
      change g (V y) - c * φ (V y) = 0
      rw [hz, hc]
      field_simp
      linarith
    have h := hle hq
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, hφq,
      smul_zero, sub_zero] at h
    exact h

/-- If a family of vectors pairs integrally with `x` and the sums of `c` over the integer fibres
of `β ↦ ⟪β, x⟫` all vanish, then `∑_β p(⟪β, x⟫) c_β = 0` for every function `p`. -/
theorem sum_mul_eq_zero_of_fibres {Idx : Type*} (W : Finset Idx) (val : Idx → ℝ)
    (hint : ∀ β ∈ W, ∃ z : ℤ, val β = z) (c : Idx → ℝ)
    (h : ∀ k : ℤ, ∑ β ∈ W.filter (fun β => val β = k), c β = 0) (p : ℝ → ℝ) :
    ∑ β ∈ W, p (val β) * c β = 0 := by
  classical
  have hval : ∀ β ∈ W, val β = ⌊val β⌋ := by
    intro β hβ
    obtain ⟨z, hz⟩ := hint β hβ
    rw [hz, Int.floor_intCast]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β => ⌊val β⌋)
    (t := W.image fun β => ⌊val β⌋) (fun β hβ => Finset.mem_image_of_mem _ hβ)]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hfil : (W.filter fun β => ⌊val β⌋ = k) = W.filter fun β => val β = k := by
    ext β
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hk⟩
      exact ⟨hβ, by rw [hval β hβ, hk]⟩
    · rintro ⟨hβ, hk⟩
      exact ⟨hβ, by rw [hk, Int.floor_intCast]⟩
  have hsum : ∑ β ∈ W.filter (fun β => ⌊val β⌋ = k), p (val β) * c β =
      p k * ∑ β ∈ W.filter (fun β => val β = k), c β := by
    rw [Finset.mul_sum, hfil]
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    rw [(Finset.mem_filter.1 hβ).2]
  rw [hsum, h k, mul_zero]

/-- If `a` is a Levi space of `R` and `d` is orthogonal to every root of `R` vanishing on `a`,
then `d` pairs with the restriction to `a` of any vector `α` as with `α` itself. -/
theorem inner_restrictedRoot_of_isLeviSpace [FiniteDimensional ℝ E] {R : Finset E}
    {a : Submodule ℝ E} (ha : IsLeviSpace R a) {d : E}
    (hd : ∀ α ∈ R, (∀ y ∈ a, ⟪α, y⟫ = 0) → ⟪d, α⟫ = 0) (α : E) :
    ⟪d, (restrictedRoot a α : E)⟫ = ⟪d, α⟫ := by
  classical
  obtain ⟨h₀, rfl⟩ := ha
  set R₀ := R.filter (fun α => ⟪α, h₀⟫ = 0) with hR₀
  set a := leviSpaceOf R h₀ with ha
  have hR₀a : ∀ β ∈ R₀, ∀ y ∈ a, ⟪β, y⟫ = 0 := by
    intro β hβ y hy
    have hy' := Submodule.mem_iInf _ |>.1 hy β
    have hy'' := Submodule.mem_iInf _ |>.1 hy' hβ
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hy''
  set Wsp := Submodule.span ℝ (R₀ : Set E) with hWsp
  have hWa : Wspᗮ ≤ a := by
    intro y hy
    refine Submodule.mem_iInf _ |>.2 (fun β => Submodule.mem_iInf _ |>.2 (fun hβ => ?_))
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2
      ((Submodule.mem_orthogonal _ _).1 hy β (Submodule.subset_span hβ))
  have haW : aᗮ ≤ Wsp := by
    have h := Submodule.orthogonal_le hWa
    rwa [Submodule.orthogonal_orthogonal] at h
  have hdW : ∀ x ∈ Wsp, ⟪d, x⟫ = 0 := by
    intro x hx
    refine Submodule.span_induction (fun β hβ => ?_) (by simp) (fun x z _ _ hx hz => ?_)
      (fun c x _ hx => ?_) hx
    · exact hd β (Finset.mem_filter.1 hβ).1 (hR₀a β hβ)
    · rw [inner_add_right, hx, hz, add_zero]
    · rw [inner_smul_right, hx, mul_zero]
  have hmem : α - (restrictedRoot a α : E) ∈ aᗮ :=
    a.sub_starProjection_mem_orthogonal α
  have h := hdW _ (haW hmem)
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

end Linear

namespace RootRealization

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Let `S`, `S'` be chambers of the subtorus space `𝔞` adjacent along `v`. A linear form that
vanishes at the vector `x` of every cocharacter in the closed common wall (`⟪v, x⟫ = 0`, and
every root whose restriction is not a multiple of `v` has at `x` the weak sign it has on `S`)
vanishes on the whole wall `𝔞 ∩ v^⊥`. -/
theorem eq_zero_of_closedWall (f : A ⟶ A₀) {S S' : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) (hS' : S' ∈ parabolics R (Rr.subtorusSpace f))
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v)
    (g : E →ₗ[ℝ] ℝ)
    (hg : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      (∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0)) →
      g (Rr.vector (q ≫ f)) = 0)
    {x : E} (hx : x ∈ Rr.subtorusSpace f) (hxv : ⟪(v : E), x⟫ = 0) : g x = 0 := by
  classical
  obtain ⟨ℓ, hℓv, hℓ⟩ := Rr.exists_wall_cocharacter f hS hS' hv
  have hSR : S ⊆ R := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
  obtain ⟨α₀, hα₀S, hα₀⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv.1).1
  have hα₀R := hSR hα₀S
  have hvα : ∀ y ∈ Rr.subtorusSpace f, ⟪(v : E), y⟫ = ⟪α₀, y⟫ := by
    intro y hy
    rw [← hα₀]
    exact inner_restrictedRoot_of_mem α₀ hy
  have hlat : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      g (Rr.vector (q ≫ f)) = 0 := by
    intro q hq
    set L := Rr.vector (ℓ ≫ f) with hL
    set Y := Rr.vector (q ≫ f) with hY
    let Nα : E → ℕ := fun α => ⌈|⟪α, Y⟫| / |⟪α, L⟫|⌉₊ + 1
    set N : ℕ := ∑ α ∈ R, Nα α with hNdef
    have hN : ∀ α ∈ R, ⟪α, L⟫ ≠ 0 → |⟪α, Y⟫| < N * |⟪α, L⟫| := by
      intro α hα hαL
      have hpos : 0 < |⟪α, L⟫| := abs_pos.2 hαL
      have h1 : |⟪α, Y⟫| / |⟪α, L⟫| < Nα α := by
        calc _ ≤ (⌈|⟪α, Y⟫| / |⟪α, L⟫|⌉₊ : ℝ) := Nat.le_ceil _
          _ < Nα α := by simp [Nα]
      have h2 : (Nα α : ℝ) ≤ N := by
        exact_mod_cast Finset.single_le_sum (f := Nα) (fun _ _ => Nat.zero_le _) hα
      rw [div_lt_iff₀ hpos] at h1
      nlinarith
    have hvec : Rr.vector ((N • ℓ + q) ≫ f) = (N : ℝ) • L + Y := by
      rw [← Rr.subtorusVectorHom_apply, map_add, map_nsmul, Rr.subtorusVectorHom_apply,
        Rr.subtorusVectorHom_apply, Nat.cast_smul_eq_nsmul]
    have hgL : g L = 0 :=
      hg ℓ hℓv (fun α hα hnm =>
        ⟨fun h => ((hℓ α hα hnm).1 h).le, fun h => ((hℓ α hα hnm).2 h).le⟩)
    have hgNY : g ((N : ℝ) • L + Y) = 0 := by
      have hvNY : ⟪(v : E), Rr.vector ((N • ℓ + q) ≫ f)⟫ = 0 := by
        rw [hvec, inner_add_right, inner_smul_right, hℓv, hq]
        simp
      rw [← hvec]
      refine hg _ hvNY (fun α hα hnm => ?_)
      rw [hvec, inner_add_right, inner_smul_right]
      have hc := neg_abs_le ⟪α, Y⟫
      have hc' := le_abs_self ⟪α, Y⟫
      constructor
      · intro hαS
        have hαL := (hℓ α hα hnm).1 hαS
        have hb := hN α hα hαL.ne'
        rw [abs_of_pos hαL] at hb
        linarith
      · intro hαS
        have hαL := (hℓ α hα hnm).2 hαS
        have hb := hN α hα hαL.ne
        rw [abs_of_neg hαL, mul_neg] at hb
        linarith
    rw [map_add, map_smul, hgL, smul_zero, zero_add] at hgNY
    exact hgNY
  let φ : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => ⟪α₀, y⟫
      map_add' := fun y z => inner_add_right _ _ _
      map_smul' := fun c y => by simp [inner_smul_right] }
  refine eq_zero_of_int_kernel (Rr.subtorusVectorHom f) φ
    (fun y => Rr.exists_int_inner_vector hα₀R (y ≫ f)) g (fun y hy => hlat y ?_) hx ?_
  · rw [hvα _ (Rr.vector_mem_subtorusSpace f y)]
    exact hy
  · show ⟪α₀, x⟫ = 0
    rw [← hvα x hx]
    exact hxv

/-- **Direction and sign of the height in an adjacent chamber.** Let `S`, `S'` be chambers of the
subtorus space `𝔞` adjacent along `v`, let `W` be a finite set of vectors with positive weights
`m_β` containing every root that does not vanish on `𝔞` and consisting of roots and vectors
vanishing on `𝔞`, and let `H ∈ 𝔞`. Suppose that for the vector `x` of every cocharacter in the
closed common wall and every integer `k`, the sums `∑_{⟪β, x⟫ = k} m_β β` are orthogonal to `H`
and to `v`; that for the vector `x` of every regular cocharacter of `S`,
`∑_{⟪β, x⟫ > 0} m_β ⟪β, H⟫ ≤ 0`; and that `H` is orthogonal to every vector of `𝔞` orthogonal to
all roots. Then `-H` is a nonnegative multiple of `v`. -/
theorem exists_neg_eq_smul_of_rootWeights (f : A ⟶ A₀) {S S' : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) (hS' : S' ∈ parabolics R (Rr.subtorusSpace f))
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v)
    (W : Finset E) (mW : E → ℝ) (hm : ∀ β ∈ W, 0 < mW β)
    (hRW : ∀ β ∈ R, β ∈ W ∨ ∀ y ∈ Rr.subtorusSpace f, ⟪β, y⟫ = 0)
    (hWR : ∀ β ∈ W, β ∈ R ∨ ∀ y ∈ Rr.subtorusSpace f, ⟪β, y⟫ = 0)
    {H : E} (hH : H ∈ Rr.subtorusSpace f)
    (hkill : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      (∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0)) →
      ∀ k : ℤ, ∑ β ∈ W.filter (fun β => ⟪β, Rr.vector (q ≫ f)⟫ = k), mW β * ⟪β, H⟫ = 0)
    (hrefl : ∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      (∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0)) →
      ∀ k : ℤ, ∑ β ∈ W.filter (fun β => ⟪β, Rr.vector (q ≫ f)⟫ = k), mW β * ⟪β, (v : E)⟫ = 0)
    (hsign : ∀ q : cocharacterLattice A,
      IsRegular R (Rr.subtorusSpace f) (Rr.vector (q ≫ f)) → posSet R (Rr.vector (q ≫ f)) = S →
      ∑ β ∈ W.filter (fun β => 0 < ⟪β, Rr.vector (q ≫ f)⟫), mW β * ⟪β, H⟫ ≤ 0)
    (hcentral : ∀ z ∈ Rr.subtorusSpace f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, H⟫ = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ -H = r • (v : E) := by
  classical
  obtain ⟨ℓ, hℓv, hℓ⟩ := Rr.exists_wall_cocharacter f hS hS' hv
  obtain ⟨τ, hτreg, hτpos⟩ := Rr.exists_regular_cocharacter f hS
  have hSR : S ⊆ R := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
  obtain ⟨α₀, hα₀S, hα₀⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv.1).1
  have hα₀R := hSR hα₀S
  have hmem : ∀ q : cocharacterLattice A, Rr.vector (q ≫ f) ∈ Rr.subtorusSpace f :=
    Rr.vector_mem_subtorusSpace f
  have hvα : ∀ y ∈ Rr.subtorusSpace f, ⟪(v : E), y⟫ = ⟪α₀, y⟫ := by
    intro y hy
    rw [← hα₀]
    exact inner_restrictedRoot_of_mem α₀ hy
  have hmul : ∀ β : E, ∀ c : ℝ, restrictedRoot (Rr.subtorusSpace f) β = c • v →
      ∀ y ∈ Rr.subtorusSpace f, ⟪β, y⟫ = c * ⟪(v : E), y⟫ := by
    intro β c hc y hy
    rw [← inner_restrictedRoot_of_mem β hy, hc, Submodule.coe_smul, real_inner_smul_left]
  have hint : ∀ q : cocharacterLattice A, ∀ β ∈ W, ∃ z : ℤ, ⟪β, Rr.vector (q ≫ f)⟫ = z := by
    intro q β hβ
    rcases hWR β hβ with h | h
    · exact Rr.exists_int_inner_vector h (q ≫ f)
    · exact ⟨0, by rw [h _ (hmem q)]; simp⟩
  have hτα₀ : 0 < ⟪α₀, Rr.vector (τ ≫ f)⟫ := by
    have h : α₀ ∈ posSet R (Rr.vector (τ ≫ f)) := hτpos ▸ hα₀S
    exact (Finset.mem_filter.1 h).2
  have hvτ : 0 < ⟪(v : E), Rr.vector (τ ≫ f)⟫ := by rw [hvα _ (hmem τ)]; exact hτα₀
  have hv0 : (v : E) ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hvτ
    exact lt_irrefl _ hvτ
  -- the root form pairs every wall vector to zero with `H` and with `v`
  have hform : ∀ y : E, (∀ q : cocharacterLattice A, ⟪(v : E), Rr.vector (q ≫ f)⟫ = 0 →
      (∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 ≤ ⟪α, Rr.vector (q ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (q ≫ f)⟫ ≤ 0)) →
      ∀ k : ℤ, ∑ β ∈ W.filter (fun β => ⟪β, Rr.vector (q ≫ f)⟫ = k), mW β * ⟪β, y⟫ = 0) →
      ∀ w₀ ∈ Rr.subtorusSpace f, ⟪(v : E), w₀⟫ = 0 → ∑ β ∈ W, mW β * ⟪β, w₀⟫ * ⟪β, y⟫ = 0 := by
    intro y hy w₀ hw₀ hvw₀
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun w₀ => ∑ β ∈ W, mW β * ⟪β, w₀⟫ * ⟪β, y⟫
        map_add' := fun x z => by
          simp only [inner_add_right, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring) }
    refine Rr.eq_zero_of_closedWall f hS hS' hv g (fun q hq hsg => ?_) hw₀ hvw₀
    have h := sum_mul_eq_zero_of_fibres W (fun β => ⟪β, Rr.vector (q ≫ f)⟫) (hint q)
      (fun β => mW β * ⟪β, y⟫) (hy q hq hsg) id
    change ∑ β ∈ W, mW β * ⟪β, Rr.vector (q ≫ f)⟫ * ⟪β, y⟫ = 0
    rw [← h]
    exact Finset.sum_congr rfl (fun β _ => by simp only [id]; ring)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, H = t • (v : E) := by
    refine exists_eq_smul_of_rootForm W mW hm hH v.2 hv0 (hform H hkill) (hform v hrefl) ?_
    intro z hz hzW
    have hzR : ∀ β ∈ R, ⟪β, z⟫ = 0 := fun β hβ => (hRW β hβ).elim (hzW β) (fun h => h z hz)
    refine ⟨hcentral z hz hzR, ?_⟩
    rw [real_inner_comm, hvα z hz]
    exact hzR α₀ hα₀R
  -- the sign
  set T := Rr.vector (τ ≫ f) with hT
  set L := Rr.vector (ℓ ≫ f) with hL
  have hsub : ∀ β ∈ W, 0 < ⟪β, L⟫ → 0 < ⟪β, T⟫ := by
    intro β hβ hβL
    rcases hWR β hβ with hβR | h
    · by_cases hnm : ∀ c : ℝ, restrictedRoot (Rr.subtorusSpace f) β ≠ c • v
      · by_cases hβS : β ∈ S
        · have h' : β ∈ posSet R T := hτpos ▸ hβS
          exact (Finset.mem_filter.1 h').2
        · exact absurd hβL (not_lt.2 ((hℓ β hβR hnm).2 hβS).le)
      · obtain ⟨c, hc⟩ := not_forall.1 hnm
        rw [hmul β c (not_not.1 hc) L (hmem ℓ), hℓv, mul_zero] at hβL
        exact absurd hβL (lt_irrefl 0)
    · rw [h L (hmem ℓ)] at hβL
      exact absurd hβL (lt_irrefl 0)
  have hfil : (W.filter fun β => 0 < ⟪β, T⟫).filter (fun β => 0 < ⟪β, L⟫) =
      W.filter fun β => 0 < ⟪β, L⟫ := by
    ext β
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hβ, -⟩, hβL⟩
      exact ⟨hβ, hβL⟩
    · rintro ⟨hβ, hβL⟩
      exact ⟨⟨hβ, hsub β hβ hβL⟩, hβL⟩
  have hzero : ∑ β ∈ W.filter (fun β => 0 < ⟪β, L⟫), mW β * ⟪β, H⟫ = 0 := by
    have hk := hkill ℓ hℓv (fun α hα hnm =>
      ⟨fun h => ((hℓ α hα hnm).1 h).le, fun h => ((hℓ α hα hnm).2 h).le⟩)
    have h := sum_mul_eq_zero_of_fibres W (fun β => ⟪β, L⟫) (hint ℓ)
      (fun β => mW β * ⟪β, H⟫) hk (fun r => if 0 < r then 1 else 0)
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl (fun β _ => ?_)).trans h
    split_ifs <;> simp
  set Q := (W.filter fun β => 0 < ⟪β, T⟫).filter (fun β => ¬ 0 < ⟪β, L⟫) with hQ
  have hQpos : ∀ β ∈ Q, 0 < mW β * ⟪β, (v : E)⟫ := by
    intro β hβQ
    obtain ⟨⟨hβ, hβT⟩, hβL⟩ := Finset.mem_filter.1 hβQ |>.imp_left Finset.mem_filter.1
    refine mul_pos (hm β hβ) ?_
    rcases hWR β hβ with hβR | h
    · by_cases hnm : ∀ c : ℝ, restrictedRoot (Rr.subtorusSpace f) β ≠ c • v
      · have hβS : β ∈ S := by
          have h' : β ∈ posSet R T := Finset.mem_filter.2 ⟨hβR, hβT⟩
          rwa [hτpos] at h'
        exact absurd ((hℓ β hβR hnm).1 hβS) hβL
      · obtain ⟨c, hc⟩ := not_forall.1 hnm
        have hc' := not_not.1 hc
        rw [hmul β c hc' T (hmem τ)] at hβT
        have hcpos : 0 < c := pos_of_mul_pos_left hβT hvτ.le
        rw [hmul β c hc' _ v.2]
        exact mul_pos hcpos (real_inner_self_pos.2 hv0)
    · rw [h T (hmem τ)] at hβT
      exact absurd hβT (lt_irrefl 0)
  have hα₀Q : α₀ ∈ Q := by
    have hα₀W : α₀ ∈ W := (hRW α₀ hα₀R).resolve_right (fun h => by
      rw [h _ (hmem τ)] at hτα₀
      exact lt_irrefl 0 hτα₀)
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hα₀W, hτα₀⟩, ?_⟩
    rw [← hvα _ (hmem ℓ), hℓv]
    exact lt_irrefl 0
  have hP : 0 < ∑ β ∈ Q, mW β * ⟪β, (v : E)⟫ := Finset.sum_pos hQpos ⟨α₀, hα₀Q⟩
  have hsum := hsign τ hτreg hτpos
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun β => 0 < ⟪β, L⟫), hfil, hzero, zero_add,
    ← hQ] at hsum
  have hQt : ∑ β ∈ Q, mW β * ⟪β, H⟫ = t * ∑ β ∈ Q, mW β * ⟪β, (v : E)⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [ht, inner_smul_right]
    ring
  rw [hQt] at hsum
  have ht0 : t ≤ 0 := by
    by_contra h
    have := mul_pos (lt_of_not_ge h) hP
    linarith
  exact ⟨-t, by linarith, by rw [ht, neg_smul]⟩

end RootRealization

end Langlands.Endoscopy.Weighted
