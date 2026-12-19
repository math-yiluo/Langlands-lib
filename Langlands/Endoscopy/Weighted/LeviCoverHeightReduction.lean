import Langlands.Endoscopy.Weighted.LeviCoverHeightInputs
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel

/-! # Reduction of the actual heights on `L_sc` -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

namespace LeviCoverReduction

section Space

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a W : Submodule ℝ E)

/-- The space `(𝔞_L)ᗮ + W`. -/
def space : Submodule ℝ E := (centralSpace R)ᗮ ⊔ W

/-- The roots, as vectors of `space R W`. -/
def roots : Finset (space R W) := by
  classical
  exact R.subtype (· ∈ space R W)

/-- The Levi space in `space R W`. -/
def levi : Submodule ℝ (space R W) := a.comap (space R W).subtype

variable {R W}

omit [FiniteDimensional ℝ E] in
theorem mem_orthogonal_centralSpace {α : E} (hα : α ∈ R) : α ∈ (centralSpace R)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact mem_centralSpace_iff.1 hu α hα

omit [FiniteDimensional ℝ E] in
theorem mem_space {α : E} (hα : α ∈ R) : α ∈ space R W :=
  Submodule.mem_sup_left (mem_orthogonal_centralSpace hα)

omit [FiniteDimensional ℝ E] in
theorem mem_roots {β : space R W} : β ∈ roots R W ↔ (β : E) ∈ R := by
  classical
  simp [roots, Finset.mem_subtype]

omit [FiniteDimensional ℝ E] in
theorem image_roots : (space R W).subtypeₗᵢ '' (roots R W : Set (space R W)) = R := by
  ext α
  simp only [Set.mem_image, Finset.mem_coe, mem_roots, Submodule.coe_subtypeₗᵢ]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact hβ
  · intro hα
    exact ⟨⟨α, mem_space hα⟩, hα, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem isLeviCoverComparison :
    IsLeviCoverComparison (space R W).subtypeₗᵢ (roots R W) (levi R a W) R a where
  range := fun x hx => ⟨⟨x, Submodule.mem_sup_left hx⟩, rfl⟩
  roots := image_roots
  levi := rfl

/-- The roots of a subset of `space R W`, as vectors of `E`. -/
def toRoots (P : Finset (space R W)) : Finset E :=
  P.map (Function.Embedding.subtype _)

omit [FiniteDimensional ℝ E] in
theorem toRoots_posSet (x : space R W) :
    toRoots (posSet (roots R W) x) = posSet R (x : E) := by
  ext α
  rw [toRoots, Finset.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [posSet, Finset.mem_filter] at hβ ⊢
    exact ⟨mem_roots.1 hβ.1, by simpa [Submodule.coe_inner] using hβ.2⟩
  · intro hα
    rw [posSet, Finset.mem_filter] at hα
    refine ⟨⟨α, mem_space hα.1⟩, ?_, rfl⟩
    rw [posSet, Finset.mem_filter]
    exact ⟨mem_roots.2 hα.1, by simpa [Submodule.coe_inner] using hα.2⟩

variable {a}

theorem inner_eq_zero_of_restrictedRoot (hc : centralSpace R ≤ a) {β : space R W}
    (hβ : (β : E) ∈ R) (h0 : restrictedRoot (levi R a W) β = 0) (y : E) (hy : y ∈ a) :
    ⟪(β : E), y⟫ = 0 := by
  rw [restrictedRoot_eq_zero_iff_forall_inner] at h0
  set K := (centralSpace R)ᗮ
  have hz : y - K.starProjection y ∈ centralSpace R := by
    have h := K.sub_starProjection_mem_orthogonal y
    rwa [Submodule.orthogonal_orthogonal] at h
  have hKa : K.starProjection y ∈ a := by
    have : K.starProjection y = y - (y - K.starProjection y) := by abel
    rw [this]
    exact a.sub_mem hy (hc hz)
  have hKs : K.starProjection y ∈ space R W :=
    Submodule.mem_sup_left (K.starProjection_apply_mem y)
  have h1 : ⟪(β : E), K.starProjection y⟫ = 0 := by
    have := h0 ⟨K.starProjection y, hKs⟩ hKa
    simpa [Submodule.coe_inner] using this
  have h2 : ⟪(β : E), y - K.starProjection y⟫ = 0 := mem_centralSpace_iff.1 hz _ hβ
  have : y = K.starProjection y + (y - K.starProjection y) := by abel
  rw [this, inner_add_right, h1, h2, add_zero]

theorem isRegular_coe (hc : centralSpace R ≤ a) {x : space R W}
    (hx : IsRegular (roots R W) (levi R a W) x) : IsRegular R a (x : E) := by
  refine ⟨hx.1, fun α hα hne h0 => hne ?_⟩
  set β : space R W := ⟨α, mem_space hα⟩
  have hβ : β ∈ roots R W := mem_roots.2 hα
  have h0' : ⟪β, x⟫ = 0 := by simpa [Submodule.coe_inner] using h0
  by_contra hr
  exact hx.2 β hβ (fun h => hr ((restrictedRoot_eq_zero_iff_forall_inner a α).2
    (inner_eq_zero_of_restrictedRoot hc hα h))) h0'

theorem mem_parabolics_of_isRegular {x : E} (hx : IsRegular R a x) :
    posSet R x ∈ parabolics R a := by
  classical
  rw [parabolics, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.2 ?_, x, hx, rfl⟩
  rw [posSet]
  exact Finset.filter_subset _ _

/-- A chamber of `levi R a W` is a chamber of `a`, through `toRoots`. -/
theorem toRoots_mem_parabolics (hc : centralSpace R ≤ a) {P : Finset (space R W)}
    (hP : P ∈ parabolics (roots R W) (levi R a W)) :
    ∃ x : space R W, IsRegular R a (x : E) ∧ toRoots P = posSet R (x : E) := by
  classical
  rw [parabolics, Finset.mem_filter] at hP
  obtain ⟨-, x, hx, rfl⟩ := hP
  exact ⟨x, isRegular_coe hc hx, toRoots_posSet x⟩

end Space

section Extension

variable {Xc Yc : Type*} [AddCommGroup Xc] [AddCommGroup Yc]

/-- A real-valued homomorphism vanishing on the kernel of a homomorphism `res` whose image has
finite index factors through `res`. -/
theorem exists_comp_eq (res : Yc →+ Xc)
    (hfin : ∀ χ : Xc, ∃ n : ℕ, 0 < n ∧ ∃ χ' : Yc, res χ' = n • χ) (g : Yc →+ ℝ)
    (hg : ∀ ψ, res ψ = 0 → g ψ = 0) : ∃ h : Xc →+ ℝ, h.comp res = g := by
  choose n hn χ' hχ' using hfin
  have key : ∀ (χ : Xc) (k : ℕ) (ψ : Yc), 0 < k → res ψ = k • χ →
      g ψ / k = g (χ' χ) / n χ := by
    intro χ k ψ hk hψ
    have h0 : res ((n χ) • ψ - k • χ' χ) = 0 := by
      rw [map_sub, map_nsmul, map_nsmul, hψ, hχ', smul_smul, smul_smul, mul_comm, sub_self]
    have h1 := hg _ h0
    rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, sub_eq_zero] at h1
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hn' : (n χ : ℝ) ≠ 0 := by exact_mod_cast (hn χ).ne'
    rw [div_eq_div_iff hk' hn']
    linear_combination h1
  refine ⟨AddMonoidHom.mk' (fun χ => g (χ' χ) / n χ) ?_, ?_⟩
  · intro χ₁ χ₂
    have hψ : res ((n χ₂) • χ' χ₁ + (n χ₁) • χ' χ₂) = (n χ₁ * n χ₂) • (χ₁ + χ₂) := by
      rw [map_add, map_nsmul, map_nsmul, hχ', hχ', smul_smul, smul_smul, smul_add,
        mul_comm (n χ₂) (n χ₁)]
    have h := key (χ₁ + χ₂) _ _ (Nat.mul_pos (hn χ₁) (hn χ₂)) hψ
    have h1 : (n χ₁ : ℝ) ≠ 0 := by exact_mod_cast (hn χ₁).ne'
    have h2 : (n χ₂ : ℝ) ≠ 0 := by exact_mod_cast (hn χ₂).ne'
    rw [← h, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  · ext ψ
    have h := key (res ψ) 1 ψ one_pos (one_smul _ _).symm
    simp only [Nat.cast_one, div_one] at h
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply]
    exact h.symm

end Extension

section Characters

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M MS : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R : Finset E}
  {a : Submodule ℝ E} (HL : TwistedHeightData B U M R a)
  (res : rationalCharacters M →+ rationalCharacters MS)

/-- Precomposition with `res`. -/
def precomp : (rationalCharacters MS →+ ℝ) →ₗ[ℝ] (rationalCharacters M →+ ℝ) where
  toFun h := h.comp res
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map `h ↦ HL.project (h ∘ res)`, with values in `E`. -/
def coverProject : (rationalCharacters MS →+ ℝ) →ₗ[ℝ] E :=
  a.subtype ∘ₗ HL.project ∘ₗ precomp res

omit [IsAffine M.X.left] in
theorem coverProject_apply (h : rationalCharacters MS →+ ℝ) :
    coverProject HL res h = (HL.project (h.comp res) : E) := rfl

/-- A character of `M`, fixed by the identity automorphism. -/
def fixedOf (hθ : HL.θ = MulEquiv.refl _) (ψ : rationalCharacters M) :
    fixedCharacters M HL.θ :=
  ⟨ψ, fun m => by rw [hθ]; rfl⟩

variable {HL res}

omit [IsAffine M.X.left] in
theorem coverProject_injective (hθ : HL.θ = MulEquiv.refl _)
    (hfin : ∀ χ : rationalCharacters MS, ∃ n : ℕ, 0 < n ∧
      ∃ χ' : rationalCharacters M, res χ' = n • χ) :
    Function.Injective (coverProject HL res) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  have h0 : HL.project (h.comp res) = 0 := by
    rw [coverProject_apply] at hh
    exact_mod_cast hh
  have hres : ∀ ψ, h (res ψ) = 0 := fun ψ => by
    have h1 := HL.evaluate (fixedOf HL hθ ψ) (h.comp res)
    rw [h0, map_zero] at h1
    exact h1.symm
  refine AddMonoidHom.ext fun χ => ?_
  show h χ = 0
  obtain ⟨n, hn, χ', hχ'⟩ := hfin χ
  have h1 := hres χ'
  rw [hχ', map_nsmul, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn.ne')

omit [IsAffine M.X.left] in
theorem le_range_coverProject (hθ : HL.θ = MulEquiv.refl _)
    (hfin : ∀ χ : rationalCharacters MS, ∃ n : ℕ, 0 < n ∧
      ∃ χ' : rationalCharacters M, res χ' = n • χ)
    (hadd : ∀ x (hx : x ∈ a), ∃ g : rationalCharacters M →+ ℝ,
      ∀ ψ : fixedCharacters M HL.θ, HL.pair ψ ⟨x, hx⟩ = g ψ.val)
    (hkill : ∀ x (hx : x ∈ a), x ∈ (centralSpace R)ᗮ →
      ∀ ψ : fixedCharacters M HL.θ, res ψ.val = 0 → HL.pair ψ ⟨x, hx⟩ = 0) :
    a ⊓ (centralSpace R)ᗮ ≤ LinearMap.range (coverProject HL res) := by
  rintro x ⟨hxa, hxc⟩
  obtain ⟨g, hg⟩ := hadd x hxa
  obtain ⟨h, rfl⟩ := exists_comp_eq res hfin g (fun ψ hψ => by
    exact (hg (fixedOf HL hθ ψ)).symm.trans (hkill x hxa hxc _ hψ))
  refine ⟨h, ?_⟩
  have he : HL.project (h.comp res) = ⟨x, hxa⟩ :=
    HL.separates _ _ (fun χ => by rw [HL.evaluate, hg])
  rw [coverProject_apply, he]

variable (HL res)

/-- `coverProject`, with values in the Levi space of `space R W` for `W` its range. -/
def scProject :
    (rationalCharacters MS →+ ℝ) →ₗ[ℝ] levi R a (LinearMap.range (coverProject HL res)) :=
  LinearMap.codRestrict _
    (LinearMap.codRestrict _ (coverProject HL res)
      (fun h => Submodule.mem_sup_right (LinearMap.mem_range_self _ h)))
    (fun h => (HL.project (h.comp res)).2)

omit [IsAffine M.X.left] in
theorem scProject_coe (h : rationalCharacters MS →+ ℝ) :
    ((scProject HL res h : space R (LinearMap.range (coverProject HL res))) : E) =
      (HL.project (h.comp res) : E) := rfl

variable {HL res}

omit [IsAffine M.X.left] in
theorem scProject_bijective (hθ : HL.θ = MulEquiv.refl _)
    (hfin : ∀ χ : rationalCharacters MS, ∃ n : ℕ, 0 < n ∧
      ∃ χ' : rationalCharacters M, res χ' = n • χ)
    (hle : a ⊓ (centralSpace R)ᗮ ≤ LinearMap.range (coverProject HL res)) :
    Function.Bijective (scProject HL res) := by
  refine ⟨fun h₁ h₂ he => coverProject_injective hθ hfin ?_, ?_⟩
  · have := congrArg (fun x : levi R a (LinearMap.range (coverProject HL res)) =>
      (x.1.1 : E)) he
    exact this
  · rintro ⟨⟨x, hxs⟩, hxa⟩
    have hxa' : x ∈ a := hxa
    set W := LinearMap.range (coverProject HL res)
    have hWa : W ≤ a := by
      rintro _ ⟨h, rfl⟩
      exact (HL.project (h.comp res)).2
    have hx : x ∈ (W ⊔ (centralSpace R)ᗮ) ⊓ a := ⟨by rw [sup_comm]; exact hxs, hxa'⟩
    rw [sup_inf_assoc_of_le _ hWa] at hx
    have hle' : W ⊔ (centralSpace R)ᗮ ⊓ a ≤ W :=
      sup_le le_rfl (fun y hy => hle ⟨hy.2, hy.1⟩)
    have hxW : x ∈ W := hle' hx
    obtain ⟨h, hh⟩ := hxW
    exact ⟨h, Subtype.ext (Subtype.ext hh)⟩

/-- Evaluation of real-valued homomorphisms at a character. -/
def evalAt (χ : rationalCharacters MS) : (rationalCharacters MS →+ ℝ) →ₗ[ℝ] ℝ where
  toFun h := h χ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pairing of the characters of `MS` with the Levi space, inverse to `scProject`. -/
def scPair (hb : Function.Bijective (scProject HL res))
    (χ : fixedCharacters MS (MulEquiv.refl _)) :
    StrongDual ℝ (levi R a (LinearMap.range (coverProject HL res))) :=
  LinearMap.toContinuousLinearMap
    (evalAt χ.val ∘ₗ (LinearEquiv.ofBijective (scProject HL res) hb).symm.toLinearMap)

omit [IsAffine M.X.left] in
theorem scPair_scProject (hb : Function.Bijective (scProject HL res))
    (χ : fixedCharacters MS (MulEquiv.refl _)) (h : rationalCharacters MS →+ ℝ) :
    scPair hb χ (scProject HL res h) = h χ.val := by
  change evalAt χ.val ((LinearEquiv.ofBijective (scProject HL res) hb).symm
    (LinearEquiv.ofBijective (scProject HL res) hb h)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [IsAffine M.X.left] in
theorem scPair_separates (hb : Function.Bijective (scProject HL res))
    (x y : levi R a (LinearMap.range (coverProject HL res)))
    (hxy : ∀ χ, scPair hb χ x = scPair hb χ y) : x = y := by
  set e := LinearEquiv.ofBijective (scProject HL res) hb
  have he : e.symm x = e.symm y :=
    AddMonoidHom.ext fun χ => hxy ⟨χ, fun _ => rfl⟩
  exact e.symm.injective he

end Characters

section Density

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E}

/-- A point `y` of `a` with the signs of a regular point `h` on the roots that do not vanish at
`h` is regular, with the same positive roots. -/
theorem isRegular_and_posSet_eq_of_sign {a : Submodule ℝ E} {h y : E}
    (hh : IsRegular R a h) (hy : y ∈ a)
    (hs : ∀ α ∈ R, (0 < ⟪α, h⟫ → 0 < ⟪α, y⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, y⟫ < 0)) :
    IsRegular R a y ∧ posSet R y = posSet R h := by
  have hzero : ∀ α ∈ R, ⟪α, h⟫ = 0 → ⟪α, y⟫ = 0 := by
    intro α hα h0
    have hr : restrictedRoot a α = 0 := by
      by_contra hne
      exact hh.2 α hα hne h0
    rw [restrictedRoot, Submodule.orthogonalProjectionOnto_eq_zero_iff] at hr
    exact Submodule.inner_left_of_mem_orthogonal hy hr
  refine ⟨⟨hy, fun α hα hne => ?_⟩, ?_⟩
  · have hne' := hh.2 α hα hne
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact ((hs α hα).2 hlt).ne
    · exact ((hs α hα).1 hlt).ne'
  · ext α
    simp only [posSet, Finset.mem_filter]
    refine and_congr_right fun hα => ⟨fun hpos => ?_, (hs α hα).1⟩
    rcases lt_trichotomy ⟪α, h⟫ 0 with hlt | heq | hgt
    · exact absurd hpos (not_lt.mpr ((hs α hα).2 hlt).le)
    · exact absurd hpos (by rw [hzero α hα heq]; exact lt_irrefl 0)
    · exact hgt

/-- **Density of integral points in a chamber.** Let `a` be the real span of the values of an
additive map `w : Λ → E`. Every regular point `h` of `a` for a finite set `R` has a point `w ν`
of the lattice in its chamber: `w ν` is regular, with the same positive roots. -/
theorem exists_lattice_posSet_eq {Λ : Type*} [AddCommGroup Λ] (w : Λ →+ E) {h : E}
    (hh : IsRegular R (Submodule.span ℝ (Set.range w)) h) :
    ∃ ν : Λ, IsRegular R (Submodule.span ℝ (Set.range w)) (w ν) ∧
      posSet R (w ν) = posSet R h := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hh.1
  set s := c.support
  let Φ : (s → ℝ) → E := fun t => ∑ k : s, t k • w k
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
  let c' : s → ℝ := fun k => c k
  have hΦc : Φ c' = h := by
    rw [← hc, Finsupp.sum]
    exact (Finset.sum_coe_sort s (fun k => c k • w k))
  have hev : ∀ᶠ t in nhds c', ∀ α ∈ R,
      (0 < ⟪α, h⟫ → 0 < ⟪α, Φ t⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, Φ t⟫ < 0) := by
    rw [Filter.eventually_all_finset]
    intro α _
    have ht : Filter.Tendsto (fun t => ⟪α, Φ t⟫) (nhds c') (nhds ⟪α, h⟫) := by
      rw [← hΦc]
      exact (continuous_const.inner hΦ).tendsto c'
    refine Filter.Eventually.and ?_ ?_
    · by_cases hp : 0 < ⟪α, h⟫
      · filter_upwards [ht.eventually (lt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : ⟪α, h⟫ < 0
      · filter_upwards [ht.eventually (gt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
  have hDpos : (0 : ℝ) < D := lt_trans (one_div_pos.mpr hε) hD
  let n : s → ℤ := fun k => ⌊(D : ℝ) * c k⌋
  let t : s → ℝ := fun k => (n k : ℝ) / D
  have hdist : dist t c' < ε := by
    rw [dist_pi_lt_iff hε]
    intro k
    have h1 : (n k : ℝ) ≤ D * c k := Int.floor_le _
    have h2 : (D : ℝ) * c k < n k + 1 := Int.lt_floor_add_one _
    have h3 : 1 / (D : ℝ) < ε := by
      rw [div_lt_iff₀ hDpos]
      rw [div_lt_iff₀ hε] at hD
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : (n k : ℝ) / D ≤ c k := by rw [div_le_iff₀ hDpos]; linarith
      show (n k : ℝ) / D - c k < ε
      linarith
    · have : c k - (n k : ℝ) / D < 1 / D := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hDpos]
        linarith
      show c k - (n k : ℝ) / D < ε
      linarith
  have hsign := hball hdist
  let ν : Λ := ∑ k : s, n k • (k : Λ)
  have hν : w ν = (D : ℝ) • Φ t := by
    simp only [ν, map_sum, map_zsmul, Φ, t, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, mul_div_cancel₀ _ hDpos.ne']
  refine ⟨ν, isRegular_and_posSet_eq_of_sign hh (Submodule.subset_span ⟨ν, rfl⟩) ?_⟩
  intro α hα
  rw [hν, real_inner_smul_right]
  exact ⟨fun hp => mul_pos hDpos ((hsign α hα).1 hp),
    fun hp => mul_neg_of_pos_of_neg hDpos ((hsign α hα).2 hp)⟩

end Density

section Realization

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))}

/-- Composition with `f : A → A₀` on cocharacters, followed by the vector in `E`. -/
def subtorusVector (Rr : RootRealization i R) (f : A ⟶ A₀) : cocharacterLattice A →+ E where
  toFun ν := Rr.vector (ν ≫ f)
  map_zero' := by simp [RootRealization.vector]
  map_add' ν ν' := by simp [RootRealization.vector, Preadditive.add_comp, TensorProduct.tmul_add]

theorem subtorusSpace_eq (f : A ⟶ A₀) :
    Rr.subtorusSpace f = Submodule.span ℝ (Set.range (subtorusVector Rr f)) := rfl

/-- Two linear forms on the subtorus space agreeing on the vectors of cocharacters agree. -/
theorem linearMap_ext_subtorus {f : A ⟶ A₀} {ℓ₁ ℓ₂ : Rr.subtorusSpace f →ₗ[ℝ] ℝ}
    (h : ∀ ν, ℓ₁ ⟨Rr.vector (ν ≫ f), Rr.vector_mem_subtorusSpace f ν⟩ =
      ℓ₂ ⟨Rr.vector (ν ≫ f), Rr.vector_mem_subtorusSpace f ν⟩) : ℓ₁ = ℓ₂ := by
  ext ⟨x, hx⟩
  refine Submodule.span_induction (p := fun x hx => ℓ₁ ⟨x, hx⟩ = ℓ₂ ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨ν, rfl⟩
    exact h ν
  · exact (map_zero ℓ₁).trans (map_zero ℓ₂).symm
  · intro y z hy hz ihy ihz
    exact (map_add ℓ₁ ⟨y, hy⟩ ⟨z, hz⟩).trans
      ((congrArg₂ (· + ·) ihy ihz).trans (map_add ℓ₂ ⟨y, hy⟩ ⟨z, hz⟩).symm)
  · intro c y hy ihy
    exact (map_smul ℓ₁ c ⟨y, hy⟩).trans
      ((congrArg (c • ·) ihy).trans (map_smul ℓ₂ c ⟨y, hy⟩).symm)

/-- Restriction of characters along `fM : A → M`, as an additive map. -/
def restrictHom (fM : A.toGrp ⟶ M) : rationalCharacters M →+ characterLattice A :=
  (rationalCharacters.equivCharacterLattice A).toAddMonoidHom.comp (characterRestrict fM)

theorem restrictHom_apply (fM : A.toGrp ⟶ M) (χ : rationalCharacters M) :
    restrictHom fM χ = restrictCharacter fM χ := rfl

/-- A pairing realized by `A` is additive in the characters. -/
theorem exists_addMonoidHom_of_realizesPairing {f : A ⟶ A₀} {fM : A.toGrp ⟶ M}
    {θ : rationalPoints M ≃* rationalPoints M}
    {pair : fixedCharacters M θ → StrongDual ℝ (Rr.subtorusSpace f)}
    (hp : Rr.RealizesPairing f fM pair) (x : E) (hx : x ∈ Rr.subtorusSpace f) :
    ∃ g : rationalCharacters M →+ ℝ, ∀ ψ : fixedCharacters M θ, pair ψ ⟨x, hx⟩ = g ψ.val := by
  refine Submodule.span_induction (p := fun x hx => ∃ g : rationalCharacters M →+ ℝ,
    ∀ ψ : fixedCharacters M θ, pair ψ ⟨x, hx⟩ = g ψ.val) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨ν, rfl⟩
    refine ⟨(Int.castAddHom ℝ).comp
      (((latticePairing A).flip ν).toAddMonoidHom.comp (restrictHom fM)), fun ψ => ?_⟩
    rw [hp ψ ν]
    rfl
  · exact ⟨0, fun ψ => map_zero (pair ψ)⟩
  · rintro y z hy hz ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    exact ⟨g₁ + g₂, fun ψ => (map_add (pair ψ) ⟨y, hy⟩ ⟨z, hz⟩).trans
      (by rw [h₁, h₂]; rfl)⟩
  · rintro c y hy ⟨g, hg⟩
    exact ⟨c • g, fun ψ => (map_smul (pair ψ) c ⟨y, hy⟩).trans (by rw [hg]; rfl)⟩

end Realization

section Weyl

open TensorProduct

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))}

/-- The real linear form `t ↦ ⟨χ, t⟩` on `ℝ ⊗ X_*(A)` of a character `χ` of `A`. -/
def charFunctional (A : CommGroupScheme (Spec (CommRingCat.of F))) (χ : characterLattice A) :
    ℝ ⊗[ℤ] cocharacterLattice A →ₗ[ℝ] ℝ :=
  ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ latticePairing A χ).liftBaseChange ℝ

theorem charFunctional_tmul (χ : characterLattice A) (r : ℝ) (ν : cocharacterLattice A) :
    charFunctional A χ (r ⊗ₜ ν) = r * (latticePairing A χ ν : ℝ) := by
  simp [charFunctional, LinearMap.liftBaseChange_tmul]

variable [FiniteDimensional ℝ E]

/-- The vector of `Rr.space` representing the linear form of a character `χ` of `A₀`. -/
def charVector (Rr : RootRealization i R) (χ : characterLattice A₀) : Rr.space :=
  (InnerProductSpace.toDual ℝ Rr.space).symm
    (LinearMap.toContinuousLinearMap (charFunctional A₀ χ ∘ₗ Rr.equiv.symm.toLinearMap))

theorem inner_charVector (χ : characterLattice A₀) (ν : cocharacterLattice A₀) :
    ⟪(charVector Rr χ : E), Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  change ⟪((charVector Rr χ : Rr.space) : E), ((Rr.equiv (1 ⊗ₜ ν) : Rr.space) : E)⟫ = _
  rw [← Submodule.coe_inner, charVector, InnerProductSpace.toDual_symm_apply]
  simp [charFunctional_tmul]

omit [FiniteDimensional ℝ E] [IsAffineHom G.X.hom] in
/-- A character of `G`, restricted to `A₀`, is invariant under the normalizer of `A₀`. -/
theorem normalizingAut_comp_restrictCharacter (φ : rationalCharacters G)
    (n : normalizerPoints i) :
    (normalizingAut i n).hom ≫ restrictCharacter i φ = restrictCharacter i φ := by
  have hn := isNormalizingPoint_normalizingAut i n
  change Additive.ofMul (CommGroupScheme.groupHom (normalizingAut i n).hom ≫ i ≫
    Additive.toMul φ) = Additive.ofMul (i ≫ Additive.toMul φ)
  rw [← Category.assoc, ← hn, Category.assoc, rationalCharacters.comp_innerIso_hom]

/-- The vector of a character of `G` restricted to `A₀` is orthogonal to the roots, when the
inner product is invariant under the relative Weyl group. -/
theorem inner_root_charVector (hrefl : Rr.RealizesReflections) (φ : rationalCharacters G)
    {α : E} (hα : α ∈ R) : ⟪α, (charVector Rr (restrictCharacter i φ) : E)⟫ = 0 := by
  set w := charVector Rr (restrictCharacter i φ)
  have hw : ∀ ν, ⟪(w : E), Rr.vector ν⟫ =
      (latticePairing A₀ (restrictCharacter i φ) ν : ℝ) := inner_charVector _
  rcases (Rr.roots α).1 hα with hpad | ⟨hsp, -⟩
  · have hperp : α ∈ Rr.spaceᗮ := by
      rw [← Rr.padSpan]
      exact Submodule.subset_span hpad
    exact Submodule.inner_left_of_mem_orthogonal w.2 hperp
  · obtain ⟨n, hn⟩ := hrefl α hα hsp
    have hc : ∀ ν : cocharacterLattice A₀,
        (2 * ⟪Rr.vector ν, α⟫ / ⟪α, α⟫) * ⟪(w : E), α⟫ = 0 := by
      intro ν
      have h1 := hw (ν ≫ (normalizingAut i n).hom)
      rw [hn ν, inner_sub_right, real_inner_smul_right, hw ν, latticePairing_apply,
        latticePairing_apply, Category.assoc, normalizingAut_comp_restrictCharacter] at h1
      linarith
    by_contra hne
    have hne' : ⟪(w : E), α⟫ ≠ 0 := by rwa [real_inner_comm]
    have hz : ∀ t, ⟪α, (Rr.equiv t : E)⟫ / ⟪α, α⟫ = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul r ν =>
        have h2 := hc ν
        rw [mul_eq_zero, mul_div_assoc, mul_eq_zero] at h2
        have h3 : ⟪Rr.vector ν, α⟫ / ⟪α, α⟫ = 0 :=
          (h2.resolve_right hne').resolve_left two_ne_zero
        have h4 : (r ⊗ₜ[ℤ] ν : ℝ ⊗[ℤ] cocharacterLattice A₀) = r • (1 ⊗ₜ ν) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h3' : ⟪α, (Rr.equiv (1 ⊗ₜ ν) : E)⟫ / ⟪α, α⟫ = 0 := by
          rw [real_inner_comm]
          exact h3
        rw [h4, map_smul, Submodule.coe_smul, real_inner_smul_right, mul_div_assoc, h3',
          mul_zero]
      | add s t hs ht =>
        rw [map_add, Submodule.coe_add, inner_add_right, add_div, hs, ht, add_zero]
    have h5 := hz (Rr.equiv.symm w)
    rw [LinearEquiv.apply_symm_apply, div_eq_zero_iff] at h5
    rcases h5 with h5 | h5
    · exact hne h5
    · exact hne (by rw [inner_self_eq_zero.1 h5, inner_zero_left])

omit [IsAffineHom G.X.hom] in
/-- Restriction to `A` of a character of `G` restricted to `M`, computed through `A₀`. -/
theorem latticePairing_restrict {f : A ⟶ A₀} {fM : A.toGrp ⟶ M} {m : M ⟶ G}
    (hfM : fM ≫ m = CommGroupScheme.groupHom f ≫ i) (φ : rationalCharacters G)
    (ν : cocharacterLattice A) :
    latticePairing A (restrictCharacter fM (characterRestrict m φ)) ν =
      latticePairing A₀ (restrictCharacter i φ) (ν ≫ f) := by
  have h2 : restrictCharacter fM (characterRestrict m φ) =
      restrictCharacter (CommGroupScheme.groupHom f ≫ i) φ := by
    rw [← hfM]
    change Additive.ofMul (fM ≫ m ≫ Additive.toMul φ) =
      Additive.ofMul ((fM ≫ m) ≫ Additive.toMul φ)
    rw [Category.assoc]
  rw [h2, latticePairing_apply, latticePairing_apply, Category.assoc]
  change gmEndEquiv F (ν ≫ Additive.ofMul ((CommGroupScheme.groupHom f ≫ i) ≫
    Additive.toMul φ)) = gmEndEquiv F (ν ≫ Additive.ofMul (CommGroupScheme.groupHom f ≫ i ≫
    Additive.toMul φ))
  rw [Category.assoc]

/-- **Characters of `M` coming from `G` pair trivially with `(𝔞_G)ᗮ`.** If `n • ψ` is the
restriction of a character `φ` of `G`, then the realized pairing of `ψ` vanishes on the vectors of
the subtorus space orthogonal to the central space of the roots. -/
theorem pair_eq_zero_of_restrict (hrefl : Rr.RealizesReflections) {f : A ⟶ A₀}
    {fM : A.toGrp ⟶ M} {m : M ⟶ G} (hfM : fM ≫ m = CommGroupScheme.groupHom f ≫ i)
    {θ : rationalPoints M ≃* rationalPoints M}
    {pair : fixedCharacters M θ → StrongDual ℝ (Rr.subtorusSpace f)}
    (hp : Rr.RealizesPairing f fM pair) (ψ : fixedCharacters M θ) {n : ℕ} (hn : 0 < n)
    (φ : rationalCharacters G) (hφ : characterRestrict m φ = n • ψ.val)
    (x : E) (hx : x ∈ Rr.subtorusSpace f) (hxc : x ∈ (centralSpace R)ᗮ) :
    pair ψ ⟨x, hx⟩ = 0 := by
  set w := charVector Rr (restrictCharacter i φ)
  have hwc : (w : E) ∈ centralSpace R :=
    mem_centralSpace_iff.2 fun α hα => inner_root_charVector hrefl φ hα
  have hin : ∀ v, (innerₛₗ ℝ (w : E)) v = ⟪(w : E), v⟫ := fun v => rfl
  have key : (n : ℝ) • (pair ψ).toLinearMap =
      (innerₛₗ ℝ (w : E)) ∘ₗ (Rr.subtorusSpace f).subtype := by
    apply linearMap_ext_subtorus
    intro ν
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_subtype, smul_eq_mul]
    have h1 : restrictCharacter fM (n • ψ.val) = n • restrictCharacter fM ψ.val :=
      map_nsmul (restrictHom fM) n ψ.val
    rw [hin, hp ψ ν, inner_charVector, ← latticePairing_restrict hfM, hφ, h1, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have h := LinearMap.congr_fun key ⟨x, hx⟩
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, LinearMap.coe_comp,
    Function.comp_apply, Submodule.coe_subtype, smul_eq_mul] at h
  rw [hin, Submodule.inner_right_of_mem_orthogonal hwc hxc] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn.ne')

end Weyl

section Groups

variable {F : Type u} [Field F]

theorem map_comp_apply {H G K : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G) (g : G ⟶ K)
    (y : rationalPoints H) :
    rationalPoints.map (f ≫ g) y = rationalPoints.map g (rationalPoints.map f y) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem map_injective_of_mono {H G : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (hf : Mono f.hom.hom) : Function.Injective (rationalPoints.map f) := by
  intro y y' h
  exact (cancel_mono f.hom.hom).1 h

theorem ofAut_refl_ad_one {K : Type*} [Group K] (g : K) :
    (TwistedSpace.ofAut (MulEquiv.refl K)).ad 1 g = g := by
  change ((TwistedSpace.ofAut _).chart 1).symm ((TwistedSpace.ofAut _).rightChart 1 g) = g
  rw [Equiv.symm_apply_eq]
  change 1 * g = g * 1
  rw [one_mul, mul_one]

end Groups

end LeviCoverReduction

open LeviCoverReduction in
/-- **The reduction.** The two inputs give actual heights on `L_sc`. -/
theorem leviCoverHeightReduction : LeviCoverHeightReductionStatement.{u, v, w, w'} := by
  rintro ⟨hPos, hChar⟩
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A UD hK ho HD Q FLv UL hKL hoL FL hFL Cv FC
    Us hKs hos
  obtain ⟨-, -, hembed, hθ, hpair, hunip⟩ := hFL
  obtain ⟨⟨ML, hMLred, hML⟩, ⟨MR, hMRred, hMR⟩, hIw⟩ := hPos T P C L A FLv Cv FC
  obtain ⟨hfin, hext⟩ := hChar T P C L Cv
  have hcentral : centralSpace A.R ≤ centralSpace (leviRoots A.R Q) := fun y hy =>
    mem_centralSpace_iff.2 fun α hα => mem_centralSpace_iff.1 hy α
      (by classical rw [leviRoots, Finset.mem_filter] at hα; exact hα.1)
  have hca : centralSpace (leviRoots A.R Q) ≤ A.Rr.subtorusSpace A.V.f :=
    centralSpace_le_of_isLeviSpace
      (isLeviSpace_leviRoots_of_mem_faces A.rootSet A.leviSpace FLv.mem_faces)
  have hkill : ∀ x (hx : x ∈ A.Rr.subtorusSpace A.V.f), x ∈ (centralSpace (leviRoots A.R Q))ᗮ →
      ∀ ψ : fixedCharacters L.R FL.levi.θ, characterRestrict Cv.πR ψ.val = 0 →
        FL.levi.pair ψ ⟨x, hx⟩ = 0 := by
    intro x hx hxc ψ hψ
    obtain ⟨n, hn, φ, hφ⟩ := hext ψ.val hψ
    exact pair_eq_zero_of_restrict A.reflections A.V.inLevi hpair ψ hn φ hφ x hx
      (Submodule.orthogonal_le hcentral hxc)
  have hb := scProject_bijective hθ hfin (le_range_coverProject hθ hfin
    (fun x hx => exists_addMonoidHom_of_realizesPairing hpair x hx) hkill)
  have hmor : FC.rS ≫ FC.π ≫ FLv.incl = Cv.πR ≫ FLv.rL ≫ FLv.incl := by
    rw [FC.map, ← Category.assoc, FC.inLevi, ← Cv.leviMap, FLv.inLevi]
  have hmor' : Cv.πR ≫ FLv.rL ≫ FLv.incl = Cv.iR ≫ Cv.πD ≫ Cv.d := by
    rw [FLv.inLevi, Cv.leviMap]
  have hrS : ∀ r, rationalPoints.map FC.π (rationalPoints.map FC.rS r) =
      FL.levi.embedM (rationalPoints.map Cv.πR r) := by
    intro r
    rw [hembed]
    apply map_injective_of_mono FLv.incl FLv.represents.1
    simp only [← map_comp_apply, Category.assoc]
    rw [hmor]
  have hlevel : ∀ k ∈ Us.K, rationalPoints.map FC.π k ∈ UL.K := by
    intro k hk
    rw [hKs, Subgroup.mem_comap, ← Cv.level, Subgroup.mem_comap] at hk
    rw [hKL, Subgroup.mem_comap, hK, ← map_comp_apply, FC.map, map_comp_apply]
    exact hk
  have hinjR : Function.Injective (rationalPoints.map FC.rS) := by
    intro r r' h
    apply map_injective_of_mono Cv.iR Cv.representsR.1
    rw [← FC.inLevi, map_comp_apply, map_comp_apply, h]
  have hintR : ∀ r, FL.levi.embedM (rationalPoints.map Cv.πR r) ∈ UL.K →
      r ∈ MR.integralPoints := by
    intro r hr
    rw [hembed, hKL, Subgroup.mem_comap, hK, ← map_comp_apply, ← map_comp_apply,
      hmor', map_comp_apply] at hr
    rw [hMR, Subgroup.mem_comap, ← Cv.level, Subgroup.mem_comap]
    exact hr
  let sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FC.group))) Us
      Cv.leviSc (roots (leviRoots A.R Q) (LinearMap.range
        (coverProject FL.levi (characterRestrict Cv.πR))))
      (levi (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f) (LinearMap.range
        (coverProject FL.levi (characterRestrict Cv.πR)))) :=
    { ambient := ML
      levi := MR
      redG := hMLred
      redM := hMRred
      level := hKs.trans hML.symm
      embedM := rationalPoints.map FC.rS
      injective := hinjR
      θ := MulEquiv.refl _
      twist := fun r => by
        rw [hos]
        exact (ofAut_refl_ad_one _).symm
      levelM := by
        ext r
        rw [Subgroup.mem_comap, hKs, Subgroup.mem_comap, hMR, Subgroup.mem_comap,
          ← map_comp_apply, FC.inLevi]
      project := scProject FL.levi (characterRestrict Cv.πR)
      pair := scPair hb
      separates := scPair_separates hb
      evaluate := scPair_scProject hb
      N := fun S => (FL.levi.N (toRoots S)).comap (rationalPoints.map FC.π)
      normalizes := by
        intro S hS r u hu
        obtain ⟨x, hx, hSx⟩ := toRoots_mem_parabolics hca hS
        show rationalPoints.map FC.π _ ∈ FL.levi.N (toRoots S)
        rw [map_mul, map_mul, map_inv, hrS]
        exact FL.levi.normalizes _ (hSx ▸ mem_parabolics_of_isRegular hx) _ _ hu
      integral := by
        intro S hS u hu r hk
        obtain ⟨x, hx, hSx⟩ := toRoots_mem_parabolics hca hS
        have h1 := hlevel _ hk
        rw [map_mul, hrS] at h1
        have h2 := FL.levi.integral _ (hSx ▸ mem_parabolics_of_isRegular hx) _ hu _ h1
        rw [← FL.levi.levelM] at h2
        exact hintR r h2
      factor := by
        intro S hS g
        obtain ⟨x, hx, hSx⟩ := toRoots_mem_parabolics hca hS
        obtain ⟨ν, hν, hνx⟩ := exists_lattice_posSet_eq (subtorusVector A.Rr A.V.f) hx
        obtain ⟨u, r, k, hu, hk, rfl⟩ := hIw ν hν g
        refine ⟨r, u, ?_, k, ?_, rfl⟩
        · show rationalPoints.map FC.π u ∈ FL.levi.N (toRoots S)
          rw [hSx, ← hνx]
          change _ ∈ FL.levi.N (posSet (leviRoots A.R Q) (A.Rr.vector (ν ≫ A.V.f)))
          rw [hunip ν hν]
          exact hu
        · rw [hKs]
          exact hk }
  let data : LeviCoverHeightData FL.levi (TwistedSpace.ofAut (MulEquiv.refl _)) Us Cv.leviSc
      (roots (leviRoots A.R Q) (LinearMap.range
        (coverProject FL.levi (characterRestrict Cv.πR))))
      (levi (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f) (LinearMap.range
        (coverProject FL.levi (characterRestrict Cv.πR)))) :=
    { sc := sc
      iso := (space _ _).subtypeₗᵢ
      comparison := isLeviCoverComparison (A.Rr.subtorusSpace A.V.f)
      π := FC.π
      πM := Cv.πR
      level := hlevel
      embed := hrS
      unipotent := fun x _ u hu => by
        change rationalPoints.map FC.π u ∈ FL.levi.N (toRoots (posSet _ x)) at hu
        rw [toRoots_posSet] at hu
        exact hu
      project := fun _ => rfl }
  exact ⟨⟨_, _, _, data, rfl, rfl, rfl, rfl⟩⟩


end Langlands.Endoscopy.Weighted
