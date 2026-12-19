import Langlands.Endoscopy.Weighted.CoverRoots
import Langlands.Endoscopy.Weighted.IsometricWeight
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement
import Langlands.Endoscopy.Weighted.SimplyConnectedHeight

/-!
# The passage to the simply connected cover for the actual Levi heights

Proof of `SimplyConnectedPassageStatement` (Waldspurger §4.4, p. 147) from the two
group-theoretic inputs `CoverRestrictedRootStatement` and `CoverSubtorusSpaceStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace Topology TensorProduct
open Filter

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] twistedHeightTopology

section Density

variable {Es : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es] [FiniteDimensional ℝ Es]

omit [FiniteDimensional ℝ Es] in
/-- A finite family of rationals becomes integral after multiplication by a positive integer. -/
theorem exists_nat_mul_rat_eq_int {K : Type*} [Fintype K] (q : K → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ n : K → ℤ, ∀ k, (n k : ℝ) = N * (q k : ℝ) := by
  classical
  refine ⟨∏ k, (q k).den, Finset.prod_pos fun k _ => (q k).den_pos,
    fun k => (((∏ j, (q j).den) / (q k).den : ℕ) : ℤ) * (q k).num, fun k => ?_⟩
  have hd : (q k).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hden : ((q k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (q k).den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hden, Rat.cast_def]
  field_simp

/-- **Regular points of the lattice.** If `as` is the real span of the image of an additive map
`u : X → Es`, every chamber of `Rs` in `as` contains a regular point of the form `u ν`. -/
theorem exists_regular_apply {X : Type*} [AddCommGroup X] (u : X →+ Es)
    {as : Submodule ℝ Es} (has : as = Submodule.span ℝ (Set.range u)) {Rs : Finset Es} {y : Es}
    (hy : IsRegular Rs as y) :
    ∃ ν : X, IsRegular Rs as (u ν) ∧ posSet Rs (u ν) = posSet Rs y := by
  classical
  have hy' : y ∈ Submodule.span ℝ (Set.range u) := has ▸ hy.1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
  let s := c.support
  let S := Rs.filter fun β => restrictedRoot as β ≠ 0
  let φ : Es → (s → ℝ) → ℝ := fun β d => ∑ k : s, d k * ⟪β, u k⟫
  have hφc : ∀ β, φ β (fun k => c k) = ⟪β, y⟫ := by
    intro β
    rw [← hc, Finsupp.sum, inner_sum]
    simp only [φ, real_inner_smul_right]
    exact Finset.sum_coe_sort s fun k => c k * ⟪β, u k⟫
  have hcont : ∀ β, Continuous (φ β) := fun β =>
    continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  let O : Set (s → ℝ) := ⋂ β ∈ S, {d | 0 < φ β d * ⟪β, y⟫}
  have hO : IsOpen O := isOpen_biInter_finset fun β _ =>
    isOpen_lt continuous_const ((hcont β).mul continuous_const)
  have hcO : (fun k : s => c k) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
    intro β hβ
    rw [hφc]
    have hne := hy.2 β (Finset.mem_filter.1 hβ).1 (Finset.mem_filter.1 hβ).2
    exact mul_self_pos.2 hne
  have hdense : DenseRange (Pi.map fun _ : s => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hO ⟨_, hcO⟩
  obtain ⟨N, hN, n, hn⟩ := exists_nat_mul_rat_eq_int q
  let ν : X := ∑ k : s, n k • (k : X)
  have hinner : ∀ β, ⟪β, u ν⟫ = N * φ β (fun k => (q k : ℝ)) := by
    intro β
    simp only [ν, map_sum, map_zsmul, inner_sum, φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hn, mul_assoc]
  have hmem : u ν ∈ as := has ▸ Submodule.subset_span ⟨ν, rfl⟩
  have hpos : ∀ β ∈ S, 0 < ⟪β, u ν⟫ * ⟪β, y⟫ := by
    intro β hβ
    have hqβ : 0 < φ β (fun k => (q k : ℝ)) * ⟪β, y⟫ := by
      have := hq
      simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this β hβ
    rw [hinner, mul_assoc]
    exact mul_pos (Nat.cast_pos.2 hN) hqβ
  refine ⟨ν, ⟨hmem, fun β hβ hne => ?_⟩, Finset.filter_congr fun β hβ => ?_⟩
  · exact left_ne_zero_of_mul (hpos β (Finset.mem_filter.2 ⟨hβ, hne⟩)).ne'
  · by_cases h0 : restrictedRoot as β = 0
    · rw [(restrictedRoot_eq_zero_iff_forall_inner as β).1 h0 _ hmem,
        (restrictedRoot_eq_zero_iff_forall_inner as β).1 h0 _ hy.1]
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hpos β (Finset.mem_filter.2 ⟨hβ, h0⟩))
        with h | h
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
      · exact ⟨fun h' => absurd h' (not_lt.2 h.1.le), fun h' => absurd h' (not_lt.2 h.2.le)⟩

end Density

section Gram

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Es : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es]
  (u : X → Es) (v : X → E) (h : ∀ ν ν', ⟪u ν, u ν'⟫ = ⟪v ν, v ν'⟫)

include h in
theorem inner_linearCombination_eq (c d : X →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ u c, Finsupp.linearCombination ℝ u d⟫ =
      ⟪Finsupp.linearCombination ℝ v c, Finsupp.linearCombination ℝ v d⟫ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h]

include h in
theorem ker_linearCombination_le :
    LinearMap.ker (Finsupp.linearCombination ℝ u) ≤
      LinearMap.ker (Finsupp.linearCombination ℝ v) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_linearCombination_eq u v h, hc, inner_zero_left]

/-- The linear map on the span of the `u ν` sending `u ν` to `v ν`. -/
def gramMap : LinearMap.range (Finsupp.linearCombination ℝ u) →ₗ[ℝ] E :=
  (LinearMap.ker (Finsupp.linearCombination ℝ u)).liftQ (Finsupp.linearCombination ℝ v)
      (ker_linearCombination_le u v h) ∘ₗ
    (Finsupp.linearCombination ℝ u).quotKerEquivRange.symm.toLinearMap

theorem gramMap_apply (x : LinearMap.range (Finsupp.linearCombination ℝ u)) (c : X →₀ ℝ)
    (hx : (x : Es) = Finsupp.linearCombination ℝ u c) :
    gramMap u v h x = Finsupp.linearCombination ℝ v c := by
  obtain rfl : x = ⟨_, LinearMap.mem_range_self _ c⟩ := Subtype.ext hx
  simp only [gramMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

theorem gramMap_inner (x y : LinearMap.range (Finsupp.linearCombination ℝ u)) :
    ⟪gramMap u v h x, gramMap u v h y⟫ = ⟪x, y⟫ := by
  obtain ⟨c, hc⟩ := x.2
  obtain ⟨d, hd⟩ := y.2
  rw [gramMap_apply u v h x c hc.symm, gramMap_apply u v h y d hd.symm, Submodule.coe_inner,
    ← hc, ← hd]
  exact (inner_linearCombination_eq u v h c d).symm

variable {as : Submodule ℝ Es} (has : as = Submodule.span ℝ (Set.range u))
  {a : Submodule ℝ E} (ha : ∀ ν, v ν ∈ a)

include has in
theorem range_linearCombination_eq :
    as = LinearMap.range (Finsupp.linearCombination ℝ u) :=
  has.trans (Finsupp.range_linearCombination ℝ).symm

/-- The linear map `as → E` extending `u ν ↦ v ν`. -/
def gramMapE : as →ₗ[ℝ] E :=
  gramMap u v h ∘ₗ (LinearEquiv.ofEq _ _ (range_linearCombination_eq u has)).toLinearMap

include ha in
theorem gramMapE_mem (x : as) : gramMapE u v h has x ∈ a := by
  obtain ⟨c, hc⟩ := (LinearEquiv.ofEq _ _ (range_linearCombination_eq u has) x).2
  have : gramMapE u v h has x = Finsupp.linearCombination ℝ v c :=
    gramMap_apply u v h _ c hc.symm
  rw [this]
  have hle : Submodule.span ℝ (Set.range v) ≤ a := Submodule.span_le.2 (by
    rintro _ ⟨ν, rfl⟩
    exact ha ν)
  exact hle ((Finsupp.range_linearCombination ℝ (v := v)) ▸ LinearMap.mem_range_self _ c)

/-- **The isometry `𝔞_{R_sc} → 𝔞_R` of the Gram identity.** If the vectors `u ν` and `v ν`
have the same Gram matrix, `u ν ↦ v ν` extends to a linear isometry from the span `as` of the
`u ν` to any subspace `a` containing the `v ν`. -/
def gramIsometry : as →ₗᵢ[ℝ] a :=
  (LinearMap.codRestrict a (gramMapE u v h has) (gramMapE_mem u v h has ha)).isometryOfInner
    fun x y => by
      rw [Submodule.coe_inner]
      simp only [LinearMap.codRestrict_apply]
      rw [gramMapE, LinearMap.comp_apply, LinearMap.comp_apply, gramMap_inner,
        Submodule.coe_inner, Submodule.coe_inner]
      rfl

theorem gramIsometry_apply (x : as) (c : X →₀ ℝ)
    (hx : (x : Es) = Finsupp.linearCombination ℝ u c) :
    ((gramIsometry u v h has ha x : a) : E) = Finsupp.linearCombination ℝ v c :=
  gramMap_apply u v h _ c hx

theorem gramIsometry_apply_single (x : as) (ν : X) (hx : (x : Es) = u ν) :
    ((gramIsometry u v h has ha x : a) : E) = v ν := by
  classical
  rw [gramIsometry_apply u v h has ha x (Finsupp.single ν 1)
    (by rw [hx, Finsupp.linearCombination_single, one_smul]),
    Finsupp.linearCombination_single, one_smul]

theorem exists_gramIsometry_eq {z : E} (hz : z ∈ Submodule.span ℝ (Set.range v)) :
    ∃ y : as, ((gramIsometry u v h has ha y : a) : E) = z := by
  rw [← Finsupp.range_linearCombination] at hz
  obtain ⟨c, rfl⟩ := hz
  have hy : Finsupp.linearCombination ℝ u c ∈ as := by
    rw [range_linearCombination_eq u has]
    exact LinearMap.mem_range_self _ c
  exact ⟨⟨_, hy⟩, gramIsometry_apply u v h has ha _ c rfl⟩

theorem inner_gramIsometry {α : E} {β : Es} (hαβ : ∀ ν, ⟪α, v ν⟫ = ⟪β, u ν⟫) (y : as) :
    ⟪α, ((gramIsometry u v h has ha y : a) : E)⟫ = ⟪β, (y : Es)⟫ := by
  have hy : (y : Es) ∈ LinearMap.range (Finsupp.linearCombination ℝ u) := by
    rw [← range_linearCombination_eq u has]
    exact y.2
  obtain ⟨c, hc⟩ := hy
  rw [gramIsometry_apply u v h has ha y c hc.symm, ← hc]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right, hαβ]

/-- Two linear forms on the span of the `u ν` agree when they agree at the `u ν`. -/
theorem linearMap_ext_of_span {as : Submodule ℝ Es} (has : as = Submodule.span ℝ (Set.range u))
    {f g : as →ₗ[ℝ] ℝ} (hfg : ∀ ν (hν : u ν ∈ as), f ⟨u ν, hν⟩ = g ⟨u ν, hν⟩) (y : as) :
    f y = g y := by
  have hy : (y : Es) ∈ LinearMap.range (Finsupp.linearCombination ℝ u) := by
    rw [← range_linearCombination_eq u has]
    exact y.2
  obtain ⟨c, hc⟩ := hy
  have hmem : ∀ ν, u ν ∈ as := fun ν => has ▸ Submodule.subset_span ⟨ν, rfl⟩
  have hy' : y = ∑ k ∈ c.support, c k • (⟨u k, hmem k⟩ : as) := by
    ext
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  rw [hy', map_sum, map_sum]
  simp only [map_smul, hfg]

end Gram

/-- The restricted root of `α` on `a` is the image of that of `β` on `as` when it lies in the
image of the isometry `J` and `α` pairs with `J y` as `β` with `y`. -/
theorem restrictedRoot_eq_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Es : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es]
    [FiniteDimensional ℝ Es] {a : Submodule ℝ E} {as : Submodule ℝ Es} (J : as →ₗᵢ[ℝ] a)
    {α : E} {β : Es} {y₀ : as} (hy₀ : J y₀ = restrictedRoot a α)
    (h : ∀ y, ⟪α, ((J y : a) : E)⟫ = ⟪β, (y : Es)⟫) :
    restrictedRoot a α = J (restrictedRoot as β) := by
  rw [← hy₀]
  congr 1
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_restrictedRoot_subtype, ← h, ← inner_restrictedRoot_subtype, ← hy₀,
    LinearIsometry.inner_map_map]

section Realization

variable {F : Type*} [Field F] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R)

omit [FiniteDimensional ℝ E] [IsAffineHom G.X.hom] in
/-- Two compositions with the same character give the same pairing. -/
theorem latticePairing_comp_eq {A B A' : CommGroupScheme (Spec (CommRingCat.of F))}
    {g : B ⟶ A} {g' : B ⟶ A'} {χ : characterLattice A} {χ' : characterLattice A'}
    (h : g ≫ χ = g' ≫ χ') (ν : cocharacterLattice B) :
    latticePairing A χ (ν ≫ g) = latticePairing A' χ' (ν ≫ g') := by
  simp only [latticePairing, LinearMap.mk₂_apply, Category.assoc, h]

namespace RootRealization

omit [FiniteDimensional ℝ E] in
private theorem vector_add (ν ν' : cocharacterLattice A₀) :
    Rr.vector (ν + ν') = Rr.vector ν + Rr.vector ν' := by
  simp only [vector, TensorProduct.tmul_add, map_add, Submodule.coe_add]

omit [FiniteDimensional ℝ E] in
private theorem vector_zero : Rr.vector 0 = 0 := by
  simp only [vector, TensorProduct.tmul_zero, map_zero, Submodule.coe_zero]

omit [FiniteDimensional ℝ E] in
private theorem subtorusSpace_le_space {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ A₀) :
    Rr.subtorusSpace f ≤ Rr.space :=
  Submodule.span_le.2 (by
    rintro _ ⟨ν, rfl⟩
    exact (Rr.equiv _).2)

theorem restrictedRoot_eq_zero_of_mem_pad {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ A₀) {α : E} (hα : α ∈ Rr.pad) : restrictedRoot (Rr.subtorusSpace f) α = 0 := by
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  intro x hx
  have hα' : α ∈ Rr.spaceᗮ := Rr.padSpan ▸ Submodule.subset_span hα
  exact (Submodule.mem_orthogonal' _ _).1 hα' x (Rr.subtorusSpace_le_space f hx)

/-- A root with nonzero restriction to a subtorus space is realized by a relative root. -/
theorem exists_relativeRoot_of_restrictedRoot_ne_zero
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ A₀)
    {α : E} (hα : α ∈ R) (hne : restrictedRoot (Rr.subtorusSpace f) α ≠ 0) :
    ∃ χ ∈ relativeRoots i, ∀ ν, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  rcases (Rr.roots α).1 hα with h | ⟨-, χ, hχ, h⟩
  · exact absurd (Rr.restrictedRoot_eq_zero_of_mem_pad f h) hne
  · exact ⟨χ, hχ, h⟩

/-- Every character is represented, through the pairing, by a vector of the realized space. -/
theorem exists_inner_eq_latticePairing (χ : characterLattice A₀) :
    ∃ α ∈ Rr.space, ∀ ν, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  let g : cocharacterLattice A₀ →ₗ[ℤ] ℝ :=
    (Int.castAddHom ℝ).toIntLinearMap ∘ₗ latticePairing A₀ χ
  let φ : (ℝ ⊗[ℤ] cocharacterLattice A₀) →ₗ[ℝ] ℝ :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℝ _ g)
  let ℓ : Rr.space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (φ ∘ₗ Rr.equiv.symm.toLinearMap)
  refine ⟨((InnerProductSpace.toDual ℝ Rr.space).symm ℓ : E), Submodule.coe_mem _, fun ν => ?_⟩
  have hv : Rr.vector ν = ((Rr.equiv (1 ⊗ₜ ν) : Rr.space) : E) := rfl
  rw [hv, ← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
  simp [ℓ, φ, g]

/-- Every relative root is realized by a root. -/
theorem exists_mem_of_relativeRoot {χ : characterLattice A₀} (hχ : χ ∈ relativeRoots i) :
    ∃ α ∈ R, ∀ ν, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ) := by
  obtain ⟨α, hα, h⟩ := Rr.exists_inner_eq_latticePairing χ
  exact ⟨α, (Rr.roots α).2 (Or.inr ⟨hα, χ, hχ, h⟩), h⟩

end RootRealization

end Realization

section Cover

open Classical

universe u v w w'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {FLv : FaceLevi Rr V Q} {CL : CoverLevi FLv}
  (CA : CoverArrangement.{u, v, w, w'} CL)

namespace CoverArrangement

/-- The vector of `Es` of a cocharacter of `A_{R_sc}`. -/
def coverVector : cocharacterLattice CA.Vs.torus →+ CA.Es where
  toFun ν := CA.Rrs.vector (ν ≫ CA.Vs.f)
  map_zero' := by rw [Limits.zero_comp, RootRealization.vector_zero]
  map_add' ν ν' := by rw [Preadditive.add_comp, RootRealization.vector_add]

/-- The vector of `E` of the image under `τ` of a cocharacter of `A_{R_sc}`. -/
def baseVector (ν : cocharacterLattice CA.Vs.torus) : E := Rr.vector (ν ≫ CA.τ ≫ V.f)

omit [FiniteDimensional ℝ E] in
theorem baseVector_mem (ν : cocharacterLattice CA.Vs.torus) :
    CA.baseVector ν ∈ Rr.subtorusSpace V.f := by
  have := Rr.vector_mem_subtorusSpace V.f (ν ≫ CA.τ)
  rwa [Category.assoc] at this

omit [FiniteDimensional ℝ E] in
theorem subtorusSpace_eq :
    CA.Rrs.subtorusSpace CA.Vs.f = Submodule.span ℝ (Set.range CA.coverVector) := rfl

omit [FiniteDimensional ℝ E] in
theorem inner_coverVector (ν ν' : cocharacterLattice CA.Vs.torus) :
    ⟪CA.coverVector ν, CA.coverVector ν'⟫ = ⟪CA.baseVector ν, CA.baseVector ν'⟫ :=
  CA.inner_eq ν ν'

/-- **The isometry `𝔞_{R_sc} → 𝔞_R`** induced by `τ`: it sends the vector of a cocharacter `ν`
of `A_{R_sc}` to the vector of `τ ∘ ν`. -/
def isometry : CA.Rrs.subtorusSpace CA.Vs.f →ₗᵢ[ℝ] Rr.subtorusSpace V.f :=
  gramIsometry CA.coverVector CA.baseVector CA.inner_coverVector CA.subtorusSpace_eq
    CA.baseVector_mem

omit [FiniteDimensional ℝ E] in
theorem isometry_apply_vector (ν : cocharacterLattice CA.Vs.torus) :
    ((CA.isometry ⟨CA.Rrs.vector (ν ≫ CA.Vs.f), CA.Rrs.vector_mem_subtorusSpace _ ν⟩ :
      Rr.subtorusSpace V.f) : E) = Rr.vector ((ν ≫ CA.τ) ≫ V.f) := by
  rw [Category.assoc]
  exact gramIsometry_apply_single _ _ _ _ _ _ ν rfl

omit [FiniteDimensional ℝ E] in
/-- `α` pairs with the image of `y` as `β` with `y`, when the characters they realize
correspond through `τ`. -/
theorem inner_isometry {α : E} {β : CA.Es} {χ : characterLattice A₀}
    {χs : characterLattice CA.A₀s}
    (hα : ∀ ν, ⟪α, Rr.vector ν⟫ = (latticePairing A₀ χ ν : ℝ))
    (hβ : ∀ ν, ⟪β, CA.Rrs.vector ν⟫ = (latticePairing CA.A₀s χs ν : ℝ))
    (hχ : CA.τ ≫ V.f ≫ χ = CA.Vs.f ≫ χs) (y : CA.Rrs.subtorusSpace CA.Vs.f) :
    ⟪α, ((CA.isometry y : Rr.subtorusSpace V.f) : E)⟫ = ⟪β, (y : CA.Es)⟫ := by
  refine inner_gramIsometry _ _ _ _ _ (fun ν => ?_) y
  change ⟪α, Rr.vector (ν ≫ CA.τ ≫ V.f)⟫ = ⟪β, CA.Rrs.vector (ν ≫ CA.Vs.f)⟫
  have h := latticePairing_comp_eq (g := CA.τ ≫ V.f) (g' := CA.Vs.f) (χ := χ) (χ' := χs)
    (by rw [Category.assoc]; exact hχ) ν
  rw [hα, hβ, h]

/-- Every restricted root of `R` lies in the image of the isometry, given that the vectors of
`𝔞_R` orthogonal to the central space of `R` come from `A_{R_sc}`. -/
theorem exists_isometry_eq_restrictedRoot
    (hlevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (hF2 : Rr.subtorusSpace V.f ⊓ (centralSpace R)ᗮ ≤ Rr.subtorusSpace (CA.τ ≫ V.f))
    {α : E} (hα : α ∈ R) :
    ∃ y₀, CA.isometry y₀ = restrictedRoot (Rr.subtorusSpace V.f) α := by
  have hmem : ((restrictedRoot (Rr.subtorusSpace V.f) α : Rr.subtorusSpace V.f) : E) ∈
      Rr.subtorusSpace (CA.τ ≫ V.f) :=
    hF2 ⟨Submodule.coe_mem _,
      restrictedRoot_mem_orthogonal_centralSpace (centralSpace_le_of_isLeviSpace hlevi) hα⟩
  obtain ⟨y₀, hy₀⟩ := exists_gramIsometry_eq CA.coverVector CA.baseVector CA.inner_coverVector
    CA.subtorusSpace_eq CA.baseVector_mem hmem
  exact ⟨y₀, Subtype.ext hy₀⟩

/-- **The restricted roots of `L_Q` and of `L_sc` correspond** through the isometry
`𝔞_{R_sc} → 𝔞_R`, given the two group-theoretic inputs on the cover. -/
theorem isRestrictedRootComparison (hR : IsRootSet R)
    (hlevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (hF1 : ∀ ψ : characterLattice CA.Vs.torus, ψ ≠ 0 →
      ((∃ χ ∈ relativeRoots i₀, latticePairing A₀ χ (FLv.ν ≫ V.f) = 0 ∧
          CA.τ ≫ V.f ≫ χ = ψ) ↔ ∃ χs ∈ relativeRoots CA.i₀s, CA.Vs.f ≫ χs = ψ))
    (hF2 : Rr.subtorusSpace V.f ⊓ (centralSpace R)ᗮ ≤ Rr.subtorusSpace (CA.τ ≫ V.f)) :
    IsRestrictedRootComparison CA.isometry CA.Rs (leviRoots R Q) where
  forward α hα hne := by
    obtain ⟨hαR, hαQ, hnαQ⟩ := Finset.mem_filter.1 hα
    obtain ⟨χ, hχ, hαχ⟩ := Rr.exists_relativeRoot_of_restrictedRoot_ne_zero V.f hαR hne
    have h0 : latticePairing A₀ χ (FLv.ν ≫ V.f) = 0 := by
      have hx : ⟪α, Rr.vector (FLv.ν ≫ V.f)⟫ = 0 := by
        rw [← FLv.face] at hαQ hnαQ
        simp only [mem_posSet, not_and, not_lt] at hαQ hnαQ
        have h1 := hαQ hαR
        have h2 := hnαQ (hR.neg_mem hαR)
        rw [inner_neg_left] at h2
        linarith
      rw [hαχ] at hx
      exact_mod_cast hx
    obtain ⟨y₀, hy₀⟩ := CA.exists_isometry_eq_restrictedRoot hlevi hF2 hαR
    have hψ : CA.τ ≫ V.f ≫ χ ≠ 0 := by
      intro hz
      apply hne
      have hzero := CA.inner_isometry (β := 0) (χs := 0) hαχ (fun ν => by simp)
        (by rw [hz, Limits.comp_zero])
      have h' : ⟪restrictedRoot (Rr.subtorusSpace V.f) α, CA.isometry y₀⟫ = 0 := by
        rw [inner_restrictedRoot_subtype, hzero, inner_zero_left]
      rw [hy₀] at h'
      exact inner_self_eq_zero.1 h'
    obtain ⟨χs, hχs, hχψ⟩ := (hF1 _ hψ).1 ⟨χ, hχ, h0, rfl⟩
    obtain ⟨β, hβRs, hβχ⟩ := CA.Rrs.exists_mem_of_relativeRoot hχs
    exact ⟨β, hβRs, restrictedRoot_eq_of_inner CA.isometry hy₀
      (CA.inner_isometry hαχ hβχ hχψ.symm)⟩
  backward β hβ hne := by
    obtain ⟨χs, hχs, hβχ⟩ := CA.Rrs.exists_relativeRoot_of_restrictedRoot_ne_zero CA.Vs.f hβ hne
    have hψ : CA.Vs.f ≫ χs ≠ 0 := by
      intro hz
      apply hne
      rw [restrictedRoot_eq_zero_iff_forall_inner]
      intro x hx
      have := CA.inner_isometry (α := 0) (χ := 0) (fun ν => by simp) hβχ
        (by rw [hz, Limits.comp_zero, Limits.comp_zero]) ⟨x, hx⟩
      rw [inner_zero_left] at this
      exact this.symm
    obtain ⟨χ, hχ, h0, hχψ⟩ := (hF1 _ hψ).2 ⟨χs, hχs, rfl⟩
    obtain ⟨α, hαR, hαχ⟩ := Rr.exists_mem_of_relativeRoot hχ
    have hx : ⟪α, Rr.vector (FLv.ν ≫ V.f)⟫ = 0 := by
      rw [hαχ, h0, Int.cast_zero]
    have hαL : α ∈ leviRoots R Q := by
      refine Finset.mem_filter.2 ⟨hαR, ?_, ?_⟩
      · rw [← FLv.face, mem_posSet, hx]
        exact fun h => lt_irrefl _ h.2
      · rw [← FLv.face, mem_posSet, inner_neg_left, hx, neg_zero]
        exact fun h => lt_irrefl _ h.2
    obtain ⟨y₀, hy₀⟩ := CA.exists_isometry_eq_restrictedRoot hlevi hF2 hαR
    exact ⟨α, hαL, restrictedRoot_eq_of_inner CA.isometry hy₀ (CA.inner_isometry hαχ hβχ hχψ)⟩

omit [FiniteDimensional ℝ E] in
theorem latticePairing_restrictCharacter (χ : rationalCharacters L.R)
    (ν : cocharacterLattice CA.Vs.torus) :
    latticePairing V.torus (restrictCharacter V.fM χ) (ν ≫ CA.τ) =
      latticePairing CA.Vs.torus (restrictCharacter CA.Vs.fM (characterRestrict CL.πR χ)) ν := by
  have h := latticePairing_comp_eq (g := CA.τ) (g' := 𝟙 _) (χ := restrictCharacter V.fM χ)
    (χ' := restrictCharacter CA.Vs.fM (characterRestrict CL.πR χ)) ?_ ν
  · rwa [Category.comp_id] at h
  · rw [Category.id_comp]
    calc CA.τ ≫ restrictCharacter V.fM χ =
          Additive.ofMul (CommGroupScheme.groupHom CA.τ ≫ V.fM ≫ Additive.toMul χ) := rfl
      _ = Additive.ofMul ((CA.Vs.fM ≫ CL.πR) ≫ Additive.toMul χ) := by
          rw [CA.compat, Category.assoc]
      _ = restrictCharacter CA.Vs.fM (characterRestrict CL.πR χ) := by
          rw [Category.assoc]
          rfl

/-- **The Levi heights correspond** through the isometry `𝔞_{R_sc} → 𝔞_R`: the height in `𝔞_R`
of the image in `R(F)` of `r ∈ R_sc(F)` is the image of its height in `𝔞_{R_sc}`. -/
theorem leviHeight_isometry
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    {HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f)}
    {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}
    {FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL}
    (hFL : FL.IsActual FLv)
    {Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi)))}
    {sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
      CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f)}
    (hsc : CA.IsActual sc) (r : rationalPoints CL.small) :
    FL.levi.leviHeight (rationalPoints.map CL.πR r) = CA.isometry (sc.leviHeight r) := by
  refine FL.levi.separates _ _ fun χ => ?_
  let χs : fixedCharacters CL.small sc.θ :=
    ⟨characterRestrict CL.πR χ.val, fun x => by rw [hsc.2.1]; rfl⟩
  have key : ∀ x, FL.levi.pair χ (CA.isometry x) = sc.pair χs x := fun x =>
    linearMap_ext_of_span CA.coverVector CA.subtorusSpace_eq
      (f := (FL.levi.pair χ : Rr.subtorusSpace V.f →ₗ[ℝ] ℝ) ∘ₗ CA.isometry.toLinearMap)
      (g := (sc.pair χs : CA.Rrs.subtorusSpace CA.Vs.f →ₗ[ℝ] ℝ)) (fun ν hν => by
        have e : (CA.isometry ⟨CA.coverVector ν, hν⟩ : Rr.subtorusSpace V.f) =
            ⟨Rr.vector ((ν ≫ CA.τ) ≫ V.f), Rr.vector_mem_subtorusSpace _ _⟩ :=
          Subtype.ext (CA.isometry_apply_vector ν)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
          ContinuousLinearMap.coe_coe]
        rw [e, hFL.2.2.2.2.1 χ (ν ≫ CA.τ)]
        change _ = sc.pair χs ⟨CA.Rrs.vector (ν ≫ CA.Vs.f), CA.Rrs.vector_mem_subtorusSpace _ ν⟩
        rw [hsc.2.2.1 χs ν, latticePairing_restrictCharacter]) x
  rw [key]
  simp only [TwistedHeightData.leviHeight]
  rw [FL.levi.evaluate, sc.evaluate]
  exact (localHeight_characterRestrict CL.πR r χ.val).symm

omit [FiniteDimensional ℝ E] in
/-- The cocharacter `τ ∘ ν` of `L_Q` is the image of the cocharacter `ν` of `L_sc`. -/
theorem groupHom_comp_πL (ν : cocharacterLattice CA.Vs.torus) :
    CommGroupScheme.groupHom (ν ≫ CA.Vs.f) ≫ CA.i₀s ≫ CL.πL =
      CommGroupScheme.groupHom (ν ≫ CA.τ) ≫ V.fM ≫ FLv.rL := by
  rw [show CommGroupScheme.groupHom (ν ≫ CA.Vs.f) =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom CA.Vs.f from rfl,
    show CommGroupScheme.groupHom (ν ≫ CA.τ) =
      CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom CA.τ from rfl]
  simp only [Category.assoc]
  rw [← reassoc_of% CA.Vs.inLevi, CL.commR, reassoc_of% CA.compat]

/-- **The heights correspond on the chambers** through the isometry `𝔞_{R_sc} → 𝔞_R`: for a
regular `y ∈ 𝔞_{R_sc}` and `l ∈ L_sc(F)`, the height of the image of `l` in `L_Q(F)` at the
chamber of `ι y` is the image under `ι` of the height of `l` at the chamber of `y`. -/
theorem height_isometry
    (hc : IsRestrictedRootComparison CA.isometry CA.Rs (leviRoots R Q))
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    {HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f)}
    {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}
    {FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL}
    (hFL : FL.IsActual FLv)
    {Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi)))}
    (hKs : Us.K = UL.K.comap (rationalPoints.map CL.πL))
    {sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
      CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f)}
    (hsc : CA.IsActual sc) (l : rationalPoints CL.levi) (y : CA.Rrs.subtorusSpace CA.Vs.f)
    (hy : IsRegular CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (y : CA.Es)) :
    FL.levi.height (rationalPoints.map CL.πL l)
        (posSet (leviRoots R Q) ((CA.isometry y : Rr.subtorusSpace V.f) : E)) =
      CA.isometry (sc.height l (posSet CA.Rs (y : CA.Es))) := by
  obtain ⟨ν, hνreg, hνpos⟩ := exists_regular_apply CA.coverVector CA.subtorusSpace_eq hy
  have hνpos' : posSet CA.Rs (CA.Rrs.vector (ν ≫ CA.Vs.f)) = posSet CA.Rs (y : CA.Es) := hνpos
  have hνreg' : IsRegular CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (CA.Rrs.vector (ν ≫ CA.Vs.f)) :=
    hνreg
  let yν : CA.Rrs.subtorusSpace CA.Vs.f :=
    ⟨CA.Rrs.vector (ν ≫ CA.Vs.f), CA.Rrs.vector_mem_subtorusSpace _ ν⟩
  have hyν : ((CA.isometry yν : Rr.subtorusSpace V.f) : E) = Rr.vector ((ν ≫ CA.τ) ≫ V.f) :=
    CA.isometry_apply_vector ν
  have hP : posSet (leviRoots R Q) ((CA.isometry y : Rr.subtorusSpace V.f) : E) =
      posSet (leviRoots R Q) (Rr.vector ((ν ≫ CA.τ) ≫ V.f)) := by
    rw [hc.posSet_map y, ← hνpos', ← hyν]
    exact (hc.posSet_map yν).symm
  have hregL : IsRegular (leviRoots R Q) (Rr.subtorusSpace V.f)
      (Rr.vector ((ν ≫ CA.τ) ≫ V.f)) := by
    rw [← hyν]
    exact hc.isRegular_map (y := yν) hνreg'
  have hPmem : posSet (leviRoots R Q) (Rr.vector ((ν ≫ CA.τ) ≫ V.f)) ∈
      parabolics (leviRoots R Q) (Rr.subtorusSpace V.f) :=
    mem_parabolics_iff.2 ⟨_, hregL, rfl⟩
  have hP's : posSet CA.Rs (y : CA.Es) ∈ parabolics CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) :=
    mem_parabolics_iff.2 ⟨_, hy, rfl⟩
  obtain ⟨ms, us, hus, ks, hks, rfl⟩ := sc.factor _ hP's l
  rw [sc.height_eq hP's hus ms hks, hP, ← leviHeight_isometry CA hFL hsc ms]
  have hus' : us ∈
      (Dynamic.unipotent (CommGroupScheme.groupHom (ν ≫ CA.Vs.f) ≫ CA.i₀s)).rationalPoints := by
    rw [← hsc.2.2.2 ν hνreg', hνpos']
    exact hus
  have huL : rationalPoints.map CL.πL us ∈
      FL.levi.N (posSet (leviRoots R Q) (Rr.vector ((ν ≫ CA.τ) ≫ V.f))) := by
    rw [hFL.2.2.2.2.2 (ν ≫ CA.τ) hregL, ← groupHom_comp_πL]
    have h := Dynamic.unipotent_le_comap (CommGroupScheme.groupHom (ν ≫ CA.Vs.f) ≫ CA.i₀s)
      CL.πL
    rw [Category.assoc] at h
    exact h _ hus'
  have hkL : rationalPoints.map CL.πL ks ∈ UL.K := by
    rw [hKs] at hks
    exact hks
  have hemb : rationalPoints.map CL.πL (sc.embedM ms) =
      FL.levi.embedM (rationalPoints.map CL.πR ms) := by
    rw [hsc.1, hFL.2.2.1]
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, CL.commR]
  rw [map_mul, map_mul, hemb]
  exact FL.levi.height_eq hPmem huL _ hkL

end CoverArrangement

/-- **The passage to the simply connected cover for the actual Levi heights** (Waldspurger §4.4,
p. 147), from the correspondence of the restricted roots of `L_Q` and `L_sc`
(`CoverRestrictedRootStatement`) and the description of the image of the split centre of the
cover (`CoverSubtorusSpaceStatement`). -/
theorem simplyConnectedPassage (hF1 : CoverRestrictedRootStatement.{u, v, w, w'})
    (hF2 : CoverSubtorusSpaceStatement.{u, v, w, w'}) :
    SimplyConnectedPassageStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A UD HD Q FLv UL FL hFL CL CA Us hKs sc hsc l
  have hc := CA.isRestrictedRootComparison A.rootSet A.leviSpace
    (fun ψ hψ => hF1 T P C L A.Rr A.V FLv CL CA ψ hψ) (hF2 T P C L A FLv CL CA)
  exact hc.twistedWeight_eq fun y hy => CA.height_isometry hc hFL hKs hsc l y hy

end Cover

end Langlands.Endoscopy.Weighted
