import Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates
import Langlands.Global.AdelicNestedProjectedCoroots
import Langlands.Analysis.ConeIntegralPolynomialExponential
import Langlands.LinearAlgebra.ArthurCombinatoricsSigma
import Langlands.Analysis.PolynomialExponentialArithmetic

/-! # Coordinates on `𝔞_P^Q` for the cone integral of a `Γ'` term

For standard parabolic subgroups `P ⊆ Q` (`Δ_0^P = J ⊆ K = Δ_0^Q`) the vectors
`(α^∨)_P = levelProjection J α^∨`, `α ∈ K ∖ J`, give coordinates `x ↦ ∑_α x_α (α^∨)_P` on `𝔞_P^Q`
(`splitCoordinateVector`). In these coordinates the weights `ϖ^Q_α` are the coordinate functions
(`weight_splitCoordinateVector`) and the roots of `J` vanish
(`splitCoordinateVector_mem_rootAnnihilator`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace RelativeRootSystem

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν

/-- A weight of `K` attached to a root outside `J ⊆ K` vanishes on the coroot span of `J`. -/
theorem weight_eq_zero_of_mem_corootSpan (hν : IsGenericCocharacter i ν) {J K : Set Roots}
    (hJK : J ⊆ K) (hK : K ⊆ Δ) {α : Roots} (hα : α ∈ K) (hαJ : α ∉ J) {v : V T}
    (hv : v ∈ Submodule.span ℝ (D.realCorootsOf J)) : weight hG hi ν D K α v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    rw [weight_coroot hG hi D hν hK hα β (hJK hβ)]
    have hne : α ≠ (β : Roots) := fun h => hαJ (h ▸ hβ)
    simp [hne]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-- `ϖ^K_α(H_J) = ϖ^K_α(H)` for `α ∈ K ∖ J`. -/
theorem weight_levelProjection_of_not_mem (hν : IsGenericCocharacter i ν) {J K : Set Roots}
    (hJK : J ⊆ K) (hK : K ⊆ Δ) {α : Roots} (hα : α ∈ K) (hαJ : α ∉ J) (H : V T) :
    weight hG hi ν D K α (levelProjection hG hi ν D J H) = weight hG hi ν D K α H := by
  have h := weight_eq_zero_of_mem_corootSpan hG hi D hν hJK hK hα hαJ
    (sub_levelProjection_mem_span hG hi (ν := ν) D J H)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

variable (ν) in
/-- The coordinates `x ↦ ∑_{α ∈ K ∖ J} x_α (α^∨)_P` of `𝔞_P^Q`, `Δ_0^P = J ⊆ K = Δ_0^Q`. -/
def splitCoordinateVector (J K : Finset Roots) (hK : (K : Set Roots) ⊆ Δ) :
    ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] V T :=
  Fintype.linearCombination ℝ (fun α : (K \ J : Finset Roots) =>
    levelProjection hG hi ν D (J : Set Roots)
      (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
        (hK (Finset.mem_sdiff.mp α.2).1)⟩))

theorem splitCoordinateVector_apply (J K : Finset Roots) (hK : (K : Set Roots) ⊆ Δ)
    (x : (K \ J : Finset Roots) → ℝ) :
    splitCoordinateVector hG hi ν D J K hK x = ∑ α, x α • levelProjection hG hi ν D (J : Set Roots)
      (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
        (hK (Finset.mem_sdiff.mp α.2).1)⟩) := by
  simp only [splitCoordinateVector, Fintype.linearCombination_apply]

/-- The coordinate vectors lie in `𝔞_P`. -/
theorem splitCoordinateVector_mem_rootAnnihilator (hν : IsGenericCocharacter i ν)
    {J K : Finset Roots} (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ)
    (x : (K \ J : Finset Roots) → ℝ) :
    splitCoordinateVector hG hi ν D J K hK x ∈ rootAnnihilator T (J : Set Roots) := by
  rw [splitCoordinateVector_apply]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _
    (levelProjection_mem_rootAnnihilator hG hi D hν
      ((Finset.coe_subset.mpr hJK).trans hK) _)

/-- In the coordinates of `𝔞_P^Q` the weights `ϖ^Q_α`, `α ∈ K ∖ J`, are the coordinate
functions. -/
theorem weight_splitCoordinateVector (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (x : (K \ J : Finset Roots) → ℝ)
    (α : (K \ J : Finset Roots)) :
    weight hG hi ν D (K : Set Roots) α.1 (splitCoordinateVector hG hi ν D J K hK x) = x α := by
  classical
  have hαK : α.1 ∈ K := (Finset.mem_sdiff.mp α.2).1
  have hαJ : α.1 ∉ (J : Set Roots) := (Finset.mem_sdiff.mp α.2).2
  rw [splitCoordinateVector_apply, map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single α]
  · rw [weight_levelProjection_of_not_mem hG hi D hν (Finset.coe_subset.mpr hJK) hK hαK hαJ,
      weight_coroot hG hi D hν hK hαK _ (Finset.mem_sdiff.mp α.2).1]
    simp
  · intro β _ hβα
    rw [weight_levelProjection_of_not_mem hG hi D hν (Finset.coe_subset.mpr hJK) hK hαK hαJ,
      weight_coroot hG hi D hν hK hαK _ (Finset.mem_sdiff.mp β.2).1]
    have hne : α.1 ≠ β.1 := fun h => hβα (Subtype.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ α) h

/-- A vector of `𝔞_P` whose difference with the coroot `α^∨` lies in `𝔞_0^P` is the projection
`(α^∨)_P`. -/
theorem eq_levelProjection_of_mem (hν : IsGenericCocharacter i ν) {J : Set Roots} (hJ : J ⊆ Δ)
    {v w : V T} (hv : v ∈ rootAnnihilator T J)
    (hw : w - v ∈ Submodule.span ℝ (D.realCorootsOf J)) :
    v = levelProjection hG hi ν D J w := by
  have hdisj := (isCompl_corootSubspace_aSpace hG hi hν D hJ).disjoint
  have h1 : levelProjection hG hi ν D J w - v ∈ rootAnnihilator T J :=
    Submodule.sub_mem _ (levelProjection_mem_rootAnnihilator hG hi D hν hJ w) hv
  have h2 : levelProjection hG hi ν D J w - v ∈ Submodule.span ℝ (D.realCorootsOf J) := by
    have h3 := sub_levelProjection_mem_span hG hi (ν := ν) D J w
    have h4 := Submodule.sub_mem _ hw h3
    rwa [show w - v - (w - levelProjection hG hi ν D J w) =
      levelProjection hG hi ν D J w - v by abel] at h4
  have h5 : levelProjection hG hi ν D J w - v = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ h2 h1
  exact (sub_eq_zero.mp h5).symm

/-- The coordinates of `𝔞_P^Q` reach every projected coroot. -/
theorem span_projectedCoroots_le_range (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) :
    Submodule.span ℝ (D.projectedCoroots (J : Set Roots) ((K : Set Roots) \ (J : Set Roots))) ≤
      LinearMap.range (splitCoordinateVector hG hi ν D J K hK) := by
  apply Submodule.span_le.mpr
  rintro v ⟨hv, w, ⟨α, hα, rfl⟩, hw⟩
  have hJ : (J : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJK).trans hK
  have hαKJ : (α : Roots) ∈ K \ J := by
    rw [Finset.mem_sdiff]
    exact ⟨hα.1, hα.2⟩
  refine ⟨Pi.single ⟨α.1, hαKJ⟩ 1, ?_⟩
  rw [splitCoordinateVector_apply, Finset.sum_eq_single ⟨α.1, hαKJ⟩]
  · simp only [Pi.single_eq_same, one_smul]
    exact (eq_levelProjection_of_mem hG hi D hν hJ hv hw).symm
  · intro β _ hβ
    simp [hβ]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Uniqueness on `𝔞_P^Q`.** A vector of `𝔞_P^Q = 𝔞_P ∩ 𝔞_0^Q` on which all weights `ϖ^Q_α`,
`α ∈ K ∖ J`, vanish is zero. -/
theorem eq_zero_of_mem_leviCorootSpace (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) {H : V T}
    (hH : H ∈ D.leviCorootSpace (J : Set Roots) (K : Set Roots))
    (hw : ∀ α : (K \ J : Finset Roots), weight hG hi ν D (K : Set Roots) α.1 H = 0) : H = 0 := by
  have hspan := ((standardLeviRealDecomposition k G hG T i hi ν hν D).2.2.2 (J : Set Roots)
    (K : Set Roots) (Finset.coe_subset.mpr hJK) hK).2.2.2.2.2.2.2.2.1
  rw [hspan] at hH
  obtain ⟨x, rfl⟩ := span_projectedCoroots_le_range hG hi D hν hJK hK hH
  have hx : x = 0 := by
    funext α
    rw [← weight_splitCoordinateVector hG hi D hν hJK hK x α]
    exact hw α
  rw [hx, map_zero]

/-- The coordinate vectors lie in `𝔞_0^Q`, the span of the coroots of `K`. -/
theorem splitCoordinateVector_mem_span {J K : Finset Roots} (hJK : J ⊆ K)
    (hK : (K : Set Roots) ⊆ Δ) (x : (K \ J : Finset Roots) → ℝ) :
    splitCoordinateVector hG hi ν D J K hK x ∈ Submodule.span ℝ (D.realCorootsOf (K : Set Roots)) := by
  rw [splitCoordinateVector_apply]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
  set c := D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
    (hK (Finset.mem_sdiff.mp α.2).1)⟩
  have hc : c ∈ Submodule.span ℝ (D.realCorootsOf (K : Set Roots)) :=
    Submodule.subset_span ⟨_, (Finset.mem_sdiff.mp α.2).1, rfl⟩
  have hd : c - levelProjection hG hi ν D (J : Set Roots) c ∈
      Submodule.span ℝ (D.realCorootsOf (K : Set Roots)) := by
    refine Submodule.span_mono ?_ (sub_levelProjection_mem_span hG hi (ν := ν) D _ c)
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨β, hJK hβ, rfl⟩
  have h := Submodule.sub_mem _ hc hd
  rwa [sub_sub_cancel] at h

variable (ν) in
/-- The root coordinates `x ↦ α(∑ x_β (β^∨)_P)`, `α ∈ K ∖ J`, of the cone integral. -/
def coneRootForm (J K : Finset Roots) (hK : (K : Set Roots) ⊆ Δ) (α : (K \ J : Finset Roots)) :
    ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℝ :=
  (eval T α.1) ∘ₗ splitCoordinateVector hG hi ν D J K hK

/-- The weight coordinates `x ↦ x_α` of the cone integral. -/
def coneWeightForm (J K : Finset Roots) (α : (K \ J : Finset Roots)) :
    ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj α

/-- **Mixed coordinates of `𝔞_P^Q`.** For every set `S` of roots of `K ∖ J`, the values of the roots
of `S` and of the weights of the other roots of `K ∖ J` are linear coordinates on `𝔞_P^Q`. -/
theorem mixed_bijective (hν : IsGenericCocharacter i ν) {J K : Finset Roots} (hJK : J ⊆ K)
    (hK : (K : Set Roots) ⊆ Δ) (S : Finset (K \ J : Finset Roots)) :
    Function.Bijective (Langlands.Analysis.ConeIntegral.mixed
      (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) S) := by
  have hinj : Function.Injective (Langlands.Analysis.ConeIntegral.mixed
      (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxα (α : (K \ J : Finset Roots)) := congrFun hx α
    simp only [Langlands.Analysis.ConeIntegral.mixed_apply, Pi.zero_apply] at hxα
    set H := splitCoordinateVector hG hi ν D J K hK x with hH
    set J' : Finset Roots := J ∪ S.image Subtype.val
    have hJ'K : J' ⊆ K := by
      intro β hβ
      rcases Finset.mem_union.mp hβ with h | h
      · exact hJK h
      · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp α.2).1
    have hmem : H ∈ D.leviCorootSpace (J' : Set Roots) (K : Set Roots) := by
      refine ⟨(mem_rootAnnihilator _ _).mpr fun β hβ => ?_,
        splitCoordinateVector_mem_span hG hi D hJK hK x⟩
      rcases Finset.mem_union.mp hβ with h | h
      · exact (mem_rootAnnihilator _ _).mp
          (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK x) β h
      · obtain ⟨α, hαS, rfl⟩ := Finset.mem_image.mp h
        have := hxα α
        simp only [hαS, ite_true] at this
        exact this
    have h0 : H = 0 := by
      refine eq_zero_of_mem_leviCorootSpace hG hi D hν hJ'K hK hmem fun α => ?_
      have hαK := (Finset.mem_sdiff.mp α.2).1
      have hαJ' := (Finset.mem_sdiff.mp α.2).2
      have hαJ : α.1 ∉ J := fun h => hαJ' (Finset.mem_union_left _ h)
      let α' : (K \ J : Finset Roots) := ⟨α.1, Finset.mem_sdiff.mpr ⟨hαK, hαJ⟩⟩
      have hα'S : α' ∉ S := fun h => hαJ' (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨α', h, rfl⟩))
      have := hxα α'
      simp only [hα'S, ite_false] at this
      rw [show α.1 = α'.1 from rfl, weight_splitCoordinateVector hG hi D hν hJK hK x α']
      exact this
    funext α
    rw [← weight_splitCoordinateVector hG hi D hν hJK hK x α, ← hH, h0, map_zero]
    rfl
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `H_P = H` on `𝔞_P`. -/
theorem levelProjection_eq_self (hν : IsGenericCocharacter i ν) {J : Set Roots} (hJ : J ⊆ Δ)
    {H : V T} (hH : H ∈ rootAnnihilator T J) : levelProjection hG hi ν D J H = H := by
  rw [← levelProjection_eq_projectionOnto hG hi hν D hJ H,
    Submodule.projectionOnto_apply_of_mem_left _ hH]

/-- **`Γ'` in the cone coordinates.** On `𝔞_P^Q`, Arthur's `Γ'^Q_P(v(h), v(x))` is the product
`∏_α ([α(v(h)) > 0] − [h_α > x_α])` of the cone integral. -/
theorem gammaProd_eq_gammaPrime (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (h x : (K \ J : Finset Roots) → ℝ) :
    Langlands.Analysis.ConeIntegral.gammaProd (coneRootForm hG hi ν D J K hK) (coneWeightForm J K)
        h x =
      (gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h)
        (splitCoordinateVector hG hi ν D J K hK x) : ℂ) := by
  rw [gammaPrime_eq_prod hG hi D hJK hK, Langlands.Analysis.ConeIntegral.gammaProd]
  push_cast
  rw [← Finset.prod_coe_sort (K \ J)]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hJ : (J : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJK).trans hK
  rw [levelProjection_eq_self hG hi D hν hJ
      (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h),
    map_sub, weight_splitCoordinateVector hG hi D hν hJK hK h α,
    weight_splitCoordinateVector hG hi D hν hJK hK x α]
  simp only [coneRootForm, coneWeightForm, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, sub_pos]
  congr 1

/-- **Bounded support of the cone integrand** (Arthur 1981, Lemma 2.1, in the cone coordinates):
for fixed `x`, the points `h` with `∏_α ([α(v(h)) > 0] − [h_α > x_α]) ≠ 0` form a bounded set. -/
theorem cone_support_bounded (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (x : (K \ J : Finset Roots) → ℝ) :
    ∃ Rb : ℝ, ∀ h, Langlands.Analysis.ConeIntegral.gammaProd (coneRootForm hG hi ν D J K hK)
      (coneWeightForm J K) h x ≠ 0 → ‖h‖ ≤ Rb := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_eval_le_of_gammaPrime_ne_zero hG hi hν D hJK hK
  set B := C * ∑ β ∈ K \ J,
    |weight hG hi ν D (K : Set Roots) β (splitCoordinateVector hG hi ν D J K hK x)|
  have hB : 0 ≤ B := mul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set A := Langlands.Analysis.ConeIntegral.mixed (coneRootForm hG hi ν D J K hK)
    (coneWeightForm J K) Finset.univ
  let e := LinearEquiv.ofBijective A (mixed_bijective hG hi D hν hJK hK Finset.univ)
  let f := LinearMap.toContinuousLinearMap
    (e.symm : ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ((K \ J : Finset Roots) → ℝ))
  refine ⟨‖f‖ * B, fun h hne => ?_⟩
  have hne' : gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h)
      (splitCoordinateVector hG hi ν D J K hK x) ≠ 0 := by
    intro h0
    apply hne
    rw [gammaProd_eq_gammaPrime hG hi D hν hJK hK, h0, Int.cast_zero]
  have hAh : ‖A h‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).mpr fun α => ?_
    have hα := hbound _ _ hne' α.1 α.2
    rw [levelProjection_eq_self hG hi D hν ((Finset.coe_subset.mpr hJK).trans hK)
      (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h)] at hα
    simp only [A, Langlands.Analysis.ConeIntegral.mixed_apply, Finset.mem_univ, ite_true,
      coneRootForm, LinearMap.coe_comp, Function.comp_apply, Real.norm_eq_abs]
    exact hα
  have heq : f (A h) = h := by
    change e.symm (e h) = h
    exact e.symm_apply_apply h
  calc ‖h‖ = ‖f (A h)‖ := by rw [heq]
    _ ≤ ‖f‖ * ‖A h‖ := f.le_opNorm _
    _ ≤ ‖f‖ * B := mul_le_mul_of_nonneg_left hAh (norm_nonneg _)

/-- `H_{P'} ∈ 𝔞_0^Q` for `H ∈ 𝔞_0^Q` and `Δ_0^{P'} ⊆ K = Δ_0^Q`. -/
theorem levelProjection_mem_span {J K : Set Roots} (hJK : J ⊆ K) {Y : V T}
    (hY : Y ∈ Submodule.span ℝ (D.realCorootsOf K)) :
    levelProjection hG hi ν D J Y ∈ Submodule.span ℝ (D.realCorootsOf K) := by
  have hd : Y - levelProjection hG hi ν D J Y ∈ Submodule.span ℝ (D.realCorootsOf K) := by
    refine Submodule.span_mono ?_ (sub_levelProjection_mem_span hG hi (ν := ν) D J Y)
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨β, hJK hβ, rfl⟩
  have h := Submodule.sub_mem _ hY hd
  rwa [sub_sub_cancel] at h

/-- **The vertices of the cones are Arthur's projections.** The vertex of the cone of `S ⊆ K ∖ J`
at the weight coordinates `(ϖ^Q_α(X))_α` of `X ∈ 𝔞_0` is `((X − X_Q)_{P'})`, where
`Δ_0^{P'} = J ∪ S`. -/
theorem splitCoordinateVector_conePoint (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (S : Finset (K \ J : Finset Roots)) (X : V T) :
    splitCoordinateVector hG hi ν D J K hK
        (Langlands.Analysis.ConeIntegral.conePoint (mixed_bijective hG hi D hν hJK hK) S
          (fun α => weight hG hi ν D (K : Set Roots) α.1 X)) =
      levelProjection hG hi ν D ((J ∪ S.image Subtype.val : Finset Roots) : Set Roots)
        (X - levelProjection hG hi ν D (K : Set Roots) X) := by
  set h := Langlands.Analysis.ConeIntegral.conePoint (mixed_bijective hG hi D hν hJK hK) S
    (fun α => weight hG hi ν D (K : Set Roots) α.1 X) with hh
  have hm := Langlands.Analysis.ConeIntegral.mixed_conePoint (mixed_bijective hG hi D hν hJK hK) S
    (fun α => weight hG hi ν D (K : Set Roots) α.1 X)
  rw [← hh] at hm
  have hmα (α : (K \ J : Finset Roots)) := congrFun hm α
  simp only [Langlands.Analysis.ConeIntegral.mixed_apply,
    Langlands.Analysis.ConeIntegral.vertexCoord_apply] at hmα
  set J' : Finset Roots := J ∪ S.image Subtype.val
  have hJ'K : J' ⊆ K := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with hb | hb
    · exact hJK hb
    · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_sdiff.mp α.2).1
  have hJ' : (J' : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJ'K).trans hK
  set Y := X - levelProjection hG hi ν D (K : Set Roots) X
  have hY : Y ∈ Submodule.span ℝ (D.realCorootsOf (K : Set Roots)) :=
    sub_levelProjection_mem_span hG hi (ν := ν) D _ X
  set H := splitCoordinateVector hG hi ν D J K hK h
  have hH : H ∈ rootAnnihilator T (J' : Set Roots) := by
    refine (mem_rootAnnihilator _ _).mpr fun β hβ => ?_
    rcases Finset.mem_union.mp hβ with hb | hb
    · exact (mem_rootAnnihilator _ _).mp
        (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h) β hb
    · obtain ⟨α, hαS, rfl⟩ := Finset.mem_image.mp hb
      have := hmα α
      simp only [hαS, ite_true] at this
      exact this
  have hdiff : H - levelProjection hG hi ν D (J' : Set Roots) Y = 0 := by
    refine eq_zero_of_mem_leviCorootSpace hG hi D hν hJ'K hK
      ⟨Submodule.sub_mem _ hH (levelProjection_mem_rootAnnihilator hG hi D hν hJ' Y),
        Submodule.sub_mem _ (splitCoordinateVector_mem_span hG hi D hJK hK h)
          (levelProjection_mem_span hG hi D (Finset.coe_subset.mpr hJ'K) hY)⟩ fun α => ?_
    have hαK := (Finset.mem_sdiff.mp α.2).1
    have hαJ' := (Finset.mem_sdiff.mp α.2).2
    have hαJ : α.1 ∉ J := fun hb => hαJ' (Finset.mem_union_left _ hb)
    let α' : (K \ J : Finset Roots) := ⟨α.1, Finset.mem_sdiff.mpr ⟨hαK, hαJ⟩⟩
    have hα'S : α' ∉ S := fun hb => hαJ' (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨α', hb, rfl⟩))
    have h1 := hmα α'
    simp only [hα'S, ite_false] at h1
    rw [map_sub, show α.1 = α'.1 from rfl, weight_splitCoordinateVector hG hi D hν hJK hK h α',
      weight_levelProjection_of_not_mem hG hi D hν (Finset.coe_subset.mpr hJ'K) hK hαK hαJ' Y,
      map_sub, ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ _
        (levelProjection_mem_rootAnnihilator hG hi D hν hK X), sub_zero]
    simp only [coneWeightForm, LinearMap.coe_proj, Function.eval] at h1
    rw [h1]
    exact sub_self _
  exact sub_eq_zero.mp hdiff

/-- A weight is a combination of the simple roots of its level with nonnegative coefficients (the
row of the inverse Cartan matrix): `ϖ^Θ_β(Y) = ∑_{k ∈ Θ} c_k k(Y)` with `c_k ≥ 0` and `c_β ≥ 1/2`. -/
theorem exists_weight_eq_sum_eval (hν : IsGenericCocharacter i ν) {Θs : Set Roots} (hΘ : Θs ⊆ Δ)
    {β : Roots} (hβ : β ∈ Θs) :
    ∃ (c : RelativeRoot.indivisibleRoots i → ℝ) (s : Finset (RelativeRoot.indivisibleRoots i)),
      (∀ k ∈ s, (k : Roots) ∈ Θs) ∧ (∀ k, 0 ≤ c k) ∧
      (∃ hβi : β ∈ RelativeRoot.indivisibleRoots i, ⟨β, hβi⟩ ∈ s ∧ 1 / 2 ≤ c ⟨β, hβi⟩) ∧
      ∀ Y : V T, weight hG hi ν D Θs β Y = ∑ k ∈ s, c k * eval T (k : Roots) Y := by
  have := finite_indivisibleRoots hG hi
  let Θ := standardIndex hG hi ν Θs
  have hΘ' := standardIndex_subset_support hG hi D hν Θs
  have hβi : β ∈ RelativeRoot.indivisibleRoots i :=
    simpleRelativeRoots_subset_indivisibleRoots hG hi ν (hΘ hβ)
  let β' : RelativeRoot.indivisibleRoots i := ⟨β, hβi⟩
  have hβΘ : β' ∈ Θ := (mem_standardIndex hG hi ν).mpr ⟨hΘ hβ, hβ⟩
  let P := rootPairing hG hi D
  let Wm := (ArthurCombinatorics.cartanBlock P Θ)⁻¹
  let c : RelativeRoot.indivisibleRoots i → ℝ := fun k =>
    if hk : k ∈ Θ then Wm ⟨β', hβΘ⟩ ⟨k, hk⟩ else 0
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    by_cases hk : k ∈ Θ
    · simp only [c, hk, ↓reduceDIte]
      exact ArthurCombinatorics.cartanBlock_inv_nonneg' (base hG hi hν D) hΘ' _ _
    · simp [c, hk]
  have hroot (k : RelativeRoot.indivisibleRoots i) (v : V T) :
      P.root' k (toCorootSpan hG hi D v) = eval T (k : Roots) v := by
    have h := eval_sub_toCorootSpan hG hi D k.2.1 v
    rw [map_sub, sub_eq_zero, eval_eq_pair] at h
    rw [eval_eq_pair, h]
    rfl
  refine ⟨c, Θ, fun k hk => ((mem_standardIndex hG hi ν).mp hk).2, hc,
    ⟨hβi, hβΘ, ?_⟩, fun Y => ?_⟩
  · show 1 / 2 ≤ c β'
    simp only [c, hβΘ, ↓reduceDIte]
    exact ArthurCombinatorics.half_le_cartanBlock_inv_self (base hG hi hν D) hΘ' _
  · have h := weight_coe hG hi ν D Θs β' Y
    rw [ArthurCombinatorics.weightCoordinate_eq_sum hβΘ] at h
    change weight hG hi ν D Θs β' Y = _
    rw [h, LinearMap.sum_apply, ← Finset.sum_coe_sort Θ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, c, k.2, ↓reduceDIte]
    rw [hroot]

/-- If the simple roots of `Θ` are nonnegative on `Y`, so are the weights of `Θ`; if moreover
`β(Y) > 0`, then `ϖ^Θ_β(Y) > 0`. -/
theorem weight_nonneg_of_eval_nonneg (hν : IsGenericCocharacter i ν) {Θs : Set Roots}
    (hΘ : Θs ⊆ Δ) {β : Roots} (hβ : β ∈ Θs) {Y : V T}
    (h0 : ∀ α ∈ Θs, 0 ≤ eval T α Y) :
    0 ≤ weight hG hi ν D Θs β Y ∧ (0 < eval T β Y → 0 < weight hG hi ν D Θs β Y) := by
  obtain ⟨c, s, hs, hc, ⟨hβi, hβs, hcβ⟩, heq⟩ := exists_weight_eq_sum_eval hG hi D hν hΘ hβ
  have hterm : ∀ k ∈ s, 0 ≤ c k * eval T (k : Roots) Y := fun k hk =>
    mul_nonneg (hc k) (h0 _ (hs k hk))
  refine ⟨by rw [heq]; exact Finset.sum_nonneg hterm, fun hpos => ?_⟩
  rw [heq]
  have h1 : 0 < c ⟨β, hβi⟩ * eval T β Y :=
    mul_pos (lt_of_lt_of_le (by norm_num) hcβ) hpos
  exact lt_of_lt_of_le h1 (Finset.single_le_sum hterm hβs)

include hG hi in
/-- Distinct simple roots pair nonpositively with each other's coroots: `α(β^∨) ≤ 0`. -/
theorem eval_realCoroot_nonpos (hν : IsGenericCocharacter i ν) {α β : Roots} (hα : α ∈ Δ)
    (hβ : β ∈ Δ) (hne : α ≠ β) :
    eval T α (D.realCoroot ⟨β, simpleRelativeRoots_subset_relativeRoots i ν hβ⟩) ≤ 0 := by
  rw [eval_eq_pair, D.pair_tmul_realCoroot, one_mul]
  exact_mod_cast D.simple_pairing_nonpos i ν hi.isSplitSubtorus.1 (finite_relativeRoots hG hi) hν
    ⟨α, hα⟩ ⟨β, hβ⟩ (fun h => hne (congrArg Subtype.val h))

/-- **Expansion in simple coroots.** A vector of the coroot span of `K` is
`∑_{β ∈ K} ϖ^K_β(X) β^∨`. -/
theorem eq_sum_weight_smul_realCoroot (hν : IsGenericCocharacter i ν) {K : Finset Roots}
    (hK : (K : Set Roots) ⊆ Δ) {X : V T}
    (hX : X ∈ Submodule.span ℝ (D.realCorootsOf (K : Set Roots))) :
    X = ∑ β : (K : Finset Roots), weight hG hi ν D (K : Set Roots) β.1 X •
      D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν (hK β.2)⟩ := by
  set Ssum := ∑ β : (K : Finset Roots), weight hG hi ν D (K : Set Roots) β.1 X •
      D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν (hK β.2)⟩
  have hSsum : Ssum ∈ Submodule.span ℝ (D.realCorootsOf (K : Set Roots)) :=
    Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, β.2, rfl⟩)
  have hz : X - Ssum = 0 := by
    refine eq_zero_of_mem_leviCorootSpace hG hi D hν (Finset.empty_subset K) hK
      ⟨(mem_rootAnnihilator _ _).mpr fun β hβ => absurd hβ (by simp),
        by simpa using Submodule.sub_mem _ hX hSsum⟩ fun α => ?_
    have hαK : α.1 ∈ K := (Finset.mem_sdiff.mp α.2).1
    rw [map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨α.1, hαK⟩]
    · rw [weight_coroot hG hi D hν hK hαK _ hαK]
      simp
    · intro β _ hβα
      rw [weight_coroot hG hi D hν hK hαK _ β.2]
      have hne : α.1 ≠ β.1 := fun h => hβα (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact sub_eq_zero.mp hz

/-- **The cone directions are positive.** If the mixed coordinates of `h` for `S` are the standard
basis vector of `i₀`, then all weight coordinates `h_α` are nonnegative and `h_{i₀} > 0`. -/
theorem cone_direction_nonneg (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (S : Finset (K \ J : Finset Roots))
    (i₀ : (K \ J : Finset Roots)) (h : (K \ J : Finset Roots) → ℝ)
    (hm : Langlands.Analysis.ConeIntegral.mixed (coneRootForm hG hi ν D J K hK)
      (coneWeightForm J K) S h = Langlands.Analysis.ConeIntegral.bvec i₀) :
    ∀ α, 0 ≤ h α ∧ (α = i₀ → 0 < h α) := by
  have hmα (α : (K \ J : Finset Roots)) := congrFun hm α
  simp only [Langlands.Analysis.ConeIntegral.mixed_apply, Langlands.Analysis.ConeIntegral.bvec,
    coneRootForm, coneWeightForm, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval] at hmα
  set H := splitCoordinateVector hG hi ν D J K hK h with hH
  set S' : Finset Roots := J ∪ S.image Subtype.val
  have hS'K : S' ⊆ K := by
    intro β hβ
    rcases Finset.mem_union.mp hβ with hb | hb
    · exact hJK hb
    · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_sdiff.mp α.2).1
  have hS'Δ : (S' : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hS'K).trans hK
  have hHspan := splitCoordinateVector_mem_span hG hi D hJK hK h
  have hexp : H = ∑ β : (K : Finset Roots), weight hG hi ν D (K : Set Roots) β.1 H •
      D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν (hK β.2)⟩ :=
    eq_sum_weight_smul_realCoroot hG hi D hν hK hHspan
  -- the weight coordinates outside `S'`
  have hout (β : (K : Finset Roots)) (hβ : β.1 ∉ S') :
      0 ≤ weight hG hi ν D (K : Set Roots) β.1 H := by
    have hβJ : β.1 ∉ J := fun hb => hβ (Finset.mem_union_left _ hb)
    let β' : (K \ J : Finset Roots) := ⟨β.1, Finset.mem_sdiff.mpr ⟨β.2, hβJ⟩⟩
    have hβ'S : β' ∉ S := fun hb => hβ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨β', hb, rfl⟩))
    rw [show β.1 = β'.1 from rfl, weight_splitCoordinateVector hG hi D hν hJK hK h β']
    have := hmα β'
    simp only [hβ'S, ite_false] at this
    rw [this]
    split_ifs <;> norm_num
  set c : ↥K → ℝ := fun β =>
    if β.1 ∈ S' then 0 else weight hG hi ν D (K : Set Roots) β.1 H
  set Y := ∑ β : (K : Finset Roots), c β •
    D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν (hK β.2)⟩
  set X := H - Y
  have hX : X = ∑ β : (K : Finset Roots),
      (if β.1 ∈ S' then weight hG hi ν D (K : Set Roots) β.1 H else 0) •
        D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν (hK β.2)⟩ := by
    show H - Y = _
    conv_lhs => arg 1; rw [hexp]
    simp only [Y, c]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← sub_smul]
    split_ifs <;> simp
  have hXspan : X ∈ Submodule.span ℝ (D.realCorootsOf (S' : Set Roots)) := by
    rw [hX]
    refine Submodule.sum_mem _ fun β _ => ?_
    split_ifs with hβ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hβ, rfl⟩)
    · rw [zero_smul]
      exact Submodule.zero_mem _
  -- roots of `S'` on `X`
  have hevalX (α : Roots) (hα : α ∈ S') : eval T α H ≤ eval T α X := by
    have hY : eval T α Y ≤ 0 := by
      simp only [Y, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_nonpos fun β _ => ?_
      by_cases hβ : β.1 ∈ S'
      · simp [c, hβ]
      · have hc0 : 0 ≤ c β := by simp only [c, hβ]; exact hout β hβ
        have hne : α ≠ β.1 := fun he => hβ (he ▸ hα)
        exact mul_nonpos_of_nonneg_of_nonpos hc0
          (eval_realCoroot_nonpos hG hi D hν (hS'Δ hα) (hK β.2) hne)
    simp only [X, map_sub]
    linarith
  have hevalH (α : Roots) (hα : α ∈ S') : 0 ≤ eval T α H := by
    rcases Finset.mem_union.mp hα with hb | hb
    · rw [(mem_rootAnnihilator _ _).mp
        (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h) α hb]
    · obtain ⟨α', hα'S, rfl⟩ := Finset.mem_image.mp hb
      have := hmα α'
      simp only [hα'S, ite_true] at this
      change 0 ≤ eval T α'.1 (splitCoordinateVector hG hi ν D J K hK h)
      rw [this]
      split_ifs <;> norm_num
  -- weights of `S` on `H` are weights of `S'` on `X`
  have hwS (α : (K \ J : Finset Roots)) (hαS : α ∈ S) :
      h α = weight hG hi ν D (S' : Set Roots) α.1 X := by
    have hαS' : α.1 ∈ S' := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α, hαS, rfl⟩)
    rw [← weight_splitCoordinateVector hG hi D hν hJK hK h α, ← hH,
      weight_eq_of_mem_corootSubspace hG hi D hν (Finset.coe_subset.mpr hS'K) hK hαS' hXspan]
    have hwY : weight hG hi ν D (K : Set Roots) α.1 Y = 0 := by
      simp only [Y, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun β _ => ?_
      by_cases hβ : β.1 ∈ S'
      · simp [c, hβ]
      · rw [weight_coroot hG hi D hν hK (Finset.mem_sdiff.mp α.2).1 _ β.2]
        have hne : α.1 ≠ β.1 := fun he => hβ (he ▸ hαS')
        simp [hne]
    simp only [X, map_sub, hwY, sub_zero]
  intro α
  by_cases hαS : α ∈ S
  · have hαS' : α.1 ∈ S' := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨α, hαS, rfl⟩)
    have hpos := weight_nonneg_of_eval_nonneg hG hi D hν hS'Δ hαS' (Y := X)
      (fun β hβ => le_trans (hevalH β hβ) (hevalX β hβ))
    rw [hwS α hαS]
    refine ⟨hpos.1, fun he => hpos.2 ?_⟩
    have h1 := hmα α
    simp only [hαS, ite_true] at h1
    have h1' : eval T α.1 H = 1 := by
      rw [h1]
      simp [he]
    linarith [hevalX α.1 hαS']
  · have h1 := hmα α
    simp only [hαS, ite_false] at h1
    rw [h1]
    refine ⟨by split_ifs <;> norm_num, fun he => ?_⟩
    simp [he]

/-- The linear form `h ↦ −∑_α h_α` on the weight coordinates. -/
def coneNegativeForm (J K : Finset Roots) : ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℝ :=
  -(∑ α, coneWeightForm J K α)

theorem coneNegativeForm_apply (J K : Finset Roots) (h : (K \ J : Finset Roots) → ℝ) :
    coneNegativeForm J K h = -∑ α, h α := by
  simp [coneNegativeForm, coneWeightForm]

/-- **The negativity hypothesis of the cone integral.** The form `h ↦ −∑_α h_α` is negative at every
point whose mixed coordinates for some `S` form a standard basis vector. -/
theorem coneNegativeForm_neg (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (S : Finset (K \ J : Finset Roots))
    (i₀ : (K \ J : Finset Roots)) (h : (K \ J : Finset Roots) → ℝ)
    (hm : Langlands.Analysis.ConeIntegral.mixed (coneRootForm hG hi ν D J K hK)
      (coneWeightForm J K) S h = Langlands.Analysis.ConeIntegral.bvec i₀) :
    coneNegativeForm J K h < 0 := by
  have hd := cone_direction_nonneg hG hi D hν hJK hK S i₀ h hm
  rw [coneNegativeForm_apply, neg_lt_zero]
  exact Finset.sum_pos' (fun α _ => (hd α).1) ⟨i₀, Finset.mem_univ _, (hd i₀).2 rfl⟩

/-- A constant multiple of a function in `PE_{≤ l}(A)` lies in `PE_{≤ l}(A)`. -/
theorem _root_.Langlands.Analysis.IsPolyExpWithin.const_mul {E : Type*} [AddCommGroup E]
    [Module ℝ E] {A : Set (E →ₗ[ℝ] ℂ)} {l : ℕ} {f : E → ℂ}
    (hf : Langlands.Analysis.IsPolyExpWithin A l f) (c : ℂ) :
    Langlands.Analysis.IsPolyExpWithin A l (fun v => c * f v) := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  refine ⟨m, lam, d, fun k v => c * P k v, hlam,
    fun k => (Langlands.Global.polynomialFunctions E (d k)).smul_mem c (hP k), hd, fun v => ?_⟩
  show c * f v = _
  rw [hfv v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

variable (ν) in
/-- The weight coordinates `X ↦ (ϖ^Q_α(X))_{α ∈ K ∖ J}` on `𝔞_0`. -/
def weightCoordinates (J K : Finset Roots) : V T →ₗ[ℝ] ((K \ J : Finset Roots) → ℝ) :=
  LinearMap.pi fun α => weight hG hi ν D (K : Set Roots) α.1

theorem weightCoordinates_apply (J K : Finset Roots) (X : V T) (α : (K \ J : Finset Roots)) :
    weightCoordinates hG hi ν D J K X α = weight hG hi ν D (K : Set Roots) α.1 X := rfl

/-- **`Γ'` at a shifted point in the cone coordinates.** If the root coordinates of `s` are
`α(Z_P)`, then `Γ'^Q_P(v(h) + Z, X)` is the product `∏_α ([α(v(h + s)) > 0] − [(h + s)_α > x'_α])`
of the cone integral at `h + s`, with `x'_α = ϖ^Q_α(X) + s_α − ϖ^Q_α(Z)`. -/
theorem gammaPrime_add_eq_gammaProd (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (Z : V T) (s : (K \ J : Finset Roots) → ℝ)
    (hs : ∀ α, coneRootForm hG hi ν D J K hK α s =
      eval T α.1 (levelProjection hG hi ν D (J : Set Roots) Z))
    (h : (K \ J : Finset Roots) → ℝ) (X : V T) :
    (gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h + Z) X : ℂ) =
      Langlands.Analysis.ConeIntegral.gammaProd (coneRootForm hG hi ν D J K hK)
        (coneWeightForm J K) (h + s)
        (weightCoordinates hG hi ν D J K X + (s - weightCoordinates hG hi ν D J K Z)) := by
  rw [gammaPrime_eq_prod hG hi D hJK hK, Langlands.Analysis.ConeIntegral.gammaProd]
  push_cast
  rw [← Finset.prod_coe_sort (K \ J)]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hJ : (J : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJK).trans hK
  have hsα := hs α
  simp only [coneRootForm, LinearMap.coe_comp, Function.comp_apply] at hsα ⊢
  have hroot : eval T α.1 (levelProjection hG hi ν D (J : Set Roots)
      (splitCoordinateVector hG hi ν D J K hK h + Z)) =
      eval T α.1 (splitCoordinateVector hG hi ν D J K hK (h + s)) := by
    rw [map_add, levelProjection_eq_self hG hi D hν hJ
        (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h), map_add, map_add,
      map_add, hsα]
  have hweight : weight hG hi ν D (K : Set Roots) α.1
      (splitCoordinateVector hG hi ν D J K hK h + Z - X) =
      h α + weight hG hi ν D (K : Set Roots) α.1 Z - weight hG hi ν D (K : Set Roots) α.1 X := by
    rw [map_sub, map_add, weight_splitCoordinateVector hG hi D hν hJK hK h α]
  rw [hroot, hweight]
  simp only [coneWeightForm, LinearMap.coe_proj, Function.eval, Pi.add_apply, Pi.sub_apply,
    weightCoordinates_apply]
  have hiff : (0 < h α + weight hG hi ν D (K : Set Roots) α.1 Z -
      weight hG hi ν D (K : Set Roots) α.1 X) ↔
      (weight hG hi ν D (K : Set Roots) α.1 X + (s α - weight hG hi ν D (K : Set Roots) α.1 Z) <
        h α + s α) := ⟨fun h1 => by linarith, fun h1 => by linarith⟩
  simp only [hiff]
  congr 1

/-- **The integral of a `Γ'` term over `𝔞_P^Q` is polynomial exponential** (Arthur 1981, Lemma
2.2, pp.15–16, in the cone coordinates). For a real-linear `λ` and a polynomial `p` of degree at most
`d` on the coordinates `h ∈ ℝ^{K ∖ J}` of `𝔞_P^Q` and a shift `Z ∈ 𝔞_0`, the function
`X ↦ ∫ e^{λ(h)} p(h) Γ'^Q_P(v(h) + Z, X) dh` lies in `PE_{≤ 2^{|K ∖ J|} (d + 1)}` with the exponents
`X ↦ λ(conePoint_S(ϖ^Q(X)))`, `S ⊆ K ∖ J`. -/
theorem gammaTerm_integral_isPolyExpWithin (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ)
    (lam : ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℂ) {d : ℕ}
    {p : ((K \ J : Finset Roots) → ℝ) → ℂ}
    (hp : p ∈ Langlands.Global.polynomialFunctions ((K \ J : Finset Roots) → ℝ) d) (Z : V T) :
    Langlands.Analysis.IsPolyExpWithin
      (Set.range fun S : Finset (K \ J : Finset Roots) =>
        (lam ∘ₗ Langlands.Analysis.ConeIntegral.conePoint (mixed_bijective hG hi D hν hJK hK) S) ∘ₗ
          weightCoordinates hG hi ν D J K)
      (2 ^ Fintype.card (K \ J : Finset Roots) * (d + 1))
      (fun X => ∫ h, Complex.exp (lam h) * p h *
        (gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h + Z) X : ℂ)) := by
  set hb := mixed_bijective hG hi D hν hJK hK
  set Wc := weightCoordinates hG hi ν D J K
  let e := LinearEquiv.ofBijective (Langlands.Analysis.ConeIntegral.mixed
    (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) Finset.univ) (hb Finset.univ)
  let c : (K \ J : Finset Roots) → ℝ := fun α =>
    eval T α.1 (levelProjection hG hi ν D (J : Set Roots) Z)
  set s := e.symm c with hsdef
  have hs : ∀ α, coneRootForm hG hi ν D J K hK α s = c α := by
    intro α
    have h1 : Langlands.Analysis.ConeIntegral.mixed (coneRootForm hG hi ν D J K hK)
        (coneWeightForm J K) Finset.univ s = c := e.apply_symm_apply c
    have h2 := congrFun h1 α
    simpa [Langlands.Analysis.ConeIntegral.mixed_apply] using h2
  set p' : ((K \ J : Finset Roots) → ℝ) → ℂ := fun h => p (h + -s) with hp'def
  have hp' : p' ∈ Langlands.Global.polynomialFunctions ((K \ J : Finset Roots) → ℝ) d :=
    Langlands.Analysis.polynomialFunctions_comp_add (-s) hp
  have hcone := Langlands.Analysis.ConeIntegral.coneIntegral_isPolyExpWithin hb MeasureTheory.volume
    (cone_support_bounded hG hi D hν hJK hK) (coneNegativeForm J K)
    (fun S i₀ h hm => coneNegativeForm_neg hG hi D hν hJK hK S i₀ h hm) hp' lam
  have h3 := (((hcone.comp_add_const (s - Wc Z)).comp_linear Wc).const_mul
    (Complex.exp (-lam s)))
  refine (h3.mono_exponents ?_).congr fun X => ?_
  · rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
    exact ⟨S, rfl⟩
  · simp only [Function.comp_apply, Langlands.Analysis.ConeIntegral.coneIntegral]
    rw [← MeasureTheory.integral_const_mul]
    have hshift := MeasureTheory.integral_add_right_eq_self
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ((K \ J : Finset Roots) → ℝ)))
      (fun h' => Complex.exp (-lam s) * (Complex.exp (lam h') * p' h' *
        Langlands.Analysis.ConeIntegral.gammaProd (coneRootForm hG hi ν D J K hK)
          (coneWeightForm J K) h' (Wc X + (s - Wc Z)))) s
    rw [← hshift]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [p', gammaPrime_add_eq_gammaProd hG hi D hν hJK hK Z s hs h X, add_neg_cancel_right,
      map_add, Complex.exp_add]
    rw [show Complex.exp (-lam s) = (Complex.exp (lam s))⁻¹ from Complex.exp_neg _]
    field_simp
    rfl

/-- **Integrability of a `Γ'` term.** For a real-linear `λ`, a continuous `p` on the coordinates of
`𝔞_P^Q`, `Z ∈ 𝔞_0` and `X ∈ 𝔞_0`, the function `h ↦ e^{λ(h)} p(h) Γ'^Q_P(v(h) + Z, X)` is integrable:
its support is bounded (`cone_support_bounded`). -/
theorem gammaTerm_integrable (hν : IsGenericCocharacter i ν) {J K : Finset Roots}
    (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ)
    (lam : ((K \ J : Finset Roots) → ℝ) →ₗ[ℝ] ℂ) {p : ((K \ J : Finset Roots) → ℝ) → ℂ}
    (hp : Continuous p) (Z X : V T) :
    MeasureTheory.Integrable (fun h => Complex.exp (lam h) * p h *
      (gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h + Z) X : ℂ)) := by
  set hb := mixed_bijective hG hi D hν hJK hK
  set Wc := weightCoordinates hG hi ν D J K
  let e := LinearEquiv.ofBijective (Langlands.Analysis.ConeIntegral.mixed
    (coneRootForm hG hi ν D J K hK) (coneWeightForm J K) Finset.univ) (hb Finset.univ)
  let c : (K \ J : Finset Roots) → ℝ := fun α =>
    eval T α.1 (levelProjection hG hi ν D (J : Set Roots) Z)
  set s := e.symm c with hsdef
  have hs : ∀ α, coneRootForm hG hi ν D J K hK α s = c α := by
    intro α
    have h1 : Langlands.Analysis.ConeIntegral.mixed (coneRootForm hG hi ν D J K hK)
        (coneWeightForm J K) Finset.univ s = c := e.apply_symm_apply c
    have h2 := congrFun h1 α
    simpa [Langlands.Analysis.ConeIntegral.mixed_apply] using h2
  have hpc : Continuous (fun h => p (h + -s)) := hp.comp (continuous_id.add continuous_const)
  have hint := (Langlands.Analysis.ConeIntegral.integrable_coneIntegrand MeasureTheory.volume
    (cone_support_bounded hG hi D hν hJK hK) hpc lam (Wc X + (s - Wc Z))).const_mul
      (Complex.exp (-lam s))
  have hint2 := hint.comp_add_right s
  refine hint2.congr (Filter.Eventually.of_forall fun h => ?_)
  simp only [gammaPrime_add_eq_gammaProd hG hi D hν hJK hK Z s hs h X, add_neg_cancel_right,
    map_add, Complex.exp_add]
  rw [show Complex.exp (-lam s) = (Complex.exp (lam s))⁻¹ from Complex.exp_neg _]
  field_simp
  rfl

/-- **The integral of a `Γ'` term with Arthur's exponents.** If the exponent is `Λ ∘ v` for a
real-linear `Λ` on `𝔞_0`, the exponents of `X ↦ ∫ e^{Λ(v(h))} p(h) Γ'^Q_P(v(h) + Z, X) dh` are the forms
`X ↦ Λ((X − X_Q)_{P'})` for the standard parabolic subgroups `P ⊆ P' ⊆ Q`, `Δ_0^{P'} = J ∪ S`
(`splitCoordinateVector_conePoint`). -/
theorem gammaTerm_integral_isPolyExpWithin_levelProjection (hν : IsGenericCocharacter i ν)
    {J K : Finset Roots} (hJK : J ⊆ K) (hK : (K : Set Roots) ⊆ Δ) (Λ : V T →ₗ[ℝ] ℂ) {d : ℕ}
    {p : ((K \ J : Finset Roots) → ℝ) → ℂ}
    (hp : p ∈ Langlands.Global.polynomialFunctions ((K \ J : Finset Roots) → ℝ) d) (Z : V T) :
    Langlands.Analysis.IsPolyExpWithin
      {ℓ | ∃ S : Finset (K \ J : Finset Roots), ℓ = Λ.comp
        ((levelProjection hG hi ν D ((J ∪ S.image Subtype.val : Finset Roots) : Set Roots)).comp
          (LinearMap.id - levelProjection hG hi ν D (K : Set Roots)))}
      (2 ^ Fintype.card (K \ J : Finset Roots) * (d + 1))
      (fun X => ∫ h, Complex.exp (Λ (splitCoordinateVector hG hi ν D J K hK h)) * p h *
        (gammaPrime hG hi ν D J K (splitCoordinateVector hG hi ν D J K hK h + Z) X : ℂ)) := by
  refine (gammaTerm_integral_isPolyExpWithin hG hi D hν hJK hK
    (Λ ∘ₗ splitCoordinateVector hG hi ν D J K hK) hp Z).mono_exponents ?_
  rintro _ ⟨S, rfl⟩
  refine ⟨S, LinearMap.ext fun X => ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [← splitCoordinateVector_conePoint hG hi D hν hJK hK S X]
  rfl

end Langlands.GroupScheme.ArthurRelative
