import Langlands.Geometry.Building.RankOneVertexParabolic
import Langlands.Geometry.Building.AffineIwahoriTitsBuildingProof

/-! # The Iwahori index at a vertex of a rank-one apartment

Let `Ca` be the chamber `(n, n + 1)` of a rank-one chart, `x` its vertex with coordinate `n`,
and `Ca'` the chamber `(n - 1, n)`. An element `m ∈ N(F) ∩ G(F)^0` that stabilizes the facet of
`x` but not `Ca` maps `Ca` onto `Ca'` (`IsBuildingTitsSystem.smul_eq_left_neighbor`), so
`m I m⁻¹` is the Iwahori subgroup of `Ca'`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Group Langlands.Group.TitsSystem Langlands.Group.RelativeWeyl
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-! ### A general index lemma -/

/-- If every element `h` of `H` is `u k` with `u ∈ U ≤ H` and `k ∈ J`, then
`[H : H ∩ J] = [U : U ∩ J]`. -/
theorem relIndex_eq_relIndex_of_forall_exists {G : Type*} [Group G] {H J U : Subgroup G}
    (hUH : U ≤ H) (hdec : ∀ h ∈ H, ∃ u ∈ U, u⁻¹ * h ∈ J) :
    J.relIndex H = J.relIndex U := by
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index, Subgroup.index]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun q : U ⧸ J.subgroupOf U =>
    Quotient.liftOn' q (fun u : U => (QuotientGroup.mk ⟨u, hUH u.2⟩ : H ⧸ J.subgroupOf H))
      (fun u u' huu' => by
        apply QuotientGroup.eq.2
        have := Subgroup.mem_subgroupOf.1 ((QuotientGroup.leftRel_apply).1 huu')
        rw [Subgroup.mem_subgroupOf]
        simpa using this)) ⟨?_, ?_⟩)
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H u =>
    induction b using QuotientGroup.induction_on with
    | H u' =>
    apply QuotientGroup.eq.2
    have := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at this ⊢
    simpa using this
  · intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
    obtain ⟨u, hu, huh⟩ := hdec h h.2
    refine ⟨QuotientGroup.mk ⟨u, hu⟩, ?_⟩
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    simpa using huh

/-! ### Closed chambers in a rank-one chart -/

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : ValuationBuildingData G}

/-- A point of `(k, k + 1)` has facet `(k, k + 1)`. -/
theorem RankOneChart.exists_facet_eq_Ioo (T : AffineRootSystem.RankOneChart B.affineRoots)
    (k : ℤ) :
    ∃ c : B.Apartment, (∀ j : ℤ, T.coord c ≠ j) ∧ ⌊T.coord c⌋ = k ∧
      AffineRootSystem.facet B.affineRoots c = T.coord ⁻¹' Set.Ioo (k : ℝ) (k + 1) := by
  obtain ⟨c, hc⟩ := T.coord_surjective (k + 1 / 2)
  have hfl : ⌊T.coord c⌋ = k := by
    rw [Int.floor_eq_iff, hc]
    constructor <;> linarith
  have hcnot : ∀ j : ℤ, T.coord c ≠ j := by
    intro j hj
    rw [hc] at hj
    have h1 : k < j := by
      have : (k : ℝ) < j := by linarith
      exact_mod_cast this
    have h2 : j < k + 1 := by
      have : (j : ℝ) < k + 1 := by linarith
      exact_mod_cast this
    omega
  refine ⟨c, hcnot, hfl, ?_⟩
  ext y
  rw [T.mem_facet_iff hcnot, hfl]
  rfl

/-- A point of the apartment lies in the closure of the building facet of the chamber
`(k, k + 1)` exactly when its coordinate lies in `[k, k + 1]`. -/
theorem RankOneChart.mem_buildingFacetClosure_iff (hD : B.SatisfiesApartmentAxioms)
    (T : AffineRootSystem.RankOneChart B.affineRoots) {k : ℤ} (Cc : BuildingFacet B)
    (hCc : Cc.val = B.apartmentMap '' (T.coord ⁻¹' Set.Ioo (k : ℝ) (k + 1)))
    (z : B.Apartment) :
    B.apartmentMap z ∈ B.buildingFacetClosure Cc ↔ (k : ℝ) ≤ T.coord z ∧ T.coord z ≤ k + 1 := by
  obtain ⟨c, hcnot, hfl, hc⟩ := RankOneChart.exists_facet_eq_Ioo T k
  have hCc' : Cc.val = B.translatedApartmentMap 1 '' AffineRootSystem.facet B.affineRoots c := by
    rw [hCc, hc]
    simp only [translatedApartmentMap_one]
  rw [B.buildingFacetClosure_eq_image hD Cc 1 c hCc', ← hfl, ← T.mem_facetClosure_iff hcnot]
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [translatedApartmentMap_one] at hwz
    rwa [← B.apartmentMap_injective' hwz]
  · intro hz
    exact ⟨z, hz, translatedApartmentMap_one _ _⟩

end ValuationBuildingData

/-! ### The image of a chamber under a rank-one reflection -/

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {Ca : Set P.Apartment} {W : Type u} [Group W]
  {π : P.normalizerInZero →* W} {Sgen : Set W}

namespace IsBuildingTitsSystem

variable (hD : P.toValuationBuildingData.SatisfiesApartmentAxioms)
  (hT : P.IsBuildingTitsSystem Ca π Sgen)
include hD hT

/-- **The reflection at a vertex.** Let `Ca = (n, n + 1)` in a rank-one chart and `x` the
vertex with coordinate `n`. An element `m ∈ N(F) ∩ G(F)^0` that stabilizes the facet of `x` but
does not lie in the Iwahori subgroup of `Ca` maps `Ca` onto `(n - 1, n)`. -/
theorem smul_eq_left_neighbor (T : AffineRootSystem.RankOneChart P.affineRoots) {n : ℤ}
    (hCa : Ca = T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)) {x : P.Apartment} (hx : T.coord x = n)
    (m : P.normalizerInZero)
    (hmx : (m : P.zeroSubgroup) ∈ P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)))
    (hmI : (m : P.zeroSubgroup) ∉ P.chamberZeroStabilizerIn Ca) :
    normalizerInZeroPoint m • Ca = T.coord ⁻¹' Set.Ioo ((n : ℝ) - 1) n := by
  classical
  have hCaC : AffineRootSystem.IsChamber P.affineRoots Ca := (T.isChamber_iff Ca).2 ⟨n, hCa⟩
  set mp := normalizerInZeroPoint m with hmp
  have hCa''C : AffineRootSystem.IsChamber P.affineRoots (mp • Ca) :=
    hCaC.image (hD.range_le_extendedAffineWeylGroup ⟨mp, rfl⟩).1
  obtain ⟨k, hk⟩ := (T.isChamber_iff _).1 hCa''C
  let CmF : BuildingFacet P.toValuationBuildingData :=
    ⟨P.apartmentMap '' (mp • Ca), P.toValuationBuildingData.isFacet_image hCa''C.isFacet⟩
  have hstab : P.facetZeroStabilizer CmF =
      conjugateSubgroup (m : P.zeroSubgroup) (P.chamberZeroStabilizerIn Ca) := by
    change P.zeroStabilizerIn (P.apartmentMap '' (mp • Ca)) = _
    rw [← P.normalizer_smul_image_apartmentMap mp Ca, coe_normalizerInZeroPoint,
      P.zeroStabilizerIn_smul]
    rfl
  -- The facet of `x` lies in the closure of `m • Ca`.
  have hI : P.chamberZeroStabilizerIn Ca ≤
      P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) := by
    obtain ⟨s, hs, hst⟩ := hT.exists_facetZeroStabilizer_eq_singleton hD T hCa (Or.inl hx)
    rw [hst]
    exact hT.isTitsSystem.le_of_coe_eq rfl
  have hle : P.facetZeroStabilizer CmF ≤
      P.facetZeroStabilizer (P.buildingFacetAt (P.apartmentMap x)) := by
    rw [hstab]
    intro g hg
    rw [mem_conjugateSubgroup_iff_inv] at hg
    have := (P.facetZeroStabilizer _).mul_mem
      ((P.facetZeroStabilizer _).mul_mem hmx (hI hg)) ((P.facetZeroStabilizer _).inv_mem hmx)
    simpa [mul_assoc] using this
  have hprec := (hT.facetPrecedes_iff _ CmF).2 hle
  have hxcl : P.apartmentMap x ∈ P.buildingFacetClosure CmF :=
    (P.toValuationBuildingData.mem_buildingFacetClosure_iff_facetPrecedes hD CmF _).2 hprec
  rw [ValuationBuildingData.RankOneChart.mem_buildingFacetClosure_iff hD T CmF
    (show CmF.val = _ from congrArg (P.apartmentMap '' ·) hk), hx] at hxcl
  obtain ⟨h1, h2⟩ := hxcl
  have h1' : k ≤ n := by exact_mod_cast h1
  have h2' : n ≤ k + 1 := by
    have : (n : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; exact h2
    exact_mod_cast this
  rcases (show k = n ∨ k = n - 1 by omega) with rfl | rfl
  · exfalso
    apply hmI
    apply (hT.isTitsSystem.conjugate_borel_eq_self_iff _).1
    rw [← hstab]
    change P.zeroStabilizerIn (P.apartmentMap '' (mp • Ca)) = P.zeroStabilizerIn (P.apartmentMap '' Ca)
    rw [hk, hCa]
  · rw [hk]
    push_cast
    ring_nf

end IsBuildingTitsSystem

/-! ### Roots `{±a, ±2a}` -/

section Roots

variable {a : characterLattice P.S}

/-- If the relative roots are `{a, -a, 2a, -2a}` and `⟨a, ν⟩ > 0`, the only indivisible root
positive on `ν` is `a`. -/
theorem indivisiblePositiveRoots_eq_of_relativeRoots_eq
    (hroots : relativeRoots P.i = {a, -a, 2 • a, -(2 • a)}) {ν : cocharacterLattice P.S}
    (hν : 0 < latticePairing P.S a ν) :
    RelativeRoot.indivisiblePositiveRoots P.i ν = {a} := by
  have hpair : ∀ (m : ℕ) (c : characterLattice P.S),
      latticePairing P.S (m • c) ν = m * latticePairing P.S c ν := by
    intro m c
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  have hneg : ∀ c : characterLattice P.S, latticePairing P.S (-c) ν = -latticePairing P.S c ν := by
    intro c
    rw [map_neg, LinearMap.neg_apply]
  ext c
  simp only [RelativeRoot.indivisiblePositiveRoots, RelativeRoot.indivisibleRoots,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hc, hdiv⟩, hpos⟩
    rw [hroots] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rfl
    · rw [hneg] at hpos
      omega
    · exfalso
      exact hdiv a (by rw [hroots]; simp) 2 one_lt_two rfl
    · rw [hneg, hpair] at hpos
      push_cast at hpos
      omega
  · rintro rfl
    refine ⟨⟨by rw [hroots]; simp, fun c hc m hm hmc => ?_⟩, hν⟩
    have hp := congrArg (fun χ => latticePairing P.S χ ν) hmc
    simp only [hpair] at hp
    have hm' : (1 : ℤ) < m := by exact_mod_cast hm
    rw [hroots] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · nlinarith
    · rw [hneg] at hp
      nlinarith
    · rw [hpair] at hp
      push_cast at hp
      nlinarith
    · rw [hneg, hpair] at hp
      push_cast at hp
      nlinarith

/-- The relative roots `{a, -a, 2a, -2a}` are also `{-a, a, 2(-a), -2(-a)}`. -/
theorem relativeRoots_eq_neg (hroots : relativeRoots P.i = {a, -a, 2 • a, -(2 • a)}) :
    relativeRoots P.i = {-a, -(-a), 2 • (-a), -(2 • (-a))} := by
  rw [hroots, neg_neg, smul_neg, neg_neg]
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The form of `-a` is the negative of the form of `a`. -/
theorem rootForm_neg (ha : a ∈ relativeRoots P.i) (hna : -a ∈ relativeRoots P.i) :
    rootForm P.i ⟨-a, hna⟩ = -rootForm P.i ⟨a, ha⟩ := by
  apply LinearMap.ext
  intro v
  refine Submodule.Quotient.induction_on _ v fun w => ?_
  rw [rootForm_mk, LinearMap.neg_apply, rootForm_mk, eval_neg_char]

end Roots

/-! ### Least non-negative functionals on a chamber of a rank-one chart -/

/-- In a rank-one chart, on the chamber `(k, k + 1)`, the functional `κ · (coord − e)` with
derivative `α` is the least non-negative one when `κ > 0` and `e = k`, or `κ < 0` and
`e = k + 1`. -/
theorem isLeastNonnegativeFunctional_of_chart (T : AffineRootSystem.RankOneChart P.affineRoots)
    {k : ℤ} {Cb : Set P.Apartment} (hCb : Cb = T.coord ⁻¹' Set.Ioo (k : ℝ) (k + 1))
    (α : relativeRoots P.i) (ψ : P.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm P.i α)
    {κ e : ℝ} (hψv : ∀ z, ψ z = κ * (T.coord z - e))
    (he : (0 < κ ∧ e = k) ∨ (κ < 0 ∧ e = k + 1)) :
    P.IsLeastNonnegativeFunctional α Cb ψ := by
  refine ⟨hψ, ?_, ?_⟩
  · intro z hz
    rw [hCb, Set.mem_preimage, Set.mem_Ioo] at hz
    rw [hψv]
    rcases he with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · nlinarith
    · nlinarith
  · intro ψ' hψ' hnn z
    obtain ⟨z₀⟩ := (inferInstance : Nonempty P.Apartment)
    have hconst : ∀ y, ψ' y = ψ y + (ψ' z₀ - ψ z₀) := by
      intro y
      have h1 := AffineMap.linear_apply_vsub ψ y z₀
      have h2 := AffineMap.linear_apply_vsub ψ' y z₀
      rw [hψ', ← hψ, h1, vsub_eq_sub] at h2
      rw [vsub_eq_sub] at h2
      linarith
    set d := ψ' z₀ - ψ z₀ with hd
    rw [hconst z]
    suffices 0 ≤ d by linarith
    by_contra hneg
    push Not at hneg
    rcases he with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · set t : ℝ := k + min (1 / 2) (-d / (2 * κ)) with ht
      have hm1 : min (1 / 2 : ℝ) (-d / (2 * κ)) ≤ -d / (2 * κ) := min_le_right _ _
      have hm2 : 0 < min (1 / 2 : ℝ) (-d / (2 * κ)) :=
        lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have hm3 : min (1 / 2 : ℝ) (-d / (2 * κ)) ≤ 1 / 2 := min_le_left _ _
      obtain ⟨y, hy⟩ := T.coord_surjective t
      have hyC : y ∈ Cb := by
        rw [hCb, Set.mem_preimage, Set.mem_Ioo, hy, ht]
        constructor <;> linarith
      have := hnn y hyC
      rw [hconst y, hψv, hy, ht] at this
      have hkey : κ * min (1 / 2 : ℝ) (-d / (2 * κ)) ≤ -d / 2 := by
        calc κ * min (1 / 2 : ℝ) (-d / (2 * κ)) ≤ κ * (-d / (2 * κ)) :=
              mul_le_mul_of_nonneg_left hm1 hκ.le
          _ = -d / 2 := by field_simp
      nlinarith
    · set t : ℝ := k + 1 - min (1 / 2) (d / (2 * κ)) with ht
      have hm1 : min (1 / 2 : ℝ) (d / (2 * κ)) ≤ d / (2 * κ) := min_le_right _ _
      have hm2 : 0 < min (1 / 2 : ℝ) (d / (2 * κ)) :=
        lt_min (by norm_num) (div_pos_of_neg_of_neg hneg (by linarith))
      have hm3 : min (1 / 2 : ℝ) (d / (2 * κ)) ≤ 1 / 2 := min_le_left _ _
      obtain ⟨y, hy⟩ := T.coord_surjective t
      have hyC : y ∈ Cb := by
        rw [hCb, Set.mem_preimage, Set.mem_Ioo, hy, ht]
        constructor <;> linarith
      have := hnn y hyC
      rw [hconst y, hψv, hy, ht] at this
      have hkey : -κ * min (1 / 2 : ℝ) (d / (2 * κ)) ≤ -κ * (d / (2 * κ)) :=
        mul_le_mul_of_nonneg_left hm1 (by linarith)
      have hκ0 : κ ≠ 0 := ne_of_lt hκ
      have hkey' : -κ * (d / (2 * κ)) = -d / 2 := by
        field_simp
      nlinarith

/-! ### The Iwahori subgroups of two adjacent chambers -/

/-- If the only indivisible root positive on `ν` is `b`, then `U(ν)(F) ∩ I = U_{ψ_b}` for the
least non-negative functional `ψ_b` on the chamber. -/
theorem zeroStabilizerUnipotentPoints_eq_affineRootGroup {Cb : Set P.Apartment}
    {ν : cocharacterLattice P.S} (h : P.IsOrderedRootProductBijective Cb ν)
    (ψ : relativeRoots P.i → (P.Apartment →ᵃ[ℝ] ℝ))
    (hψ : ∀ α : relativeRoots P.i, (α : characterLattice P.S) ∈ RelativeRoot.indivisibleRoots P.i →
      P.IsLeastNonnegativeFunctional α Cb (ψ α))
    (b : relativeRoots P.i)
    (hb : RelativeRoot.indivisiblePositiveRoots P.i ν = {(b : characterLattice P.S)}) :
    P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Cb) = P.affineRootGroup b (ψ b) := by
  obtain ⟨-, hrange⟩ := h ψ hψ 1 ![b] (fun i j _ => Subsingleton.elim i j) (by
    rw [hb]
    ext c
    simp)
  apply SetLike.coe_injective
  rw [← hrange]
  ext g
  constructor
  · rintro ⟨u, rfl⟩
    have := (u 0).2
    simpa [orderedAffineRootProduct] using this
  · intro hg
    refine ⟨fun j => ⟨g, ?_⟩, ?_⟩
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      exact hg
    · simp [orderedAffineRootProduct]

/-- **The Iwahori index of two adjacent chambers.** Let the relative roots be
`{a, -a, 2a, -2a}`, `T` a rank-one chart with `rootForm a (z -ᵥ z') = c · (coord z - coord z')`
for some `c > 0`, `x` a point with coordinate `n`, and `ψ` the functional with derivative `a`
vanishing at `x`. With the Iwahori decomposition at the chambers `Ca = (n, n + 1)` and
`Ca' = (n - 1, n)` for a cocharacter `ν` with `⟨a, ν⟩ > 0`,
`[I_{Ca} : I_{Ca} ∩ I_{Ca'}] = [U_ψ : U_{ψ + c}]`. -/
theorem relIndex_zeroStabilizer_left_neighbor (T : AffineRootSystem.RankOneChart P.affineRoots)
    {a : characterLattice P.S} (hroots : relativeRoots P.i = {a, -a, 2 • a, -(2 • a)})
    (ha : a ∈ relativeRoots P.i) {c : ℝ} (hc : 0 < c)
    (hTa : ∀ z z', rootForm P.i ⟨a, ha⟩ (z -ᵥ z') = c * (T.coord z - T.coord z'))
    {n : ℤ} {x : P.Apartment} (hx : T.coord x = n)
    {ν : cocharacterLattice P.S} (hν : 0 < latticePairing P.S a ν)
    (hI1 : P.IsIwahoriDecompositionAt (T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)) ν)
    (hI2 : P.IsIwahoriDecompositionAt (T.coord ⁻¹' Set.Ioo ((n : ℝ) - 1) n) ν)
    (ψ : P.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm P.i ⟨a, ha⟩) (hψx : ψ x = 0) :
    (P.zeroStabilizer (P.apartmentMap '' (T.coord ⁻¹' Set.Ioo ((n : ℝ) - 1) n))).relIndex
        (P.zeroStabilizer (P.apartmentMap '' (T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1)))) =
      (P.affineRootGroup a (ψ + AffineMap.const ℝ P.Apartment c)).relIndex
        (P.affineRootGroup a ψ) := by
  classical
  set Ca := T.coord ⁻¹' Set.Ioo (n : ℝ) (n + 1) with hCa
  set Ca' := T.coord ⁻¹' Set.Ioo ((n : ℝ) - 1) n with hCa'
  have hCa'k : Ca' = T.coord ⁻¹' Set.Ioo (((n - 1 : ℤ)) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) := by
    rw [hCa']
    push_cast
    ring_nf
  have hna : -a ∈ relativeRoots P.i := by
    rw [hroots]
    simp
  have hν' : 0 < latticePairing P.S (-a) (-ν) := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact hν
  have hane : -a ≠ a := by
    intro h
    have : latticePairing P.S (-a) ν = latticePairing P.S a ν := by rw [h]
    rw [map_neg, LinearMap.neg_apply] at this
    omega
  have hψv : ∀ z, ψ z = c * (T.coord z - n) := by
    intro z
    have h1 := AffineMap.linear_apply_vsub ψ z x
    rw [hψ, hTa, hψx, hx, vsub_eq_sub, sub_zero] at h1
    linarith
  have hlin_neg : (-ψ).linear = rootForm P.i ⟨-a, hna⟩ := by
    rw [rootForm_neg ha hna, ← hψ]
    rfl
  have hlin_negc : (-ψ + AffineMap.const ℝ P.Apartment c).linear = rootForm P.i ⟨-a, hna⟩ := by
    rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, hlin_neg]
  have hlin_c : (ψ + AffineMap.const ℝ P.Apartment c).linear = rootForm P.i ⟨a, ha⟩ := by
    rw [AffineMap.add_linear, AffineMap.const_linear, add_zero, hψ]
  -- The indivisible roots are `a` and `-a`.
  have hindiv : ∀ α : relativeRoots P.i,
      (α : characterLattice P.S) ∈ RelativeRoot.indivisibleRoots P.i →
        α = ⟨a, ha⟩ ∨ α = ⟨-a, hna⟩ := by
    intro α hα
    have h1 : (α : characterLattice P.S) ∈ ({a, -a, 2 • a, -(2 • a)} : Set _) := by
      rw [← hroots]
      exact α.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
    · exact absurd h.symm (hα.2 a ha 2 one_lt_two)
    · exact absurd (by rw [h, smul_neg]) (hα.2 (-a) hna 2 one_lt_two)
  let fam : (P.Apartment →ᵃ[ℝ] ℝ) → (P.Apartment →ᵃ[ℝ] ℝ) → relativeRoots P.i →
      (P.Apartment →ᵃ[ℝ] ℝ) :=
    fun f g α => if (α : characterLattice P.S) = a then f else g
  have hfam_a : ∀ f g, fam f g ⟨a, ha⟩ = f := fun f g => by simp [fam]
  have hfam_na : ∀ f g, fam f g ⟨-a, hna⟩ = g := fun f g => by simp [fam, hane]
  have hfam : ∀ {Cb : Set P.Apartment} (f g : P.Apartment →ᵃ[ℝ] ℝ),
      P.IsLeastNonnegativeFunctional ⟨a, ha⟩ Cb f →
      P.IsLeastNonnegativeFunctional ⟨-a, hna⟩ Cb g →
      ∀ α : relativeRoots P.i, (α : characterLattice P.S) ∈ RelativeRoot.indivisibleRoots P.i →
        P.IsLeastNonnegativeFunctional α Cb (fam f g α) := by
    intro Cb f g hf hg α hα
    rcases hindiv α hα with rfl | rfl
    · rw [hfam_a]
      exact hf
    · rw [hfam_na]
      exact hg
  -- Least non-negative functionals on `Ca` and `Ca'`.
  have hL1 : P.IsLeastNonnegativeFunctional ⟨a, ha⟩ Ca ψ :=
    isLeastNonnegativeFunctional_of_chart T hCa _ ψ hψ hψv (Or.inl ⟨hc, rfl⟩)
  have hL2 : P.IsLeastNonnegativeFunctional ⟨-a, hna⟩ Ca (-ψ + AffineMap.const ℝ P.Apartment c) :=
    isLeastNonnegativeFunctional_of_chart T hCa _ _ hlin_negc (κ := -c) (e := n + 1)
      (fun z => by
        simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.coe_neg, Pi.neg_apply,
          AffineMap.coe_const, Function.const_apply, hψv]
        ring)
      (Or.inr ⟨by linarith, rfl⟩)
  have hL3 : P.IsLeastNonnegativeFunctional ⟨a, ha⟩ Ca' (ψ + AffineMap.const ℝ P.Apartment c) :=
    isLeastNonnegativeFunctional_of_chart T hCa'k _ _ hlin_c (κ := c) (e := ((n - 1 : ℤ) : ℝ))
      (fun z => by
        simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.coe_const, Function.const_apply,
          hψv]
        push_cast
        ring)
      (Or.inl ⟨hc, rfl⟩)
  have hL4 : P.IsLeastNonnegativeFunctional ⟨-a, hna⟩ Ca' (-ψ) :=
    isLeastNonnegativeFunctional_of_chart T hCa'k _ _ hlin_neg (κ := -c) (e := n)
      (fun z => by
        simp only [AffineMap.coe_neg, Pi.neg_apply, hψv]
        ring)
      (Or.inr ⟨by linarith, by push_cast; ring⟩)
  have hpos := indivisiblePositiveRoots_eq_of_relativeRoots_eq hroots hν
  have hneg := indivisiblePositiveRoots_eq_of_relativeRoots_eq (relativeRoots_eq_neg hroots) hν'
  have hU : P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca) = P.affineRootGroup a ψ := by
    have := zeroStabilizerUnipotentPoints_eq_affineRootGroup hI1.orderedProduct_pos
      (fam ψ (-ψ + AffineMap.const ℝ P.Apartment c)) (hfam _ _ hL1 hL2) ⟨a, ha⟩ hpos
    rwa [hfam_a] at this
  have hU' : P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca') =
      P.affineRootGroup a (ψ + AffineMap.const ℝ P.Apartment c) := by
    have := zeroStabilizerUnipotentPoints_eq_affineRootGroup hI2.orderedProduct_pos
      (fam (ψ + AffineMap.const ℝ P.Apartment c) (-ψ)) (hfam _ _ hL3 hL4) ⟨a, ha⟩ hpos
    rwa [hfam_a] at this
  have hV : P.zeroStabilizerUnipotentPoints (-ν) (P.apartmentMap '' Ca) =
      P.affineRootGroup (-a) (-ψ + AffineMap.const ℝ P.Apartment c) := by
    have := zeroStabilizerUnipotentPoints_eq_affineRootGroup hI1.orderedProduct_neg
      (fam ψ (-ψ + AffineMap.const ℝ P.Apartment c)) (hfam _ _ hL1 hL2) ⟨-a, hna⟩ hneg
    rwa [hfam_na] at this
  have hV' : P.zeroStabilizerUnipotentPoints (-ν) (P.apartmentMap '' Ca') =
      P.affineRootGroup (-a) (-ψ) := by
    have := zeroStabilizerUnipotentPoints_eq_affineRootGroup hI2.orderedProduct_neg
      (fam (ψ + AffineMap.const ℝ P.Apartment c) (-ψ)) (hfam _ _ hL3 hL4) ⟨-a, hna⟩ hneg
    rwa [hfam_na] at this
  have hVV' : P.affineRootGroup (-a) (-ψ + AffineMap.const ℝ P.Apartment c) ≤
      P.affineRootGroup (-a) (-ψ) := by
    have h := P.apartment.affineRootGroup_add_const_antitone (-a) (-ψ) hc.le
    have h0 : -ψ + AffineMap.const ℝ P.Apartment (0 : ℝ) = -ψ := by
      ext
      simp
    simpa only [h0] using h
  -- Every element of `I_{Ca}` is `u k` with `u ∈ U(ν)(F) ∩ I_{Ca}` and `k ∈ I_{Ca'}`.
  have hdec : ∀ h ∈ P.zeroStabilizer (P.apartmentMap '' Ca),
      ∃ u ∈ P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca),
        u⁻¹ * h ∈ P.zeroStabilizer (P.apartmentMap '' Ca') := by
    intro h hh
    rw [← SetLike.mem_coe, ← hI1.range_product] at hh
    obtain ⟨⟨u, z, v⟩, rfl⟩ := hh
    refine ⟨u, u.2, ?_⟩
    simp only [zeroStabilizerProduct]
    rw [show (u : rationalPoints G)⁻¹ * (u * rationalPoints.map P.centralizer.j
        (z : rationalPoints P.centralizer.Z) * v) =
        rationalPoints.map P.centralizer.j (z : rationalPoints P.centralizer.Z) * v by group]
    refine Subgroup.mul_mem _ (hI2.map_centralizerZero_le ⟨z, z.2, rfl⟩) ?_
    have hv : (v : rationalPoints G) ∈
        P.affineRootGroup (-a) (-ψ + AffineMap.const ℝ P.Apartment c) := by
      rw [← hV]
      exact v.2
    have hv' : (v : rationalPoints G) ∈
        P.zeroStabilizerUnipotentPoints (-ν) (P.apartmentMap '' Ca') := by
      rw [hV']
      exact hVV' hv
    exact (Subgroup.mem_inf.1 hv').2
  rw [relIndex_eq_relIndex_of_forall_exists (show P.zeroStabilizerUnipotentPoints ν
    (P.apartmentMap '' Ca) ≤ P.zeroStabilizer (P.apartmentMap '' Ca) from inf_le_right) hdec,
    ← Subgroup.inf_relIndex_right]
  have hinf : P.zeroStabilizer (P.apartmentMap '' Ca') ⊓
      P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca) =
      P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca') ⊓
        P.zeroStabilizerUnipotentPoints ν (P.apartmentMap '' Ca) := by
    ext g
    simp only [zeroStabilizerUnipotentPoints, Subgroup.mem_inf]
    tauto
  rw [hinf, Subgroup.inf_relIndex_right, hU, hU']

end ParahoricBuildingData

end Langlands.Geometry.Building
