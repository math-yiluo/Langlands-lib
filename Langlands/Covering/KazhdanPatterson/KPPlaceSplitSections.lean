import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-!
# Functions on the adelic cover built from one place

Let `D` be restricted-product cocycle data, `G` its adelic cover, `j_i` the inclusion of the local
cover `G_i` at the index `i` (`RestrictedProductCocycleData.localEmbedding`) and `C_i` the
elements of `G` commuting with the image of `j_i` (`localCommutant`). Every element of `G` is
`y * j_i(k)` with `y ∈ C_i` (`exists_eq_localCommutant_mul_localEmbedding`). For a function `F` on `G`, a point
`x₀` of `G_i` and a function `S` on `G_i`, `placeSection i F x₀ S` is the function
`y * j_i(k) ↦ F(y * j_i(x₀)) * S(k)`, computed from one chosen splitting of each element.

Every result below on the values of `placeSection` assumes `IsCentrallyCompatible i F S`: `F` and
`S` transform in the same way under the centre of `G_i`, that is
`F(e * j_i(z)) * S(k) = F(e) * S(z * k)` for central `z`. Without it the value at `y * j_i(k)`
depends on the splitting.

* `placeSection_mul_localEmbedding_eq`: under central compatibility, the value at `y * j_i(k)` is
  `F(y * j_i(x₀)) * S(k)` for every splitting, not only the chosen one.
* `placeSection_mul_localEmbedding`, `placeSection_mul_eq`: under central compatibility, right
  translation by `j_i(h)` is right translation of `S` by `h`, and left multiplication by
  `q' * j_i(q_i)` with `q' ∈ C_i` multiplies the commutant part by `q'` and the local part by
  `q_i`.
* `continuous_placeSection`: for the topology of the adelic cover
  (`RestrictedProductCocycleData.adelicTopology`), under central compatibility, `placeSection` is
  continuous when `F` is continuous and `S` is locally constant at every point
  (`∀ k, ∀ᶠ w in 𝓝 1, S (k * w) = S k`).
* `placeSection_eventually_mul_eq`: under central compatibility, invariance of `F` under right
  translation by the small elements of the kernel of a homomorphism killing the image of `j_i`
  passes to `placeSection` when `S` is right invariant under one neighbourhood of `1`, uniformly
  in the point (`∀ᶠ w in 𝓝 1, ∀ k, S (k * w) = S k`).
* `isArchimedeanSmooth_placeSection`: under central compatibility, archimedean smoothness passes
  from `F` to `placeSection` when the elements over archimedean matrices lie in `C_i`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A) [DecidableEq ι]

section Algebra

/-- An element of the adelic cover whose underlying family is trivial at `i` commutes with the
image of the local cover at `i`. -/
theorem mem_localCommutant_of_right_eq_one {i : ι} {w : D.cocycle.Extension}
    (hw : w.right i = 1) : w ∈ D.localCommutant i := by
  obtain ⟨y, hy, x, rfl, hx⟩ := D.exists_eq_localCommutant_mul_localEmbedding i w
  have hxc : x ∈ Subgroup.center (D.localCocycle i).Extension := by
    apply (D.localCocycle i).ker_projection_le_center
    change x.right = 1
    exact hx.trans hw
  rw [mem_localCommutant] at hy ⊢
  intro z
  rw [← mul_assoc, hy z, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    (Subgroup.mem_center_iff.mp hxc z)]

/-- The image of a restricted family with its coordinate at `i` removed commutes with the image
of the local cover at `i`. -/
theorem coverMap_mul_inv_mulSingle_mem_localCommutant (b : D.RestrictedLocalCovers) (i : ι) :
    D.coverMap (b * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))⁻¹) ∈
      D.localCommutant i := by
  rw [mem_localCommutant]
  intro x
  change D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i x) *
      D.coverMap (b * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))⁻¹) =
    D.coverMap (b * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))⁻¹) *
      D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i x)
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro j
  change RestrictedProduct.mulSingle D.liftedLevel i x j * (b j *
      (RestrictedProduct.mulSingle D.liftedLevel i (b i) j)⁻¹) =
    (b j * (RestrictedProduct.mulSingle D.liftedLevel i (b i) j)⁻¹) *
      RestrictedProduct.mulSingle D.liftedLevel i x j
  by_cases h : j = i
  · subst h
    simp
  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ h]

/-- The image of a restricted family splits off its coordinate at `i`. -/
theorem coverMap_eq_mul_localEmbedding (b : D.RestrictedLocalCovers) (i : ι) :
    D.coverMap b = D.coverMap (b * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))⁻¹) *
      D.localEmbedding i (b i) := by
  change D.coverMap b = D.coverMap (b * (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))⁻¹) *
    D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i))
  rw [← map_mul, inv_mul_cancel_right]

/-- The element of `localCommutant i` in a chosen splitting `g = y * j_i(k)`. -/
def splitCommutant (i : ι) (g : D.cocycle.Extension) : D.cocycle.Extension :=
  (D.exists_eq_localCommutant_mul_localEmbedding i g).choose

/-- The local element in a chosen splitting `g = y * j_i(k)`. -/
def splitLocal (i : ι) (g : D.cocycle.Extension) : (D.localCocycle i).Extension :=
  (D.exists_eq_localCommutant_mul_localEmbedding i g).choose_spec.2.choose

theorem splitCommutant_mem (i : ι) (g : D.cocycle.Extension) :
    D.splitCommutant i g ∈ D.localCommutant i :=
  (D.exists_eq_localCommutant_mul_localEmbedding i g).choose_spec.1

theorem splitCommutant_mul_splitLocal (i : ι) (g : D.cocycle.Extension) :
    D.splitCommutant i g * D.localEmbedding i (D.splitLocal i g) = g :=
  (D.exists_eq_localCommutant_mul_localEmbedding i g).choose_spec.2.choose_spec.1.symm

/-- If two splittings `y * j_i(k) = y' * j_i(k')` with `y, y'` in `localCommutant i` agree, then
`k * k'⁻¹` is central in the local cover and `y' = y * j_i(k * k'⁻¹)`. -/
theorem center_of_mul_localEmbedding_eq {i : ι} {y y' : D.cocycle.Extension}
    (hy : y ∈ D.localCommutant i) (hy' : y' ∈ D.localCommutant i)
    {k k' : (D.localCocycle i).Extension}
    (h : y * D.localEmbedding i k = y' * D.localEmbedding i k') :
    k * k'⁻¹ ∈ Subgroup.center (D.localCocycle i).Extension ∧
      y' = y * D.localEmbedding i (k * k'⁻¹) := by
  have hj : D.localEmbedding i (k * k'⁻¹) = y⁻¹ * y' := by
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_inv_cancel_right]
  have hc : y⁻¹ * y' ∈ D.localCommutant i := mul_mem (inv_mem hy) hy'
  refine ⟨Subgroup.mem_center_iff.mpr fun x => D.localEmbedding_injective i ?_, ?_⟩
  · rw [map_mul, map_mul _ (k * k'⁻¹) x, hj]
    exact D.mem_localCommutant.mp hc x
  · rw [hj, mul_inv_cancel_left]

/-- `F` and `S` transform in the same way under the centre of the local cover at `i`. -/
def IsCentrallyCompatible (i : ι) (F : D.cocycle.Extension → ℂ)
    (S : (D.localCocycle i).Extension → ℂ) : Prop :=
  ∀ z ∈ Subgroup.center (D.localCocycle i).Extension, ∀ (e : D.cocycle.Extension)
    (k : (D.localCocycle i).Extension), F (e * D.localEmbedding i z) * S k = F e * S (z * k)

/-- The function `y * j_i(k) ↦ F(y * j_i(x₀)) * S(k)` on the adelic cover, computed from the
chosen splitting of each element. -/
def placeSection (i : ι) (F : D.cocycle.Extension → ℂ) (x₀ : (D.localCocycle i).Extension)
    (S : (D.localCocycle i).Extension → ℂ) : D.cocycle.Extension → ℂ :=
  fun g => F (D.splitCommutant i g * D.localEmbedding i x₀) * S (D.splitLocal i g)

variable {i : ι} {F : D.cocycle.Extension → ℂ} {x₀ : (D.localCocycle i).Extension}
  {S : (D.localCocycle i).Extension → ℂ}

/-- When `F` and `S` are centrally compatible, the value of `placeSection i F x₀ S` at
`y * j_i(k)` with `y ∈ localCommutant i` is `F(y * j_i(x₀)) * S(k)`, for every such splitting. -/
theorem placeSection_mul_localEmbedding_eq (hFS : D.IsCentrallyCompatible i F S)
    {y : D.cocycle.Extension} (hy : y ∈ D.localCommutant i) (k : (D.localCocycle i).Extension) :
    D.placeSection i F x₀ S (y * D.localEmbedding i k) = F (y * D.localEmbedding i x₀) * S k := by
  have hsplit := D.splitCommutant_mul_splitLocal i (y * D.localEmbedding i k)
  obtain ⟨hz, hy'⟩ := D.center_of_mul_localEmbedding_eq hy (D.splitCommutant_mem i _) hsplit.symm
  set k' := D.splitLocal i (y * D.localEmbedding i k)
  change F (D.splitCommutant i (y * D.localEmbedding i k) * D.localEmbedding i x₀) * S k' = _
  rw [hy', mul_assoc, ← map_mul, ← (Subgroup.mem_center_iff.mp hz x₀), map_mul, ← mul_assoc,
    hFS _ hz, inv_mul_cancel_right]

/-- When `F` and `S` are centrally compatible, right translation by `j_i(h)` is right translation
of the local function by `h`. -/
theorem placeSection_mul_localEmbedding (hFS : D.IsCentrallyCompatible i F S)
    (g : D.cocycle.Extension) (h : (D.localCocycle i).Extension) :
    D.placeSection i F x₀ S (g * D.localEmbedding i h) =
      D.placeSection i F x₀ (fun k => S (k * h)) g := by
  conv_lhs => rw [← D.splitCommutant_mul_splitLocal i g]
  rw [mul_assoc, ← map_mul, D.placeSection_mul_localEmbedding_eq hFS (D.splitCommutant_mem i g)]
  rfl

/-- When `F` and `S` are centrally compatible, left multiplication by `q = q' * j_i(q_i)` with
`q' ∈ localCommutant i` multiplies the commutant part of the chosen splitting by `q'` and its
local part by `q_i`. -/
theorem placeSection_mul_eq (hFS : D.IsCentrallyCompatible i F S) {q q' : D.cocycle.Extension}
    (hq' : q' ∈ D.localCommutant i) {qi : (D.localCocycle i).Extension}
    (hq : q = q' * D.localEmbedding i qi) (g : D.cocycle.Extension) :
    D.placeSection i F x₀ S (q * g) =
      F (q' * D.splitCommutant i g * D.localEmbedding i x₀) * S (qi * D.splitLocal i g) := by
  have hc := D.splitCommutant_mem i g
  have he : q * g = (q' * D.splitCommutant i g) * D.localEmbedding i (qi * D.splitLocal i g) := by
    conv_lhs => rw [← D.splitCommutant_mul_splitLocal i g, hq]
    rw [map_mul, mul_assoc, ← mul_assoc (D.localEmbedding i qi),
      D.mem_localCommutant.mp hc qi]
    group
  rw [he, D.placeSection_mul_localEmbedding_eq hFS (mul_mem hq' hc)]

theorem placeSection_add {S₁ S₂ : (D.localCocycle i).Extension → ℂ} :
    D.placeSection i F x₀ (S₁ + S₂) = D.placeSection i F x₀ S₁ + D.placeSection i F x₀ S₂ := by
  funext g
  simp only [placeSection, Pi.add_apply, mul_add]

theorem placeSection_smul (c : ℂ) :
    D.placeSection i F x₀ (c • S) = c • D.placeSection i F x₀ S := by
  funext g
  simp only [placeSection, Pi.smul_apply, smul_eq_mul]
  ring

end Algebra

section Topology

variable [Nonempty ι] [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

omit [Nonempty ι] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension] in
/-- The inclusion of one factor in the restricted product of the local covers is continuous. -/
theorem continuous_mulSingleMonoidHom (i : ι) :
    Continuous (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i) := by
  let T : Set ι := {i}ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (eventually_cofinite_ne i)
  let f (x : (D.localCocycle i).Extension) :
      Πʳ j, [(D.localCocycle j).Extension, D.liftedLevel j]_[𝓟 T] :=
    ⟨Pi.mulSingle i x, eventually_principal.mpr fun j hj => by
      rw [Pi.mulSingle_eq_of_ne (show j ≠ i from hj)]
      exact (D.liftedLevel j).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
    continuous_pi fun j => by
      change Continuous (fun x : (D.localCocycle i).Extension =>
        Pi.mulSingle (M := fun j => (D.localCocycle j).Extension) i x j)
      by_cases hj : j = i
      · subst j
        simp only [Pi.mulSingle_eq_same]
        exact continuous_id
      · simpa only [Pi.mulSingle_eq_of_ne hj] using
          (continuous_const : Continuous (fun _ : (D.localCocycle i).Extension =>
            (1 : (D.localCocycle j).Extension)))
  exact (RestrictedProduct.continuous_inclusion hT).comp hf

include hOpen in
/-- **Small splittings.** For neighbourhoods `N` of `1` in the adelic cover and `N_i` of `1` in
the local cover, every element near `1` is `y * j_i(k)` with `y ∈ N ∩ localCommutant i` and
`k ∈ N_i`: split the restricted families near `1` at the coordinate `i`, and use that the cover
map is open. -/
theorem eventually_exists_mul_localEmbedding (i : ι) {N : Set D.cocycle.Extension}
    (hN : N ∈ 𝓝 (1 : D.cocycle.Extension)) {Ni : Set (D.localCocycle i).Extension}
    (hNi : Ni ∈ 𝓝 (1 : (D.localCocycle i).Extension)) :
    ∀ᶠ w in 𝓝 (1 : D.cocycle.Extension), ∃ y ∈ D.localCommutant i, y ∈ N ∧
      ∃ k ∈ Ni, w = y * D.localEmbedding i k := by
  let : IsTopologicalGroup D.RestrictedLocalCovers :=
    RestrictedProduct.isTopologicalGroup_of_eventually_open D.liftedLevel hOpen
  have hq := D.coverMap_isOpenQuotientMap hOpen
  let s (b : D.RestrictedLocalCovers) : D.RestrictedLocalCovers :=
    RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (b i)
  have hs : Continuous s :=
    (D.continuous_mulSingleMonoidHom i).comp (RestrictedProduct.continuous_eval i)
  let B : Set D.RestrictedLocalCovers :=
    (fun b => D.coverMap (b * (s b)⁻¹)) ⁻¹' N ∩ (fun b => b i) ⁻¹' Ni
  have hB : B ∈ 𝓝 (1 : D.RestrictedLocalCovers) := by
    refine Filter.inter_mem ?_ ?_
    · have hc : Continuous (fun b => D.coverMap (b * (s b)⁻¹)) :=
        hq.continuous.comp (continuous_id.mul hs.inv)
      refine hc.continuousAt.preimage_mem_nhds ?_
      simpa [s] using hN
    · exact (RestrictedProduct.continuous_eval i).continuousAt.preimage_mem_nhds
        (by simpa using hNi)
  have hB' : D.coverMap '' B ∈ 𝓝 (1 : D.cocycle.Extension) := by
    simpa only [map_one] using hq.isOpenMap.image_mem_nhds hB
  filter_upwards [hB'] with w hw
  obtain ⟨b, ⟨hbN, hbi⟩, rfl⟩ := hw
  exact ⟨_, D.coverMap_mul_inv_mulSingle_mem_localCommutant b i, hbN, b i, hbi,
    D.coverMap_eq_mul_localEmbedding b i⟩

variable {i : ι} {F : D.cocycle.Extension → ℂ} {x₀ : (D.localCocycle i).Extension}
  {S : (D.localCocycle i).Extension → ℂ}

include hOpen in
/-- When `F` and `S` are centrally compatible, `placeSection i F x₀ S` is continuous if `F` is
continuous and `S` is locally constant at every point. -/
theorem continuous_placeSection (hFS : D.IsCentrallyCompatible i F S) (hF : Continuous F)
    (hS : ∀ k, ∀ᶠ w in 𝓝 (1 : (D.localCocycle i).Extension), S (k * w) = S k) :
    Continuous (D.placeSection i F x₀ S) := by
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, ← map_mul_left_nhds_one, tendsto_map'_iff]
  set y₀ := D.splitCommutant i g
  set k₀ := D.splitLocal i g
  have hval : D.placeSection i F x₀ S g = F (y₀ * D.localEmbedding i x₀) * S k₀ := rfl
  intro V hV
  rw [Filter.mem_map]
  have hcont : Continuous (fun u => F (y₀ * D.localEmbedding i x₀ * u) * S k₀) :=
    (hF.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hN : (fun u => F (y₀ * D.localEmbedding i x₀ * u) * S k₀) ⁻¹' V ∈
      𝓝 (1 : D.cocycle.Extension) := by
    have hV' : V ∈ 𝓝 (F (y₀ * D.localEmbedding i x₀) * S k₀) := hval ▸ hV
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa only [mul_one] using hV'
  filter_upwards [D.eventually_exists_mul_localEmbedding hOpen i hN (hS k₀)] with w hw
  obtain ⟨y, hyC, hyN, k, hk, rfl⟩ := hw
  have hc₀ := D.splitCommutant_mem i g
  change (D.placeSection i F x₀ S ∘ (g * ·)) (y * D.localEmbedding i k) ∈ V
  simp only [comp_apply]
  rw [← D.splitCommutant_mul_splitLocal i g, mul_assoc, ← mul_assoc (D.localEmbedding i k₀),
    D.mem_localCommutant.mp hyC k₀, mul_assoc, ← map_mul, ← mul_assoc,
    D.placeSection_mul_localEmbedding_eq hFS (mul_mem hc₀ hyC), hk, mul_assoc,
    ← D.mem_localCommutant.mp hyC x₀, ← mul_assoc]
  exact hyN

include hOpen in
/-- When `F` and `S` are centrally compatible, invariance of `F` under right translation by the
small elements of the kernel of a homomorphism `π` that kills the image of the local cover passes
to `placeSection i F x₀ S` if `S` is right invariant under one neighbourhood of `1`, uniformly in
the point. -/
theorem placeSection_eventually_mul_eq (hFS : D.IsCentrallyCompatible i F S) {Q : Type*} [Group Q]
    (π : D.cocycle.Extension →* Q) (hπ : ∀ k, π (D.localEmbedding i k) = 1)
    (hF : ∀ᶠ u in 𝓝 (1 : D.cocycle.Extension), π u = 1 → ∀ e, F (e * u) = F e)
    (hS : ∀ᶠ w in 𝓝 (1 : (D.localCocycle i).Extension), ∀ k, S (k * w) = S k) :
    ∀ᶠ u in 𝓝 (1 : D.cocycle.Extension), π u = 1 →
      ∀ e, D.placeSection i F x₀ S (e * u) = D.placeSection i F x₀ S e := by
  filter_upwards [D.eventually_exists_mul_localEmbedding hOpen i hF hS] with u hu hπu e
  obtain ⟨y, hyC, hyF, k, hk, rfl⟩ := hu
  have hπy : π y = 1 := by simpa only [map_mul, hπ, mul_one] using hπu
  have hc₀ := D.splitCommutant_mem i e
  conv_lhs => rw [← D.splitCommutant_mul_splitLocal i e]
  rw [mul_assoc, ← mul_assoc (D.localEmbedding i _), D.mem_localCommutant.mp hyC, mul_assoc,
    ← map_mul, ← mul_assoc, D.placeSection_mul_localEmbedding_eq hFS (mul_mem hc₀ hyC), hk,
    mul_assoc, ← D.mem_localCommutant.mp hyC x₀, ← mul_assoc, hyF hπy]
  rfl

end Topology

section Archimedean

open Langlands.Global Langlands.Covering.GenuineAutomorphic

variable [Nonempty ι] [∀ i, TopologicalSpace (D.localCocycle i).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {L : Type*} [Field L] [NumberField L] {r : ℕ} (p : D.cocycle.Extension →* AdelicGL L r)
  {i : ι} {F : D.cocycle.Extension → ℂ} {x₀ : (D.localCocycle i).Extension}
  {S : (D.localCocycle i).Extension → ℂ}

/-- When `F` and `S` are centrally compatible, archimedean smoothness passes from `F` to
`placeSection i F x₀ S` if the elements over archimedean matrices commute with the image of the
local cover. -/
theorem isArchimedeanSmooth_placeSection (hFS : D.IsCentrallyCompatible i F S)
    (hp : ∀ w x, p w = AdelicGL.ofInfinite L r x → w ∈ D.localCommutant i)
    (hF : IsArchimedeanSmooth p F) : IsArchimedeanSmooth p (D.placeSection i F x₀ S) := by
  intro e
  obtain ⟨h, hh⟩ := hF (D.splitCommutant i e * D.localEmbedding i x₀)
  refine ⟨S (D.splitLocal i e) • h, ?_⟩
  have hc₀ := D.splitCommutant_mem i e
  filter_upwards [hh] with w hw x hx
  have hwC := hp w x hx
  conv_lhs => rw [← D.splitCommutant_mul_splitLocal i e]
  rw [mul_assoc, D.mem_localCommutant.mp hwC, ← mul_assoc,
    D.placeSection_mul_localEmbedding_eq hFS (mul_mem hc₀ hwC), mul_assoc,
    ← D.mem_localCommutant.mp hwC x₀, ← mul_assoc, hw x hx]
  change _ = S (D.splitLocal i e) * h.val x
  ring

end Archimedean

end RestrictedProductCocycleData

end Langlands.KazhdanPatterson
