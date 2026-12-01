import Langlands.Covering.KazhdanPatterson.DeterminantPowerProduct
import Langlands.Covering.KazhdanPatterson.SpecialPair

/-! # The determinant-power special pair of a cover of `GL_r` and of a block Levi

Let `σ` be a central cocycle on `GL_r(F)` with values in a commutative group `A` of exponent
dividing `e`, where `e` is nonzero in `F`, and let `σ` restrict on the diagonal torus to the
Kazhdan–Patterson pairing `torusPairing H c` of a skew-symmetric bimultiplicative `H`. Then the
commutator of a lift of the scalar `a` with a lift of `g` is `H(a, det g)^(r(2c+1)-1)`
(Kaplan–Lapid–Zou (4.3b)), and the full inverse image of the centre is the centralizer of the
full inverse image of the matrices whose determinant is an `e`-th power. If moreover the `e`-th
powers have finite index in `Fˣ` and `H` satisfies one direction of the duality (4.1) of
Kaplan–Lapid–Zou, the two inverse images form a special pair (Kaplan–Lapid–Zou, Lemma 4.3 for
`β = (r)`). The same holds for the block model `blockLeviCocycle` of a standard Levi subgroup,
with the blockwise determinant-power subgroup and the centre of the Levi. -/

namespace Langlands.KazhdanPatterson

open Subgroup
open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uA

section General

variable {G : Type*} [Group G] {A : Type uA} [CommGroup A]

private theorem commutator_central_left (σ : CentralTwoCocycle G A) (x y : σ.Extension)
    (hx : x.right ∈ center G) :
    ⁅x, y⁆ = inl σ (σ.centralCommutatorCharacter ⟨x.right, hx⟩ y.right) :=
  σ.commutator_of_commute x y (Subgroup.mem_center_iff.mp hx y.right).symm

private theorem ker_projection_le_centralizer (σ : CentralTwoCocycle G A) (y : σ.Extension) :
    (projection σ).ker ≤ centralizer {y} := by
  intro k hk
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a, rfl⟩ := hk
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_center_iff.mp (σ.inl_mem_center a) y).symm

/-- An element lies in the centralizer of `y` once its projection lies in the projection of
that centralizer. -/
private theorem mem_centralizer_of_projection (σ : CentralTwoCocycle G A) (x y : σ.Extension)
    (h : projection σ x ∈ (centralizer {y}).map (projection σ)) : x ∈ centralizer {y} := by
  have hx : x ∈ ((centralizer {y}).map (projection σ)).comap (projection σ) := h
  rw [Subgroup.comap_map_eq] at hx
  exact (sup_le le_rfl (ker_projection_le_centralizer σ y)) hx

private theorem range_inl_le_comap (σ : CentralTwoCocycle G A) (K : Subgroup G) :
    (inl σ).range ≤ K.comap (projection σ) := by
  rintro _ ⟨a, rfl⟩
  change projection σ (inl σ a) ∈ K
  rw [NormalizedTwoCocycle.Extension.projection_inl]
  exact K.one_mem

private theorem commutator_mem_range_of_center (σ : CentralTwoCocycle G A) (g n : σ.Extension)
    (hn : n.right ∈ center G) : ⁅g, n⁆ ∈ (inl σ).range := by
  rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker,
    map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hn (projection σ g))

private theorem sup_le_centralizer_inf {E : Type*} [Group E] {H N : Subgroup E}
    (h : N ≤ centralizer (H : Set E)) : N ⊔ H ≤ centralizer ((H ⊓ N : Subgroup E) : Set E) := by
  apply sup_le
  · intro m hm
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    exact Subgroup.mem_centralizer_iff.mp (h hm) z hz.1
  · intro m hm
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    exact (Subgroup.mem_centralizer_iff.mp (h hz.2) m hm).symm

end General

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] (H : Fˣ →* Fˣ →* A) (c : ℤ)

private theorem determinant_scalar_pow {r : ℕ} (a : Fˣ) :
    determinant (scalar a : GeneralLinear r F) = a ^ r := by
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

private theorem hilbert_pow_eq_one {e : ℕ} (hexp : ∀ a : A, a ^ e = 1) (u x : Fˣ) :
    H (u ^ e) x = 1 := by
  rw [map_pow, MonoidHom.pow_apply, hexp]

private theorem hilbert_pow_right_eq_one {e : ℕ} (hexp : ∀ a : A, a ^ e = 1) (x u : Fˣ) :
    H x (u ^ e) = 1 := by
  rw [map_pow, hexp]

section Single

variable {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- For a cocycle with the Kazhdan–Patterson torus law, a skew-symmetric `H` and coefficients of
exponent dividing `e` with `e ≠ 0` in `F`, the commutator character of the scalar `a` is
`g ↦ H(a, det g)^(r(2c+1)-1)`. This is Kaplan–Lapid–Zou (4.3b). -/
theorem scalarCommutatorCharacter_eq
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (a : Fˣ) (g : GeneralLinear r F) :
    σ.centralCommutatorCharacter (scalarToCenter a) g =
      H a (determinant g) ^ ((r : ℤ) * (2 * c + 1) - 1) := by
  let ψ : GeneralLinear r F →* A :=
    ((H a).comp (determinant : GeneralLinear r F →* Fˣ)) ^ ((r : ℤ) * (2 * c + 1) - 1)
  have hψ (g : GeneralLinear r F) : ψ g = H a (determinant g) ^ ((r : ℤ) * (2 * c + 1) - 1) := rfl
  have hz := character_eq_one_of_diagonal (σ.centralCommutatorCharacter (scalarToCenter a) / ψ)
    e he hexp (fun t => by
      rw [MonoidHom.div_apply, div_eq_one, hψ, scalarCommutatorCharacter_diagonal σ H c hσ,
        torusCommutatorPairing_eq H hskew, determinant_diagonalUnits, diagonalDeterminant_apply,
        diagonalDeterminant_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← map_prod, map_pow, MonoidHom.pow_apply, zpow_sub_one, zpow_mul, zpow_natCast,
        div_eq_mul_inv]) g
  exact div_eq_one.mp hz

/-- The full inverse image of the matrices whose determinant is an `e`-th power. -/
def determinantPowerPreimage (e : ℕ) : Subgroup σ.Extension :=
  (determinantPowerSubgroup e r F).comap (projection σ)

/-- The full inverse image of the centre (the scalar matrices). -/
def centerPreimage : Subgroup σ.Extension :=
  (center (GeneralLinear r F)).comap (projection σ)

variable (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include hσ hskew he hexp in
/-- Under the hypotheses of `scalarCommutatorCharacter_eq`, the commutator of a lift of the
scalar `a` with any element `y` is `H(a, det y)^(r(2c+1)-1)`. -/
theorem commutator_scalar_lift (a : Fˣ) (x y : σ.Extension) (hx : x.right = scalar a) :
    ⁅x, y⁆ = inl σ (H a (determinant y.right) ^ ((r : ℤ) * (2 * c + 1) - 1)) := by
  have hc : x.right ∈ center (GeneralLinear r F) := by
    rw [hx]
    exact (scalarToCenter a).property
  rw [commutator_central_left σ x y hc,
    show (⟨x.right, hc⟩ : center (GeneralLinear r F)) = scalarToCenter a from Subtype.ext hx,
    scalarCommutatorCharacter_eq H c σ hσ hskew e he hexp]

include hσ hskew he hexp in
/-- Under the hypotheses of `scalarCommutatorCharacter_eq`, the central preimage centralizes the
determinant-power preimage. -/
theorem centerPreimage_le_centralizer :
    centerPreimage σ ≤ centralizer (determinantPowerPreimage σ e : Set σ.Extension) := by
  intro n hn
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have hn' : n.right ∈ center (GeneralLinear r F) := hn
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hn'
  obtain ⟨a, ha⟩ := hn'
  obtain ⟨u, hu⟩ := (mem_determinantPowerSubgroup e r h.right).mp hh
  have hcomm := commutator_scalar_lift H c σ hσ hskew e he hexp a n h ha.symm
  rw [← hu, hilbert_pow_right_eq_one H hexp, one_zpow, map_one] at hcomm
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

include hσ hskew he hexp in
/-- Kaplan–Lapid–Zou, Lemma 4.3 for `β = (r)`: under the hypotheses of
`scalarCommutatorCharacter_eq`, if the `e`-th powers have finite index in `Fˣ` and every `x` with
`H(x, y) = 1` for all `y` such that `y^r` is an `e`-th power has the form `z^r u^e`, then the
determinant-power preimage and the central preimage form a special pair. -/
theorem isSpecialPair_determinantPowerPreimage
    (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
    (hhil : ∀ x : Fˣ, (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ r) → H x y = 1) →
      ∃ z u : Fˣ, x = z ^ r * u ^ e) :
    IsSpecialPair (inl σ).range (determinantPowerPreimage σ e) (centerPreimage σ) where
  le_left := range_inl_le_comap σ _
  normal := by
    unfold determinantPowerPreimage
    infer_instance
  finiteIndex := by
    unfold determinantPowerPreimage determinantPowerSubgroup
    infer_instance
  le_right := range_inl_le_comap σ _
  commutator_mem g n hn := commutator_mem_range_of_center σ g n hn
  le_centralizer := centerPreimage_le_centralizer H c σ hσ hskew e he hexp
  centralizer_inf := by
    apply le_antisymm _ (sup_le_centralizer_inf
      (centerPreimage_le_centralizer H c σ hσ hskew e he hexp))
    intro x hx
    obtain ⟨ν, w, hνw⟩ := hhil (determinant x.right) fun y ⟨u, hu⟩ => by
      let s := sectionMap σ (scalar y)
      have hs : s ∈ determinantPowerPreimage σ e ⊓ centerPreimage σ :=
        ⟨(mem_determinantPowerSubgroup e r (scalar y)).mpr ⟨u, by
            rw [determinant_scalar_pow, hu]⟩,
          (scalarToCenter y).property⟩
      have hcomm := commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hx s hs)
      rw [commutator_scalar_lift H c σ hσ hskew e he hexp y s x rfl] at hcomm
      have h1 := NormalizedTwoCocycle.Extension.inl_injective σ (hcomm.trans (map_one _).symm)
      have hr : H y (determinant x.right) ^ (r : ℤ) = 1 := by
        rw [zpow_natCast, ← MonoidHom.pow_apply, ← map_pow, ← hu, hilbert_pow_eq_one H hexp]
      rw [zpow_sub_one, zpow_mul, hr, one_zpow, one_mul, inv_eq_one] at h1
      rw [hskew, h1, inv_one]
    let s := sectionMap σ (scalar ν)
    have hsN : s ∈ centerPreimage σ := (scalarToCenter ν).property
    have hsH : s⁻¹ * x ∈ determinantPowerPreimage σ e := by
      refine (mem_determinantPowerSubgroup e r ((scalar ν)⁻¹ * x.right)).mpr ⟨w, ?_⟩
      rw [map_mul, map_inv, determinant_scalar_pow, hνw, inv_mul_cancel_left]
    rw [show x = s * (s⁻¹ * x) by group]
    exact Subgroup.mul_mem_sup hsN hsH

include hσ hskew he hexp in
/-- Kaplan–Lapid–Zou, Lemma 4.3 for `β = (r)`, second part: under the hypotheses of
`scalarCommutatorCharacter_eq`, the central preimage is the centralizer of the determinant-power
preimage. -/
theorem centralizer_determinantPowerPreimage :
    centralizer (determinantPowerPreimage σ e : Set σ.Extension) = centerPreimage σ := by
  apply le_antisymm _ (centerPreimage_le_centralizer H c σ hσ hskew e he hexp)
  intro x hx
  change x.right ∈ center (GeneralLinear r F)
  refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (Matrix.mem_range_scalar_of_commute_transvectionStruct fun t => ?_)
  let u : GeneralLinear r F := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
  have hu : sectionMap σ u ∈ determinantPowerPreimage σ e :=
    (mem_determinantPowerSubgroup e r u).mpr ⟨1, by
      apply Units.ext
      rw [one_pow, Units.val_one]
      exact (Matrix.TransvectionStruct.det t).symm⟩
  have hc := congrArg (fun z : σ.Extension => (z.right : Matrix (Fin r) (Fin r) F))
    (Subgroup.mem_centralizer_iff.mp hx _ hu)
  exact hc

end Single

section Levi

variable {r : ℕ} (B : BlockShape r)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)

/-- The full inverse image in the block model of the blockwise determinant-power subgroup. -/
def blockPowerPreimage (e : ℕ) : Subgroup (blockLeviCocycle B κ H c).Extension :=
  (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
    (projection (blockLeviCocycle B κ H c))

/-- The full inverse image in the block model of the centre of the Levi. -/
def blockCenterPreimage : Subgroup (blockLeviCocycle B κ H c).Extension :=
  (center (B.Levi F)).comap (projection (blockLeviCocycle B κ H c))

private theorem character_eq_prod_mulSingle (χ : B.Levi F →* A) (g : B.Levi F) :
    χ g = ∏ j, χ (Pi.mulSingle j (g j)) := by
  let ψ : B.Levi F →* A := ∏ j, (χ.comp (MonoidHom.mulSingle _ j)).comp (Pi.evalMonoidHom _ j)
  have hψ (g : B.Levi F) : ψ g = ∏ j, χ (Pi.mulSingle j (g j)) := by
    simp only [ψ, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.mulSingle_apply,
      Pi.evalMonoidHom_apply]
  have hext : χ = ψ := by
    refine MonoidHom.pi_ext fun i x => ?_
    rw [hψ, Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_one, map_one]
    · simp
  exact (DFunLike.congr_fun hext g).trans (hψ g)

variable (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    (κ i).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits u) =
      torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include hτ hskew he hexp in
/-- If every block cocycle with its determinant twist has the Kazhdan–Patterson torus law, `H` is
skew-symmetric and the coefficients have exponent dividing `e` with `e ≠ 0` in `F`, the commutator
of lifts of the scalar `a` and of `g` in the same block `i` is `H(a, det g)^(r_i(2c+1)-1)`. -/
theorem blockLevi_commutator_scalar (i : Fin B.length) (a : Fˣ) (g : GeneralLinear (B.size i) F)
    (x y : (blockLeviCocycle B κ H c).Extension)
    (hx : x.right = leviBlockInclusion B i (scalar a)) (hy : y.right = leviBlockInclusion B i g) :
    ⁅x, y⁆ = inl (blockLeviCocycle B κ H c)
      (H a (determinant g) ^ ((B.size i : ℤ) * (2 * c + 1) - 1)) := by
  have hxy : Commute x.right y.right := by
    rw [hx, hy]
    exact Commute.map (Subgroup.mem_center_iff.mp (scalarToCenter a).property g).symm
      (leviBlockInclusion B i)
  rw [CentralTwoCocycle.commutator_of_commute _ x y hxy, hx, hy, blockLeviCocycle_single,
    blockLeviCocycle_single]
  congr 1
  exact scalarCommutatorCharacter_eq H c ((κ i).pointwiseMul (determinantTwist H c)) (hτ i)
    hskew e he hexp a g

private theorem block_scalar_mem_center (i : Fin B.length) (a : Fˣ) :
    leviBlockInclusion B i (scalar a) ∈ center (B.Levi F) := by
  rw [Subgroup.center_pi]
  intro j _
  by_cases hj : j = i
  · subst j
    change (Pi.mulSingle i (scalar a) : B.Levi F) i ∈ _
    rw [Pi.mulSingle_eq_same]
    exact (scalarToCenter a).property
  · change (Pi.mulSingle i (scalar a) : B.Levi F) j ∈ _
    rw [Pi.mulSingle_eq_of_ne hj]
    exact Subgroup.one_mem _

include hτ hskew he hexp in
/-- Under the hypotheses of `blockLevi_commutator_scalar`, the preimage of the centre of the Levi
centralizes the preimage of the blockwise determinant-power subgroup. -/
theorem blockCenterPreimage_le_centralizer :
    blockCenterPreimage H c B κ ≤
      centralizer (blockPowerPreimage H c B κ e : Set (blockLeviCocycle B κ H c).Extension) := by
  intro n hn
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have hn' : n.right ∈ center (B.Levi F) := hn
  rw [Subgroup.center_pi] at hn'
  suffices n ∈ centralizer {h} from (Subgroup.mem_centralizer_singleton_iff.mp this).symm
  apply mem_centralizer_of_projection
  refine Subgroup.pi_mem_of_mulSingle_mem _ fun i => ?_
  refine ⟨sectionMap _ (Pi.mulSingle i (n.right i)), ?_, rfl⟩
  have hni : n.right i ∈ center (GeneralLinear (B.size i) F) := hn' i (Set.mem_univ i)
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hni
  obtain ⟨a, ha⟩ := hni
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, eq_comm,
    ← Subgroup.mem_centralizer_singleton_iff]
  apply mem_centralizer_of_projection
  refine Subgroup.pi_mem_of_mulSingle_mem _ fun j => ?_
  refine ⟨sectionMap _ (Pi.mulSingle j (h.right j)), ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨u, hu⟩ := (mem_determinantPowerSubgroup e _ _).mp (hh j (Set.mem_univ j))
  replace hu : u ^ e = determinant (h.right j) := hu
  by_cases hij : j = i
  · subst j
    have hc := blockLevi_commutator_scalar H c B κ hτ hskew e he hexp i a (h.right i)
      (sectionMap _ (Pi.mulSingle i (n.right i))) (sectionMap _ (Pi.mulSingle i (h.right i)))
      (by rw [NormalizedTwoCocycle.Extension.sectionMap_right, ← ha]; rfl) rfl
    rw [← hu, hilbert_pow_right_eq_one H hexp, one_zpow, map_one] at hc
    exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm
  · exact blockLeviCover_commute_of_pow B κ H c hskew hij (h.right j) (n.right i) _ _ rfl rfl e
      hexp ⟨u, hu⟩

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou, Lemma 4.3: under the hypotheses of `blockLevi_commutator_scalar`, if the
`e`-th powers have finite index in `Fˣ` and, for every block size `r_i`, every `x` with
`H(x, y) = 1` for all `y` such that `y^(r_i)` is an `e`-th power has the form `z^(r_i) u^e`, then
in the block model of the covered Levi the preimage of the blockwise determinant-power subgroup
and the preimage of the centre form a special pair. -/
theorem isSpecialPair_blockPowerPreimage
    (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
    (hhil : ∀ (i : Fin B.length) (x : Fˣ),
      (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ B.size i) → H x y = 1) →
        ∃ z u : Fˣ, x = z ^ B.size i * u ^ e) :
    IsSpecialPair (inl (blockLeviCocycle B κ H c)).range (blockPowerPreimage H c B κ e)
      (blockCenterPreimage H c B κ) where
  le_left := range_inl_le_comap _ _
  normal := by
    have : (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).Normal :=
      ⟨fun n hn g i _ => (determinantPowerSubgroup_normal e (B.size i)).conj_mem _
        (hn i (Set.mem_univ i)) _⟩
    unfold blockPowerPreimage
    infer_instance
  finiteIndex := by
    have hpi : Subgroup.pi Set.univ (fun i => determinantPowerSubgroup e (B.size i) F) =
        ⨅ i, (determinantPowerSubgroup e (B.size i) F).comap (Pi.evalMonoidHom _ i) := by
      ext x
      simp [Subgroup.mem_pi, Subgroup.mem_iInf]
    have : (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).FiniteIndex := by
      rw [hpi]
      exact Subgroup.finiteIndex_iInf fun i => by
        unfold determinantPowerSubgroup
        infer_instance
    unfold blockPowerPreimage
    infer_instance
  le_right := range_inl_le_comap _ _
  commutator_mem g n hn := commutator_mem_range_of_center _ g n hn
  le_centralizer := blockCenterPreimage_le_centralizer H c B κ hτ hskew e he hexp
  centralizer_inf := by
    apply le_antisymm _ (sup_le_centralizer_inf
      (blockCenterPreimage_le_centralizer H c B κ hτ hskew e he hexp))
    intro x hx
    have hdet : ∀ i, ∃ z u : Fˣ, determinant (x.right i) = z ^ B.size i * u ^ e := by
      intro i
      refine hhil i _ fun y ⟨u, hu⟩ => ?_
      let s := sectionMap (blockLeviCocycle B κ H c) (leviBlockInclusion B i (scalar y))
      have hsc := block_scalar_mem_center B i y
      have hs : s ∈ blockPowerPreimage H c B κ e ⊓ blockCenterPreimage H c B κ := by
        refine ⟨fun j _ => ?_, hsc⟩
        by_cases hj : j = i
        · subst j
          refine (mem_determinantPowerSubgroup e _ _).mpr ⟨u, ?_⟩
          change u ^ e = determinant ((Pi.mulSingle i (scalar y) : B.Levi F) i)
          rw [Pi.mulSingle_eq_same, determinant_scalar_pow, hu]
        · change (Pi.mulSingle i (scalar y) : B.Levi F) j ∈ _
          rw [Pi.mulSingle_eq_of_ne hj]
          exact Subgroup.one_mem _
      have hcomm := commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hx s hs)
      rw [commutator_central_left _ s x hsc] at hcomm
      have h1 := NormalizedTwoCocycle.Extension.inl_injective _ (hcomm.trans (map_one _).symm)
      rw [character_eq_prod_mulSingle B, Finset.prod_eq_single i] at h1
      · have hc := blockLevi_commutator_scalar H c B κ hτ hskew e he hexp i y (x.right i) s
          (sectionMap _ (Pi.mulSingle i (x.right i))) rfl rfl
        rw [commutator_central_left _ s _ hsc] at hc
        have h2 : (blockLeviCocycle B κ H c).centralCommutatorCharacter ⟨s.right, hsc⟩
            (Pi.mulSingle i (x.right i)) =
              H y (determinant (x.right i)) ^ ((B.size i : ℤ) * (2 * c + 1) - 1) :=
          NormalizedTwoCocycle.Extension.inl_injective _ hc
        rw [h2] at h1
        have hr : H y (determinant (x.right i)) ^ (B.size i : ℤ) = 1 := by
          rw [zpow_natCast, ← MonoidHom.pow_apply, ← map_pow, ← hu, hilbert_pow_eq_one H hexp]
        rw [zpow_sub_one, zpow_mul, hr, one_zpow, one_mul, inv_eq_one] at h1
        rw [hskew, h1, inv_one]
      · intro j _ hj
        change blockLeviCocycle B κ H c (leviBlockInclusion B i (scalar y),
            leviBlockInclusion B j (x.right j)) /
          blockLeviCocycle B κ H c (leviBlockInclusion B j (x.right j),
            leviBlockInclusion B i (scalar y)) = 1
        rw [blockLeviCocycle_cross_ratio B κ H c hskew (Ne.symm hj), determinant_scalar_pow, ← hu,
          hilbert_pow_eq_one H hexp, one_zpow]
      · simp
    choose ν w hνw using hdet
    let s := sectionMap (blockLeviCocycle B κ H c) (fun i => scalar (ν i))
    have hsN : s ∈ blockCenterPreimage H c B κ := by
      change (fun i => scalar (ν i) : B.Levi F) ∈ center (B.Levi F)
      rw [Subgroup.center_pi]
      exact fun i _ => (scalarToCenter (ν i)).property
    have hsH : s⁻¹ * x ∈ blockPowerPreimage H c B κ e := by
      intro i _
      refine (mem_determinantPowerSubgroup e _ _).mpr ⟨w i, ?_⟩
      change w i ^ e = determinant ((scalar (ν i))⁻¹ * x.right i)
      rw [map_mul, map_inv, determinant_scalar_pow, hνw i, inv_mul_cancel_left]
    rw [show x = s * (s⁻¹ * x) by group]
    exact Subgroup.mul_mem_sup hsN hsH

include hτ hskew he hexp in
/-- Kaplan–Lapid–Zou, Lemma 4.3, second part: under the hypotheses of
`blockLevi_commutator_scalar`, the preimage of the centre of the Levi is the centralizer of the
blockwise determinant-power preimage. -/
theorem centralizer_blockPowerPreimage :
    centralizer (blockPowerPreimage H c B κ e : Set (blockLeviCocycle B κ H c).Extension) =
      blockCenterPreimage H c B κ := by
  apply le_antisymm _ (blockCenterPreimage_le_centralizer H c B κ hτ hskew e he hexp)
  intro x hx
  change x.right ∈ center (B.Levi F)
  rw [Subgroup.center_pi]
  intro i _
  refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (Matrix.mem_range_scalar_of_commute_transvectionStruct fun t => ?_)
  let u : GeneralLinear (B.size i) F := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
  have hu : sectionMap (blockLeviCocycle B κ H c) (leviBlockInclusion B i u) ∈
      blockPowerPreimage H c B κ e := by
    intro j _
    by_cases hj : j = i
    · subst j
      refine (mem_determinantPowerSubgroup e _ _).mpr ⟨1, ?_⟩
      change 1 ^ e = determinant ((Pi.mulSingle i u : B.Levi F) i)
      rw [Pi.mulSingle_eq_same]
      apply Units.ext
      rw [one_pow, Units.val_one]
      exact (Matrix.TransvectionStruct.det t).symm
    · change (Pi.mulSingle i u : B.Levi F) j ∈ _
      rw [Pi.mulSingle_eq_of_ne hj]
      exact Subgroup.one_mem _
  have hc := congrArg (fun z : (blockLeviCocycle B κ H c).Extension =>
      ((z.right i : GeneralLinear (B.size i) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (Subgroup.mem_centralizer_iff.mp hx _ hu)
  have hc' : (u : Matrix (Fin (B.size i)) (Fin (B.size i)) F) *
      (x.right i : Matrix (Fin (B.size i)) (Fin (B.size i)) F) =
      (x.right i : Matrix (Fin (B.size i)) (Fin (B.size i)) F) * u := by
    simpa [leviBlockInclusion] using hc
  exact hc'

end Levi

end Langlands.KazhdanPatterson
