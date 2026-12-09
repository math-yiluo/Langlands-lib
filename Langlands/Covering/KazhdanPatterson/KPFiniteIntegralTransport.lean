import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison

/-! # Transport of the tame finite-place integral splitting -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits det_diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)
open IsDedekindDomain KTheory NumberField ValuativeRel
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u v

section Uniqueness

variable {F : Type u} [Field F] {r : ℕ} (O : Subring F)

/-- Over a local subring, a subgroup of the special linear group containing the integral
transvections contains the whole integral special linear group. -/
private theorem integralSpecialLinear_le_of_transvections [IsLocalRing O]
    (L : Subgroup (SpecialLinearGroup (Fin (r + 1)) F))
    (hL : ∀ (i j : Fin (r + 1)) (hij : i ≠ j) (a : O), transvection hij (a : F) ∈ L) :
    integralSpecialLinear (r + 1) O ≤ L := by
  classical
  intro g hg
  obtain ⟨G, hG⟩ := exists_integralUnitsMap_eq O (show toGL g ∈ _ from hg)
  obtain ⟨x, hx, d, hxd⟩ := exists_mem_elementarySubgroup_mul_diagUnit G
  have hE : (elementarySubgroup (r + 1) O).map (integralUnitsMap O) ≤ L.map toGL := by
    rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, a, rfl⟩
    refine ⟨transvection hij (a : F), hL i j hij a, ?_⟩
    rw [integralUnitsMap_transvectionUnit]
    exact Units.ext rfl
  obtain ⟨y, hy, hyx⟩ := hE ⟨x, hx, rfl⟩
  let t : Fin (r + 1) → Fˣ := fun i => Units.map O.subtype.toMonoidHom (d i)
  have hdiag : toGL (y⁻¹ * g) = diagonalUnits t := by
    rw [map_mul, map_inv, ← hG, hxd, map_mul, integralUnitsMap_diagUnit, ← hyx,
      inv_mul_cancel_left]
  have hprod : ∏ i, t i = 1 := by
    rw [← det_diagonalUnits, ← hdiag]
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact (y⁻¹ * g).property
  let t₀ : detOneDiagonal r Fˣ := ⟨t, (mem_detOneDiagonal t).mpr hprod⟩
  have ht (i : Fin (r + 1)) : t i ∈ O.toSubmonoid.units :=
    ⟨(d i : O).property, ((d i)⁻¹ : Oˣ).val.property⟩
  have hprefix (j : Fin (r + 2)) : Fin.partialProd t j ∈ O.toSubmonoid.units := by
    refine Fin.inductionOn j ?_ (fun i hi => ?_)
    · rw [Fin.partialProd_zero]
      exact Subgroup.one_mem _
    · rw [Fin.partialProd_succ]
      exact Subgroup.mul_mem _ hi (ht i)
  have hweyl {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (ha : a ∈ O.toSubmonoid.units) :
      rootWeylMatrix i j hij a ∈ L :=
    L.mul_mem (hL i j hij ⟨a, ha.1⟩)
      (L.mul_mem (hL j i hij.symm ⟨-(↑a⁻¹ : F), O.neg_mem ha.2⟩)
        (hL i j hij ⟨a, ha.1⟩))
  let z := simpleCorootCoordinates r Fˣ t₀
  have hcoroot (i : Fin r) :
      slDiagonalMatrix r F ((simpleCorootCoordinates r Fˣ).symm (Pi.mulSingle i (z i))) ∈ L := by
    have hij := (Fin.castSucc_lt_succ (i := i)).ne
    have heq :
        slDiagonalMatrix r F ((simpleCorootCoordinates r Fˣ).symm (Pi.mulSingle i (z i))) =
        rootWeylMatrix i.castSucc i.succ hij (z i) * rootWeylMatrix i.castSucc i.succ hij (-1) := by
      apply Matrix.SpecialLinearGroup.toGL_injective
      rw [toGL_rootWeylMatrix_mul_negOne]
      let a := (simpleCorootCoordinates r Fˣ).symm (Pi.mulSingle i (z i))
      rw [show toGL (slDiagonalMatrix r F a) = diagonalUnits a.val from Units.ext rfl]
      congr 1
      rw [show a.val = Pi.mulSingle i.castSucc (z i) * Pi.mulSingle i.succ (z i)⁻¹
        from simpleCorootCoordinates_symm_mulSingle i (z i)]
      funext j
      by_cases h₁ : j = i.castSucc
      · subst j
        simp [hij]
      · by_cases h₂ : j = i.succ
        · subst j
          simp [hij.symm]
        · simp [h₁, h₂]
    rw [heq]
    exact L.mul_mem (hweyl hij (z i) (hprefix i.castSucc.succ))
      (hweyl hij (-1) ⟨by simp, by simp⟩)
  have hd : slDiagonalMatrix r F t₀ ∈ L := by
    change t₀ ∈ L.comap (slDiagonalMatrix r F)
    rw [← (simpleCorootCoordinates r Fˣ).symm_apply_apply t₀,
      simpleCorootCoordinates_symm_eq_prod]
    exact Subgroup.prod_mem _ (fun i _ => hcoroot i)
  have hgy : g = y * slDiagonalMatrix r F t₀ := by
    have h : y⁻¹ * g = slDiagonalMatrix r F t₀ :=
      Matrix.SpecialLinearGroup.toGL_injective (hdiag.trans (Units.ext rfl))
    rw [← h, mul_inv_cancel_left]
  rw [hgy]
  exact L.mul_mem hy hd

/-- Two lifts of the same homomorphism on the integral special linear group agree if the
central kernel is killed by a degree that is invertible in the local subring. -/
theorem eq_of_integralSpecialLinear_splittings [IsLocalRing O] {W H : Type*} [Group W] [Group H]
    (q : W →* H) (p : SpecialLinearGroup (Fin (r + 1)) F →* H) (n : ℕ) (hn : IsUnit (n : O))
    (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1)
    {s t : integralSpecialLinear (r + 1) O →* W}
    (hs : ∀ g, q (s g) = p g.val) (ht : ∀ g, q (t g) = p g.val) : s = t := by
  let S := integralSpecialLinear (r + 1) O
  let L : Subgroup (SpecialLinearGroup (Fin (r + 1)) F) := (s.eqLocus t).map S.subtype
  have hL (i j : Fin (r + 1)) (hij : i ≠ j) (a : O) : transvection hij (a : F) ∈ L := by
    let b : O := ↑hn.unit⁻¹ * a
    let g : S := ⟨transvection hij (b : F), transvection_mem_integralSpecialLinear O hij _ b.property⟩
    have hp (x : F) (e : ℕ) : (transvection hij x) ^ e = transvection hij ((e : F) * x) := by
      induction e with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, ← Matrix.SpecialLinearGroup.transvection_add, Nat.cast_succ, add_mul,
          one_mul]
    have hab : (n : F) * (b : F) = a := by
      have hb : (n : O) * b = a := by
        calc
          (n : O) * b = (hn.unit : O) * b :=
            congrArg (fun d : O => d * b) hn.unit_spec.symm
          _ = a := by
            change (hn.unit : O) * (↑hn.unit⁻¹ * a) = a
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      change (n : F) * O.subtype b = O.subtype a
      rw [← map_natCast O.subtype n, ← map_mul, hb]
    refine ⟨g ^ n, ?_, ?_⟩
    · change s (g ^ n) = t (g ^ n)
      rw [map_pow, map_pow]
      exact pow_eq_of_map_eq_of_central_kernel n q hc hk ((hs g).trans (ht g).symm)
    · change (transvection hij (b : F)) ^ n = _
      rw [hp, hab]
  have h := integralSpecialLinear_le_of_transvections O L hL
  apply MonoidHom.ext
  intro g
  obtain ⟨x, hx, hxg⟩ := h g.property
  have hEq : x = g := Subtype.ext hxg
  exact hEq ▸ hx

private theorem eq_of_integralLinear_splittings_of_diagonal [IsLocalRing O] {W : Type v} [Group W]
    (q : W →* GeneralLinear (r + 1) F) (n : ℕ) (hn : IsUnit (n : O))
    (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1)
    {s t : GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O →* W}
    (hs : ∀ g, q (s g) = g.val) (ht : ∀ g, q (t g) = g.val)
    (hdiag : ∀ (g : GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O),
      (∃ d : Fin (r + 1) → Fˣ, g.val = diagonalUnits d) → s g = t g) : s = t := by
  let K := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O
  let incl : integralSpecialLinear (r + 1) O →* K :=
    (toGL.comp (integralSpecialLinear (r + 1) O).subtype).codRestrict K fun g => g.property
  have hsl : s.comp incl = t.comp incl :=
    eq_of_integralSpecialLinear_splittings O q toGL n hn hc hk
      (fun g => hs (incl g)) (fun g => ht (incl g))
  let ι : GL (Fin (r + 1)) O →* K := (integralUnitsMap O).codRestrict K (integralUnitsMap_mem O)
  have htop : (s.eqLocus t).comap ι = ⊤ := by
    apply Geometry.Building.GeneralLinearParahoric.eq_top_of_diagUnit_transvectionUnit_mem
    · intro d
      exact hdiag _ ⟨_, integralUnitsMap_diagUnit O d⟩
    · intro i j hij a
      let g : integralSpecialLinear (r + 1) O :=
        ⟨transvection hij (a : F), transvection_mem_integralSpecialLinear O hij _ a.property⟩
      have hg : incl g = ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij a) := by
        apply Subtype.ext
        change toGL (transvection hij (a : F)) = _
        rw [show (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij a)).val =
          GeneralLinear.transvectionUnit i j hij (a : F) from integralUnitsMap_transvectionUnit O hij a]
        exact Units.ext rfl
      have h := DFunLike.congr_fun hsl g
      change s (incl g) = t (incl g) at h
      change s (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij a)) =
        t (ι (Geometry.Building.GeneralLinearParahoric.transvectionUnit hij a))
      rwa [← hg]
  apply MonoidHom.ext
  intro g
  obtain ⟨G, hG⟩ := exists_integralUnitsMap_eq O g.property
  have hmem : G ∈ (s.eqLocus t).comap ι := htop ▸ Subgroup.mem_top G
  have heq : ι G = g := Subtype.ext hG
  exact heq ▸ hmem

end Uniqueness

section LevelCochain

variable {F A B : Type u} [Field F] [CommGroup A] [CommGroup B] {r : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (φ : A ≃* B) (H' : Fˣ →* Fˣ →* B)
  (hH : ∀ a b, H' a b = φ (H a b)) (n : ℕ) (hn : (n : F) ≠ 0) (hB : ∀ b : B, b ^ n = 1)

private theorem kpSteinbergLevelCoverEquiv_sectionMap_left (g : GeneralLinear r F)
    (hg : determinantEmbedding g ∈ J) :
    ((steinbergKPCocycle_equiv hc (φ.toMonoidHom.comp ρ) n hn hB H' c)
      ((kpSteinbergLevelCoverEquiv hc ρ s H c φ H' hH n hn hB) (sectionMap _ g))).left =
      φ (s ⟨determinantEmbedding g, hg⟩).left := by
  rw [kpSteinbergLevelCoverEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  change φ 1 * φ ((steinbergPushoutCocycle hc ρ).levelCochain s (determinantEmbedding g)) = _
  rw [map_one, one_mul]
  exact congrArg φ ((steinbergPushoutCocycle hc ρ).levelCochain_of_mem s ⟨_, hg⟩)

end LevelCochain

section LocalNormalization

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hc : (typeASteinbergProjection (m + 1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (m + 1) F))
  (ψ : (typeASteinbergProjection (m + 1) F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option hygiene false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

set_option hygiene false in
local notation "σ₁" => steinbergPushoutCocycle hc ψ

set_option hygiene false in
local notation "σ₂" => steinbergKPCocycle hc ψ n hn hA H c

set_option hygiene false in
local notation "K₁" => GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪

set_option hygiene false in
local notation "E₁" => steinbergKPCocycle_equiv hc ψ n hn hA H c

include hψ in
private theorem exists_normalizedData_of_integralSplittings
    (hunit : IsUnit (n : 𝒪))
    (hHu : ∀ a ∈ (𝒪).toSubmonoid.units, ∀ b ∈ (𝒪).toSubmonoid.units, H a b = 1)
    (hP : ∀ a ∈ (𝒪).toSubmonoid.units, (a : F) - 1 ∈ principalLevelIdeal F 1 →
      a ∈ (powMonoidHom (α := Fˣ) n).range) (hr : 2 ≤ m + 1)
    (sP : integralSpecialLinear (m + 1 + 1) 𝒪 →* (σ₁).Extension)
    (hsP : ∀ x, projection σ₁ (sP x) = x.val)
    (a : K₁ →* (σ₂).Extension) (ha : ∀ k, projection σ₂ (a k) = k.val)
    (ha_left : ∀ k : K₁, (E₁ (a k)).left =
      (sP ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral 𝒪 k.property⟩).left) :
    ∃ (D : LocalSplitData (projection σ₂)) (hD : IsKPNormalizedIntegralSplitData σ₂ D hn),
      ∀ k : D.base, D.lift k = a ⟨k.val, hD.1.le k.property⟩ := by
  obtain ⟨D, hD₁⟩ := exists_isKPNormalizedIntegralSplitData_of_two_le hn H c hc ψ hψ hA hHu hP hr
  have hq : Function.Surjective (projection σ₁) := projection_surjective σ₁
  have hc' := (σ₁).ker_projection_le_center
  have hk' := (σ₁).ker_projection_pow n hA
  have hT : HasTrivialCorootDefectsOn n hq hn hc' hk' (tameIwahoriLevel F).V := by
    intro i j hij x hx y hy
    have hxy : H⁻¹ x y = 1 := by rw [MonoidHom.inv_apply, MonoidHom.inv_apply, hHu x hx y hy, inv_one]
    exact steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol hc ψ n hn hA H⁻¹ hψ hij hxy
  have hD : ∀ (k : Fin (m + 1)), ∀ x ∈ (tameIwahoriLevel F).V,
      (x : F) - 1 ∈ (tameIwahoriLevel F).𝔞 → ∀ y : Fˣ,
      rootCorootPowerDefect n hq hn hc' hk' (Fin.castSucc_lt_succ (i := k)).ne x y = 1 :=
    fun _ _ hx hx₁ y => steinbergPushout_rootCorootPowerDefect_eq_one
      hc ψ n hn hA H⁻¹ hψ _ (hP _ hx hx₁) y
  have hcanon : sP = tameIntegralSection n hq hn hc' hk' hT hD hr :=
    eq_of_integralSpecialLinear_splittings 𝒪 (projection σ₁) (MonoidHom.id _) n hunit hc' hk'
      hsP (tameIntegralSection_projects n hq hn hc' hk' hT hD hr)
  let b : K₁ →* (σ₂).Extension := D.lift.comp (Subgroup.inclusion hD₁.1.ge)
  have hb (k : K₁) : projection σ₂ (b k) = k.val := D.projects (Subgroup.inclusion hD₁.1.ge k)
  have hdiag (k : K₁) (hk : ∃ d : Fin (m + 1) → Fˣ, k.val = diagonalUnits d) : a k = b k := by
    rw [show b k = sectionMap σ₂ k.val from hD₁.2.1 (Subgroup.inclusion hD₁.1.ge k) hk]
    let g : integralSpecialLinear (m + 1 + 1) 𝒪 :=
      ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral 𝒪 k.property⟩
    have hmono : IsSpecialLinearMonomial g.val := by
      obtain ⟨d, hd⟩ := hk
      change IsSpecialLinearMonomial (determinantEmbedding k.val)
      rw [hd, diagonalUnits_eq_monomialRepresentative]
      exact isSpecialLinearMonomial_determinantEmbedding 1 d
    apply (E₁).injective
    apply NormalizedTwoCocycle.Extension.ext
    · rw [ha_left, steinbergKPCocycle_equiv_left, NormalizedTwoCocycle.Extension.sectionMap_left,
        one_mul, NormalizedTwoCocycle.Extension.sectionMap_right]
      exact congrArg NormalizedTwoCocycle.Extension.left
        ((DFunLike.congr_fun hcanon g).trans
          (tameIntegralSection_eq_sectionMap n hq hn hc' hk' hT hD hr g hmono))
    · exact ha k
  have hab := eq_of_integralLinear_splittings_of_diagonal 𝒪 (projection σ₂) n hunit
    (σ₂).ker_projection_le_center ((σ₂).ker_projection_pow n hA) ha hb hdiag
  exact ⟨D, hD₁, fun k => (DFunLike.congr_fun hab (⟨k.val, hD₁.1.le k.property⟩ : K₁)).symm⟩

end LocalNormalization

section LevelTransport

variable {F A : Type u} [Field F] [CommGroup A] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ} (hn : (n : F) ≠ 0) (c : ℤ)
  (hc : (typeASteinbergProjection (m + 1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (m + 1) F))
  (ρ : (typeASteinbergProjection (m + 1) F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) F)}
  (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
  (H₀ : Fˣ →* Fˣ →* A) (φ : A ≃* rootsOfUnity n F)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : ∀ a b, H a b = φ (H₀ a b)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option hygiene false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

set_option hygiene false in
local notation "K₁" => GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪

set_option hygiene false in
local notation "σ₀" => kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s) H₀ c

set_option hygiene false in
local notation "ψ₀" => φ.toMonoidHom.comp ρ

set_option hygiene false in
local notation "σ₁" => steinbergPushoutCocycle hc ψ₀

set_option hygiene false in
local notation "σ₂" => steinbergKPCocycle hc ψ₀ n hn hA H c

private theorem exists_normalizedData_of_levelNormalizedCocycle
    (hs : ∀ x : J, (s x).right = x.val)
    (hJ : integralSpecialLinear (m + 1 + 1) 𝒪 ≤ J)
    (htriv : ∀ g h : K₁, σ₀ (g.val, h.val) = 1)
    (hψ : ∀ α x y, ψ₀ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hunit : IsUnit (n : 𝒪))
    (hHu : ∀ a ∈ (𝒪).toSubmonoid.units, ∀ b ∈ (𝒪).toSubmonoid.units, H a b = 1)
    (hP : ∀ a ∈ (𝒪).toSubmonoid.units, (a : F) - 1 ∈ principalLevelIdeal F 1 →
      a ∈ (powMonoidHom (α := Fˣ) n).range) (hr : 2 ≤ m + 1) :
    ∃ D : LocalSplitData (projection σ₂), IsKPNormalizedIntegralSplitData σ₂ D hn ∧
      ∀ k : D.base, D.lift k =
        kpSteinbergLevelCoverEquiv hc ρ s H₀ c φ H hH n hn hA (sectionMap σ₀ k.val) := by
  let M : NormalizedTwoCocycle.MapData (steinbergPushoutCocycle hc ρ) (σ₁) φ.toMonoidHom
      (MonoidHom.id (SpecialLinearGroup (Fin (m + 1 + 1)) F)) :=
    { cochain := fun _ => 1
      equivariant := fun _ _ => rfl
      compatible := fun _ _ => by
        change _ * 1 = 1 * 1 * _
        rw [mul_one, mul_one, one_mul]
        rfl }
  let sP : integralSpecialLinear (m + 1 + 1) 𝒪 →* (σ₁).Extension :=
    M.toMonoidHom.comp (s.comp (Subgroup.inclusion hJ))
  have hsP (x : integralSpecialLinear (m + 1 + 1) 𝒪) : projection σ₁ (sP x) = x.val :=
    hs (Subgroup.inclusion hJ x)
  let b : K₁ →* (σ₀).Extension :=
    { toFun := fun k => sectionMap σ₀ k.val
      map_one' := rfl
      map_mul' := fun g h => by
        change sectionMap σ₀ (g.val * h.val) = sectionMap σ₀ g.val * sectionMap σ₀ h.val
        rw [NormalizedTwoCocycle.Extension.sectionMap_mul, htriv, map_one, one_mul] }
  let e := kpSteinbergLevelCoverEquiv hc ρ s H₀ c φ H hH n hn hA
  let a : K₁ →* (σ₂).Extension := e.toMonoidHom.comp b
  have ha (k : K₁) : projection σ₂ (a k) = k.val :=
    kpSteinbergLevelCoverEquiv_right hc ρ s H₀ c φ H hH n hn hA (sectionMap σ₀ k.val)
  have ha_left (k : K₁) : ((steinbergKPCocycle_equiv hc ψ₀ n hn hA H c) (a k)).left =
      (sP ⟨determinantEmbedding k.val, determinantEmbedding_mem_integral 𝒪 k.property⟩).left := by
    have hg : determinantEmbedding k.val ∈ J :=
      hJ (determinantEmbedding_mem_integral 𝒪 k.property)
    change ((steinbergKPCocycle_equiv hc ψ₀ n hn hA H c) (e (sectionMap σ₀ k.val))).left =
      φ (s ⟨determinantEmbedding k.val, hg⟩).left * 1
    rw [mul_one, kpSteinbergLevelCoverEquiv_sectionMap_left hc ρ s H₀ c φ H hH n hn hA _ hg]
  obtain ⟨D, hD, hLift⟩ := exists_normalizedData_of_integralSplittings
    hn H c hc ψ₀ hψ hA hunit hHu hP hr sP hsP a ha ha_left
  exact ⟨D, hD, hLift⟩

end LevelTransport

section FinitePlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
  {m : ℕ} (c : ℤ)
  (hc : ∀ i : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K i)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K i)))
  (ρ : ∀ i : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K i)).ker →* rootsOfUnity n K)
  {J : ∀ i : KTheory.NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K i))}
  (hJ : ∀ i ∈ kpNumberFieldTamePlaces (K := K) n,
    J i = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings i))
  (s : ∀ i : KTheory.NumberFieldPlace K, J i →* (steinbergPushoutCocycle (hc i) (ρ i)).Extension)
  (hs : ∀ i (x : J i), (s i x).right = x.val)

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "𝒪" => (ValuativeRel.valuation Fv).integer

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "e" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

private theorem kpNumberFieldIntegralRings_eq_integer :
    kpNumberFieldIntegralRings (K := K) (.inl v) = 𝒪 := by
  have hnorm (y : Fv) : y ∈ 𝒪 ↔ ‖y‖ ≤ 1 := by
    change valuation Fv y ≤ 1 ↔ ‖y‖ ≤ 1
    rw [← (valuation Fv).map_one, ← Valuation.vle_iff_le (valuation Fv),
      finitePlaceCompletion_vle_iff v, norm_one]
  apply SetLike.ext
  intro x
  exact (mem_kpNumberFieldIntegralRings_iff_norm v x).trans (hnorm x).symm

omit [NeZero n] in
private theorem isUnit_degree_of_kpTamePlace
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) : IsUnit (n : 𝒪) := by
  have hnorm : ‖(n : Fv)‖ = 1 := by
    rw [← map_natCast (algebraMap K Fv) n, norm_algebraMap_finitePlaceCompletion]
    exact hv
  have hval : valuation Fv (n : Fv) = 1 := by
    rw [← (valuation Fv).map_one]
    apply le_antisymm <;>
      rw [← Valuation.vle_iff_le (valuation Fv), finitePlaceCompletion_vle_iff v, hnorm, norm_one]
  exact (Valuation.integer.integers (valuation Fv)).isUnit_of_one' hval

omit [NeZero n] in
private theorem degree_ne_zero_residue_of_kpTamePlace
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) : (n : 𝓀[Fv]) ≠ 0 := by
  have h := (isUnit_degree_of_kpTamePlace v hv).map (IsLocalRing.residue 𝒪)
  rw [map_natCast] at h
  exact h.ne_zero

private theorem trivialOn_kpNumberField_integralSubgroup
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (g h : GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪) :
    (D₀).localCocycle (.inl v) (g.val, h.val) = 1 := by
  have hlevel : adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces n) (m + 1) (.inl v) =
      GeneralLinearGroup.integralSubgroup (Fin (m + 1)) 𝒪 := by
    simp only [adelicTameLinearLevel, hv, ite_true]
    exact congrArg (fun O : Subring Fv => GeneralLinearGroup.integralSubgroup (Fin (m + 1)) O)
      (kpNumberFieldIntegralRings_eq_integer v)
  exact (D₀).trivialOn (.inl v) (Subgroup.inclusion hlevel.ge g) (Subgroup.inclusion hlevel.ge h)

private theorem kpFinitePlaceHilbertPairing_eq_one_on_units
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {a b : Fvˣ} (ha : a ∈ (𝒪).toSubmonoid.units) (hb : b ∈ (𝒪).toSubmonoid.units) :
    WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v a b = 1 := by
  let ζ := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  exact pairing_eq_one_of_mem_units (F := Fv) (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    ζ (Or.inr rfl) (degree_ne_zero_residue_of_kpTamePlace v hv) ha hb

set_option maxHeartbeats 350000 in
/-- At a tame finite place in matrix size at least two, the local coordinate section of the
adelic cover on the integral level transports to the normalized local integral splitting. -/
theorem exists_kpFinitePlaceNormalizedIntegralSplitData
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hr : 2 ≤ m + 1)
    (hcoeff : ∀ i : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (m + 1 + 1))
      (a b : (placeCompletion K i)ˣ), ρ i (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ i a b)⁻¹) :
    ∃ Dv : LocalSplitData (projection σv),
      IsKPNormalizedIntegralSplitData σv Dv (kpFinitePlace_natCast_ne_zero v) ∧
      ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val) := by
  have htame := degree_ne_zero_residue_of_kpTamePlace v hv
  have hP : ∀ a ∈ (𝒪).toSubmonoid.units, (a : Fv) - 1 ∈ principalLevelIdeal Fv 1 →
      a ∈ (powMonoidHom (α := Fvˣ) n).range :=
    fun _ ha ha₁ => mem_powers_of_principalLevel_one (F := Fv) htame ha ha₁
  have hSL : J (.inl v) = integralSpecialLinear (m + 1 + 1) 𝒪 :=
    (hJ (.inl v) hv).trans (congrArg (fun O : Subring Fv => integralSpecialLinear (m + 1 + 1) O)
      (kpNumberFieldIntegralRings_eq_integer v))
  have hTransport := exists_normalizedData_of_levelNormalizedCocycle
    (F := Fv) (m := m) (n := n) (J := J (.inl v))
    (kpFinitePlace_natCast_ne_zero v) c (hc (.inl v)) (ρ (.inl v)) (s (.inl v))
    (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)) (kpFinitePlaceCoefficientEquiv hζ v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    (WeilHilbertSymbol.kpNumberFieldPlacePairing_finite hζ v) (kpFinitePlace_rootsOfUnity_pow v)
    (hs (.inl v)) hSL.ge (trivialOn_kpNumberField_integralSubgroup hζ v c hc ρ hJ s hs hv)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (isUnit_degree_of_kpTamePlace v hv)
    (fun _ ha _ hb => kpFinitePlaceHilbertPairing_eq_one_on_units hζ v hv ha hb) hP hr
  exact hTransport

/-- The normalized split data transported from the adelic integral level at a tame
finite place. -/
noncomputable def kpFinitePlaceNormalizedIntegralSplitData
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hr : 2 ≤ m + 1)
    (hcoeff : ∀ i : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (m + 1 + 1))
      (a b : (placeCompletion K i)ˣ), ρ i (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ i a b)⁻¹) :
    LocalSplitData (projection σv) :=
  (exists_kpFinitePlaceNormalizedIntegralSplitData hζ v c hc ρ hJ s hs hv hr hcoeff).choose

theorem kpFinitePlaceNormalizedIntegralSplitData_spec
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hr : 2 ≤ m + 1)
    (hcoeff : ∀ i : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (m + 1 + 1))
      (a b : (placeCompletion K i)ˣ), ρ i (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ i a b)⁻¹) :
    let Dv := kpFinitePlaceNormalizedIntegralSplitData hζ v c hc ρ hJ s hs hv hr hcoeff
    IsKPNormalizedIntegralSplitData σv Dv (kpFinitePlace_natCast_ne_zero v) ∧
      ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val) :=
  (exists_kpFinitePlaceNormalizedIntegralSplitData hζ v c hc ρ hJ s hs hv hr hcoeff).choose_spec

end FinitePlace

end Langlands.KazhdanPatterson
