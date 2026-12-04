import Langlands.Global.AdelicSplitCentreLebesgueCoordinates
import Langlands.Global.AdelicSplitComponentCorootCoordinates
import Langlands.Global.ArthurWeylHeightCharacters
import Langlands.Global.AdelicRelativeTruncationSplitOrbit

/-! # The central coordinates of a point of `G(𝔸)` and its height

For a basis `b` of `𝔞_G` and a split component of `G`, the module
`Langlands.Global.AdelicSplitCentreLebesgueCoordinates` attaches to `g ∈ G(𝔸)` its central
coordinates `Y(g) ∈ ℝ^m`: `g = n z(Y(g))` with `n ∈ G(𝔸)¹` and `z(y)` the central point with
coordinates `y`. This module relates them to the height `H_0(g) ∈ 𝔞_0` of Arthur's truncation:
the projection of `H_0(g)` to `𝔞_G` is `∑_r Y(g)_r b_r`
(`levelProjection_height_eq_sum_centralCoordinate`), and `H_0(z(y) g) = ∑_r y_r b_r + H_0(g)`
(`height_centralPoint_mul`). This is the decomposition `H_0 = H_0^G + H_G` used by Lapid 2011,
§2 (p.311), in the coordinates of the Library. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G

/-! ### Rational characters of `G` and the height -/

/-- For a rational character `χ` of `G`, `⟨χ|_T, H_0(g)⟩ = log |χ(g)|`. (This reproduces a
private lemma of `Langlands.Global.ArthurWeylHeightCharacters`.) -/
theorem pair_restrict_height (χ : rationalCharacters G) (g : Points) :
    pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (height hi hK hρ g) =
      characterLog F G g χ := by
  change pair T ((1 : ℝ) ⊗ₜ[ℤ] torusCharacterRestrict i χ) (height hi hK hρ g) = _
  have hrestrict : torusCharacterRestrict (torusToParabolic F i ν ∅)
      (characterRestrict (Standard.parabolicHom i ν ∅) χ) = torusCharacterRestrict i χ := by
    change characterRestrict (torusToParabolic F i ν ∅)
      (characterRestrict (Standard.parabolicHom i ν ∅) χ) = characterRestrict i χ
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, torusToParabolic_comp]
  rw [← hrestrict, Idempotence.height_pair_character hi hK hρ]
  obtain ⟨q, k, hk, hqk⟩ := hK.exists_eq g
  rw [hK.height_eq hk hqk, ← hqk, characterLog_mul,
    characterLog_eq_zero_on_compactSubgroup F G K hK.isCompact hk, add_zero, characterLog_map]
  rfl

include hν in
/-- The restriction to `T` of a rational character of `G` only sees the projection to `𝔞_G`:
`⟨χ|_T, H_G⟩ = ⟨χ|_T, H⟩`. -/
theorem pair_restrict_levelProjection (χ : rationalCharacters G) (H : V T) :
    pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ))
        (ArthurRelative.levelProjection hG hi ν D Δ H) =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) H := by
  have h := congrArg (fun L : RealCharacterDual F (Standard.parabolicScheme i ν Δ) =>
      L (characterRestrict (Standard.parabolicHom i ν Δ) χ))
    (toCharacterDual_levelProjection hG hi hν D (subset_refl Δ) H)
  simp only [toCharacterDual_apply] at h
  have hres : restrictToTorus F i ν Δ
      ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict (Standard.parabolicHom i ν Δ) χ) =
      rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
    change rationalCharacterRestrictReal (torusToParabolic F i ν Δ)
      ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict (Standard.parabolicHom i ν Δ) χ) = _
    rw [rationalCharacterRestrictReal_tmul, rationalCharacterRestrictReal_tmul,
      ← AddMonoidHom.comp_apply, ← characterRestrict_comp, torusToParabolic_comp]
  rw [hres] at h
  exact h

/-! ### Central coordinates -/

section Central

variable {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}
  (ha : IsSplitComponent a) (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
  (hf : CommGroupScheme.groupHom f ≫ i = a)
  {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I : Type} [Fintype I] (e₀ : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

/-- **The height of a central translate.** `H_0(z(y) g) = ∑_r y_r b_r + H_0(g)` for the central
point `z(y)` with coordinates `y`. -/
theorem height_centralPoint_mul (y : Fin m → ℝ) (g : Points) :
    height hi hK hρ (centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y * g) =
      (∑ r, y r • (b r : V T)) + height hi hK hρ g := by
  have hlog := chart_log hG ha hi.isSplitSubtorus.1 f hf b e₀ y
  have hz : centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y =
      map F T.toGrp G i (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f)
        (chart hG ha hi.isSplitSubtorus.1 f hf b e₀ (Multiplicative.ofAdd y)).val) := by
    subst hf
    exact InducedInnerProductIntegrable.map_comp_apply _ _ _
  rw [hz, height_torus_mul hi hK hρ _ g, height_torus_eq hi hK hρ _ hlog]

/-- The central points lie in the split centre of `G(𝔸)`. -/
theorem centralPoint_mem_canonicalSubgroup (y : Fin m → ℝ) :
    centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y ∈
      RestrictionSplitCentre.canonicalSubgroup F G := by
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup ha]
  exact ⟨_, (chart hG ha hi.isSplitSubtorus.1 f hf b e₀ (Multiplicative.ofAdd y)).property, rfl⟩

/-- **The height of a central point.** `H_0(z(y)) = ∑_r y_r b_r`. -/
theorem height_centralPoint (y : Fin m → ℝ) :
    height hi hK hρ (centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y) =
      ∑ r, y r • (b r : V T) := by
  have hlog := chart_log hG ha hi.isSplitSubtorus.1 f hf b e₀ y
  have hz : centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y =
      map F T.toGrp G i (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f)
        (chart hG ha hi.isSplitSubtorus.1 f hf b e₀ (Multiplicative.ofAdd y)).val) := by
    subst hf
    exact InducedInnerProductIntegrable.map_comp_apply _ _ _
  rw [hz, height_torus_eq hi hK hρ _ hlog]

variable (hres : Function.Injective (characterRestrict a))
  [(characterRestrict a).range.FiniteIndex]

include hG hi ha hf b e₀ hres in
/-- A vector of `𝔞_G` on which the restrictions to `T` of all rational characters of `G` vanish
is zero. -/
theorem eq_zero_of_forall_pair_restrict_eq_zero {w : V T}
    (hw : w ∈ relativeCentralDirections i)
    (h0 : ∀ χ : rationalCharacters G,
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) w = 0) : w = 0 := by
  set y : Fin m → ℝ := b.equivFun ⟨w, hw⟩ with hy
  have hsum : ∑ r, y r • (b r : V T) = w := by
    have h := congrArg (fun v : relativeCentralDirections i => (v : V T))
      (b.sum_equivFun ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h
  have h1 := centralCoordinate_eq_of_characterLog hG ha hi.isSplitSubtorus.1 f hf b e₀ hres
    (g := centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y) (y := y)
    (characterLog_centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y)
  have h2 := centralCoordinate_eq_of_characterLog hG ha hi.isSplitSubtorus.1 f hf b e₀ hres
    (g := centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y) (y := 0) (fun χ => by
      rw [characterLog_centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y χ, hsum, h0 χ]
      simp)
  have hy0 : y = 0 := h1.symm.trans h2
  rw [← hsum, hy0]
  simp

include hν in
/-- **The projection of the height to `𝔞_G` in central coordinates.** For `g ∈ G(𝔸)` with
central coordinates `Y(g)`, the projection of `H_0(g)` to `𝔞_G` is `∑_r Y(g)_r b_r`. -/
theorem levelProjection_height_eq_sum_centralCoordinate (g : Points) :
    ArthurRelative.levelProjection hG hi ν D Δ (height hi hK hρ g) =
      ∑ r, centralCoordinate hG ha hi.isSplitSubtorus.1 f hf b e₀ hres g r • (b r : V T) := by
  set Ψ := normOneCentralHomeomorph hG ha hi.isSplitSubtorus.1 f hf b e₀ hres with hΨ
  set y := centralCoordinate hG ha hi.isSplitSubtorus.1 f hf b e₀ hres g with hy
  set n : normOneSubgroup F G := (Ψ.symm g).1 with hn
  have hg : g = (n : Points) * centralPoint hG ha hi.isSplitSubtorus.1 f hf b e₀ y := by
    have h := Ψ.apply_symm_apply g
    rw [← h]
    exact normOneCentralHomeomorph_apply hG ha hi.isSplitSubtorus.1 f hf b e₀ hres (Ψ.symm g)
  have hwmem : ∑ r, y r • (b r : V T) ∈ rootAnnihilator T Δ := by
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    have hbr : (b r : V T) ∈ relativeCentralDirections i := (b r).2
    exact (mem_rootAnnihilator _ _).mpr fun α hα =>
      (mem_relativeCentralDirections i _).mp hbr α
        (simpleRelativeRoots_subset_relativeRoots i ν hα)
  have hH : height hi hK hρ g = (∑ r, y r • (b r : V T)) + height hi hK hρ (n : Points) := by
    conv_lhs => rw [hg, ← (centralPoint_commute hG ha hi.isSplitSubtorus.1 f hf b e₀ y
      (n : Points)).eq]
    exact height_centralPoint_mul hG hi hK hρ ha f hf b e₀ y (n : Points)
  have hzero : ArthurRelative.levelProjection hG hi ν D Δ (height hi hK hρ (n : Points)) = 0 := by
    refine eq_zero_of_forall_pair_restrict_eq_zero hG hi ha f hf b e₀ hres ?_ fun χ => ?_
    · rw [← ArthurRelative.aSpace_simpleRelativeRoots hG hi hν]
      exact ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν (subset_refl Δ) _
    · rw [pair_restrict_levelProjection hG hi hν D, pair_restrict_height hi hK hρ,
        (characterLog_eq_zero_iff F G _).mpr n.2]
      rfl
  rw [hH, map_add, ArthurRelative.levelProjection_eq_self hG hi D hν (subset_refl Δ) hwmem, hzero,
    add_zero]

include hν D in
/-- **The central coordinates only depend on the height.** If `H_0(g) = H_0(g')`, then `g` and
`g'` have the same central coordinates. -/
theorem centralCoordinate_eq_of_height_eq {g g' : Points}
    (h : height hi hK hρ g = height hi hK hρ g') :
    centralCoordinate hG ha hi.isSplitSubtorus.1 f hf b e₀ hres g =
      centralCoordinate hG ha hi.isSplitSubtorus.1 f hf b e₀ hres g' := by
  have h1 := levelProjection_height_eq_sum_centralCoordinate hG hi hν D hK hρ ha f hf b e₀ hres g
  have h2 := levelProjection_height_eq_sum_centralCoordinate hG hi hν D hK hρ ha f hf b e₀ hres g'
  rw [h] at h1
  have h3 := h1.symm.trans h2
  apply b.equivFun.symm.injective
  apply Subtype.ext
  rw [b.equivFun_symm_apply, b.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact h3

end Central

end Langlands.Global.ArthurTruncation
