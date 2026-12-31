import Langlands.Stabilization.Local.WeightedPadic.PrimitiveCentral
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Representation.Plancherel.SplitComponentLatticeProof
import Langlands.Representation.Exponents.ShearRepresentation

/-! # Fixed central cocharacters in the kernel of the ambient twisted height -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CommGroupScheme
open Langlands.Plancherel Langlands.Plancherel.RenardCartan
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G}
local notation "𝕊" => Spec (CommRingCat.of F)
set_option quotPrecheck false in
local notation "𝕋" => (Gm 𝕊).toGrp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem periodic_restrict (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (χ : rationalCharacters G) : ∃ n : ℕ, 0 < n ∧ (characterRestrict θ.hom)^[n] χ = χ := by
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨n,hn,t,ht⟩ := hθ
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let e : ℕ → (G ≅ G) := fun r => (fun f => f ≪≫ θ)^[r] (Iso.refl _)
  have hs (r : ℕ) : e (r+1) = e r ≪≫ θ := Function.iterate_succ_apply' _ _ _
  have he (r : ℕ) : b.map (e r).hom =
      ((fun s => s ≪≫ b.mapIso θ)^[r] (Iso.refl _)).hom := by
    induction r with
    | zero => exact b.map_id G
    | succ r ih => rw [hs, Iso.trans_hom, Functor.map_comp, ih,
        Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]
  have hfix : a ≫ (e n).hom = a := by
    apply b.map_injective
    rw [Functor.map_comp, he, show (fun s => s ≪≫ b.mapIso θ)^[n] (Iso.refl _) = _ from ht]
    exact (ha.1.2.baseChange _).comp_innerIso_hom t
  have hi (r : ℕ) (ξ : rationalCharacters G) :
      (characterRestrict θ.hom)^[r] ξ = characterRestrict (e r).hom ξ := by
    induction r generalizing ξ with
    | zero => change ξ = characterRestrict (𝟙 G) ξ; rw [characterRestrict_id]; rfl
    | succ r ih => rw [Function.iterate_succ_apply, ih, hs, Iso.trans_hom,
        characterRestrict_comp, AddMonoidHom.comp_apply]
  refine ⟨n, hn, (characterRestriction F G hG T a ha).1 ?_⟩
  rw [hi, ← AddMonoidHom.comp_apply, ← characterRestrict_comp, hfix]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem valuation_zero (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (g : rationalPoints G) (hg : rationalPoints.map θ.hom g = g)
    (hz : Weighted.twistedLog θ (Additive.ofMul g) = 0) : rationalCharacterValuation G g = 1 := by
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro χ
  obtain ⟨n, hn, he⟩ := periodic_restrict hG hθ χ
  let f (k : ℕ) := (characterRestrict θ.hom)^[k] χ
  have S (k : ℕ) : f (k+1) = characterRestrict θ.hom (f k) := Function.iterate_succ_apply' _ _ _
  have hf : characterRestrict θ.hom (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, f k := by
    rw [map_sum]
    simp only [← S]
    apply add_right_cancel (b := f 0)
    rw [← Finset.sum_range_succ' f, Finset.sum_range_succ, show f n = f 0 from he]
  have hl (k : ℕ) : (localHeight G g).toAdd (f k) = (localHeight G g).toAdd χ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [S, localHeight_restrict, hg, ih]
  have h := congrFun hz ⟨_,hf⟩
  change (localHeight G g).toAdd (∑ k ∈ Finset.range n, f k) = 0 at h
  simp only [map_sum, hl, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    localHeight_apply, rationalNormLogarithm_eq_intValuation] at h
  have hq : 1 < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hx := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))).resolve_left
    (neg_ne_zero.mpr (Real.log_pos hq).ne')
  exact Int.cast_eq_zero.mp hx

private theorem central_uniformizer (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (ν : 𝕋 ⟶ G) (hc : IsCentral ν) (hν : ν ≫ θ.hom = ν)
    (hz : Weighted.twistedLog θ (Additive.ofMul (rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F))) = 0) :
    rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F) = 1 := by
  have := hG.isAffineHom
  have hf : rationalPoints.map θ.hom (rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F)) =
      rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F) := by
    change rationalPoints.map (ν ≫ θ.hom) _ = _
    rw [hν]
  have hv := valuation_zero hG hθ _ hf hz
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨f,hf⟩ := ha.exists_factor isSplitTorus_gm hc
  let c : cocharacterLattice T := Additive.ofMul f
  have he : rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F) =
      rationalPoints.map a (uniformizerSection T (Multiplicative.ofAdd c)) := by
    rw [← hf]; rfl
  rw [he] at hv ⊢
  have h0 : c = 0 := by
    apply cocharacter_eq_of_rationalCharacterValuation_eq a ha.1.1.1
      (ha.finiteIndex_range_characterRestrict hG)
    rw [hv]
    simp
  rw [h0]
  simp

private def pointHeight (θ : G ≅ G) : rationalPoints G →* Multiplicative (Weighted.HeightImage θ) where
  toFun g := Multiplicative.ofAdd ((Weighted.twistedLog θ).rangeRestrict (Additive.ofMul g))
  map_one' := map_zero (Weighted.twistedLog θ).rangeRestrict
  map_mul' x y := map_add (Weighted.twistedLog θ).rangeRestrict (Additive.ofMul x) (Additive.ofMul y)

/-- The ambient twisted height pulled back to the points of the Levi. -/
def supportHeight (A : MW.ParabolicPair G) (θ : G ≅ G) :
    rationalPoints A.M →* Multiplicative (Weighted.HeightImage θ) :=
  (pointHeight θ).comp (rationalPoints.map A.m)

private theorem pointHeight_inner (θ : G ≅ G) (g y : rationalPoints G) :
    pointHeight θ (rationalPoints.map (G.innerIso g).hom y) = pointHeight θ y := by
  have e : rationalPoints.map (G.innerIso g).hom y = g * y * g⁻¹ := by
    rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
  rw [e, map_mul, map_mul, map_inv, mul_comm (pointHeight θ g), mul_inv_cancel_right]

theorem supportHeight_transport (A : MW.ParabolicPair G) {β : A.M ≅ A.M} (h : Transport A θ β)
    (m : rationalPoints A.M) : supportHeight A θ (rationalPoints.map β.hom m) = supportHeight A θ m := by
  change pointHeight θ (rationalPoints.map (β.hom ≫ A.m) m) = pointHeight θ (rationalPoints.map A.m m)
  obtain ⟨g, h | h⟩ := h
  · rw [h]; exact pointHeight_inner θ g (rationalPoints.map A.m m)
  rw [h]
  refine (pointHeight_inner θ g (rationalPoints.map θ.hom (rationalPoints.map A.m m))).trans ?_
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext χ
  change (localHeight G (rationalPoints.map θ.hom (rationalPoints.map A.m m))).toAdd χ.val =
    (localHeight G (rationalPoints.map A.m m)).toAdd χ.val
  rw [← localHeight_restrict, χ.property]

theorem fixedKernel_of_central (A : MW.ParabolicPair G) (hθ : FiniteGeometricOuterOrder θ)
    {B : Set (A.M ≅ A.M)} (ht : ∃ β ∈ B, ∃ g : rationalPoints G,
      β.hom ≫ A.m = A.m ≫ (adjointAt θ g).hom)
    (hc : ∀ ν : 𝕋 ⟶ A.M, IsCentral ν → (∀ β ∈ B, ν ≫ β.hom = ν) → IsCentral (ν ≫ A.m)) :
    FixedKernel (supportHeight A θ).ker (ShearRepresentation.Gm.uniformizerPoint F) B := by
  intro ν hν hf hz
  obtain ⟨β,hβ,g,h⟩ := ht
  have he : (ν ≫ A.m) ≫ (adjointAt θ g).hom = ν ≫ A.m := by
    rw [Category.assoc, ← h, ← Category.assoc, hf β hβ]
  have hh := hc ν hν hf
  rw [adjointAt, Iso.trans_hom, ← Category.assoc, (hh.comp_iso θ).comp_innerIso_hom] at he
  have h0 := central_uniformizer A.reductive hθ _ hh he (congrArg
    (fun t : Multiplicative (Weighted.HeightImage θ) => t.toAdd.val) (MonoidHom.mem_ker.mp hz))
  have := A.mono_m
  apply (cancel_mono A.m.hom.hom).mp
  rw [MonObj.one_comp]
  exact h0

private theorem height_eq (A : MW.ParabolicPair G) (θ : G ≅ G) {x y : rationalPoints A.M}
    (h : rationalCharacterValuation A.M x = rationalCharacterValuation A.M y) :
    supportHeight A θ x = supportHeight A θ y := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext χ
  change (localHeight G (rationalPoints.map A.m x)).toAdd χ.val =
    (localHeight G (rationalPoints.map A.m y)).toAdd χ.val
  rw [← localHeight_restrict, ← localHeight_restrict, localHeight_apply, localHeight_apply,
    rationalNormLogarithm_eq_intValuation, rationalNormLogarithm_eq_intValuation, h]

private theorem power_point (A : MW.ParabolicPair G) (m : rationalPoints A.M) :
    ∃ (n : ℕ) (ν : 𝕋 ⟶ A.M), 0 < n ∧ IsCentral ν ∧
      rationalCharacterValuation A.M (rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F)) =
        rationalCharacterValuation A.M (m ^ n) := by
  have hM := A.levi.isConnectedReductive
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F A.M hM).1
  obtain ⟨hi,hb⟩ := splitComponentLattice F A.M hM T a ha
  let n := (splitValuationImage a).index
  have hm : (rationalCharacterValuation A.M).rangeRestrict (m ^ n) ∈ splitValuationImage a := by
    rw [map_pow]; exact Subgroup.pow_index_mem _ _
  obtain ⟨_, ⟨c,rfl⟩, h⟩ := hb.surjOn hm
  exact ⟨n, groupHom c.toAdd ≫ a, Nat.pos_of_ne_zero hi.index_ne_zero,
    ha.1.2.comp _, congrArg Subtype.val h⟩

private theorem finite_characters {H L : Type*} [Group H] [CommGroup L]
    [Module.Finite ℤ (Additive L)] (v : H →* L) {I : Type*} (ξ : I → (H →* ℂˣ))
    (hv : ∀ i x y, v x = v y → ξ i x = ξ i y)
    (hp : ∀ x, (Set.range fun i => ξ i x).Finite) : (Set.range ξ).Finite := by
  have hf : v.range.FG := by
    rw [Subgroup.fg_iff_add_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup v.range.toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  obtain ⟨s,he,hs⟩ := v.range.fg_iff.mp hf
  have hr (j : s) : ∃ x, v x = j.val := show j.val ∈ v.range from
    he ▸ Subgroup.subset_closure j.property
  choose r hr using hr
  let := hs.fintype
  let T (j : s) := Set.range (fun i => ξ i (r j))
  have (j : s) : Finite (T j) := hp (r j)
  let d : I → (∀ j : s, T j) := fun i j => ⟨_,i,rfl⟩
  have h (i j : I) (hij : d i = d j) : ξ i = ξ j := by
    have hle : v.range ≤ ((ξ i).eqLocus (ξ j)).map v := by
      rw [← he, Subgroup.closure_le]
      intro x hx
      exact ⟨r ⟨x,hx⟩, congrArg Subtype.val (congrFun hij ⟨x,hx⟩), hr ⟨x,hx⟩⟩
    apply MonoidHom.ext
    intro x
    obtain ⟨y,hy,hv'⟩ := hle (show v x ∈ v.range from ⟨x,rfl⟩)
    exact (hv i y x hv').symm.trans ((show ξ i y = ξ j y from hy).trans (hv j y x hv'))
  choose f hf using fun t : Set.range d => t.property
  apply (Set.finite_range (fun t => ξ (f t))).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨d i,i,rfl⟩, h _ _ (hf _)⟩

/-- Finiteness of the restrictions of unramified characters to the kernel of
ambient twisted height, under the fixed central cocharacter criterion. -/
theorem finite_kernel_restrictions (A : MW.ParabolicPair G) (hθ : FiniteGeometricOuterOrder θ)
    {I : Type*} (ξ : I → (rationalPoints A.M →* ℂˣ))
    (hv : ∀ i x y, rationalCharacterValuation A.M x = rationalCharacterValuation A.M y → ξ i x = ξ i y)
    (c ω : rationalPoints A.M → ℂˣ) (B : I → Set (A.M ≅ A.M))
    (ht : ∀ i β, β ∈ B i → Transport A θ β)
    (he : ∀ i, ∃ β ∈ B i, ∃ g : rationalPoints G, β.hom ≫ A.m = A.m ≫ (adjointAt θ g).hom)
    (hc : ∀ i β, β ∈ B i → ∀ m ∈ Subgroup.center (rationalPoints A.M),
      let y := rationalPoints.map β.hom m
      c y * ξ i y = c m * ξ i m ∨ c y * ξ i y = ω m * (c m * ξ i m))
    (hf : ∀ i (ν : 𝕋 ⟶ A.M), IsCentral ν → (∀ β ∈ B i, ν ≫ β.hom = ν) → IsCentral (ν ≫ A.m)) :
    (Set.range fun i => (ξ i).comp (supportHeight A θ).ker.subtype).Finite := by
  let U := (supportHeight A θ).ker
  have hu : ∀ i β, β ∈ B i → ∀ m ∈ U, rationalPoints.map β.hom m ∈ U := by
    intro i β hβ m hm
    exact MonoidHom.mem_ker.mpr ((supportHeight_transport A (ht i β hβ) m).trans hm)
  have := (rationalCharacterLattice F A.M A.levi.isConnectedReductive).2
  have : Module.Finite ℤ (Additive (rationalCharacterValuationImage A.M)) :=
    rationalImage_moduleFinite A.M
  apply finite_characters (L := rationalCharacterValuationImage A.M)
    ((rationalCharacterValuation A.M).rangeRestrict.comp U.subtype) (fun i => (ξ i).comp U.subtype)
    (fun i x y h => hv i x.val y.val (congrArg Subtype.val h))
  intro m
  obtain ⟨n,ν,hn,hν,hv'⟩ := power_point A m.val
  have hx : rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F) ∈ U := by
    apply MonoidHom.mem_ker.mpr
    rw [height_eq A θ hv', map_pow, MonoidHom.mem_ker.mp m.property, one_pow]
  have fin := finite_central_values A hθ ξ c ω U (ShearRepresentation.Gm.uniformizerPoint F) B ht hu hc
    (fun i => fixedKernel_of_central A hθ (he i) (hf i)) hν hx
  apply (fin.biUnion (fun z _ => finite_power_fiber hn z)).subset
  rintro _ ⟨i,rfl⟩
  refine Set.mem_biUnion (s := Set.range _) ⟨i,rfl⟩ ?_
  change ξ i m.val ^ n = ξ i (rationalPoints.map ν (ShearRepresentation.Gm.uniformizerPoint F))
  rw [← map_pow, hv i _ _ hv']

end Langlands.Stabilization.Local.WeightedPadic.Generation
