import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyParity
import Langlands.Geometry.Building.Admissible.ScalarExtensionFixedTranslations
import Langlands.Geometry.Building.TorusRestrictedRootFixer
import Langlands.Geometry.Building.RootValueTorusLeviTransport
import Langlands.Geometry.Building.RootValueTorusTranslation
import Langlands.Geometry.Building.UnramifiedZeroJumpLiftMultipliableReduction

/-! # Lifting a zero value to a root coordinate over the splitting field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (s : B.S ⟶ T)

local notation "b" => algebraBaseMap k ℓ
local notation "G_ℓ" => baseChanged k ℓ G
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "S_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t
local notation "s_ℓ" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "a_ℓ" a => characterLattice.baseChange b B.S a

private instance zeroRootValueAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private theorem baseChange_factor (hs : CommGroupScheme.groupHom s ≫ t = B.i) :
    CommGroupScheme.groupHom s_ℓ ≫ t_ℓ = (GroupScheme.baseChange b).map B.i := by
  change (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ t_ℓ = _
  rw [← Functor.map_comp, hs]

variable [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) t).hom.hom.left]
  {ω : ℓˣ → ℝ}
  (D : KPApartmentData (S := CategoryTheory.Functor.obj (CommGroupScheme.baseChange
    (algebraBaseMap k ℓ)) T)
    (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ)) t) ω)

private theorem zeroDepth_mem_iff (hG : IsConnectedReductive G_ℓ)
    (hmax : IsMaximalSplitTorus (T := T_ℓ) t_ℓ)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_ℓ) t_ℓ)
    (θ : B.ReducedBuilding → D.ReducedBuilding) (hθ : Function.Injective θ)
    (heqv : ∀ g y, θ (g • y) = rationalExtend k ℓ G g • θ y)
    (α : B.Apartment → D.Apartment)
    (hα : ∀ x, θ (B.apartmentMap x) = D.apartmentMap (α x))
    (a : relativeRoots B.i) {u : rationalPoints G} (hu : u ∈ B.rootGroup a)
    (huℓ : rationalExtend k ℓ G u ∈ rootGroupPoints (S := S_ℓ)
      (CommGroupScheme.groupHom s_ℓ ≫ t_ℓ) (a_ℓ a)) (x : B.Apartment) :
    rationalExtend k ℓ G u ∈ torusRestrictedRootDepthSubgroup (α x).isValuation s_ℓ (a_ℓ a) 0 ↔
      (0 : WithTop ℝ) ≤ x.val a u := by
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have ha : (a_ℓ a) ≠ 0 :=
    (characterLattice.baseChangeEquiv b B.S hS).map_ne_zero_iff.mpr a.property.1
  have hfixup :
      rationalExtend k ℓ G u • D.apartmentMap (α x) = D.apartmentMap (α x) ↔
        u • B.apartmentMap x = B.apartmentMap x := by
    rw [← hα x, ← heqv]
    exact hθ.eq_iff
  have hlow :
      u ∈ B.rootGroup a ⊓ B.apartment.reducedFixer (B.apartmentMap x) ↔
        (0 : WithTop ℝ) ≤ x.val a u := by
    rw [B.apartment.rootGroupPoints_inf_reducedFixer_eq_filtration B.isConnectedReductive
      B.isMaximalSplitTorus x a.property]
    change (u ∈ B.rootGroup a ∧ (0 : WithTop ℝ) ≤ x.val a u) ↔ _
    exact and_iff_right hu
  rw [← D.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero hG hmax (hS.baseChange b)
    hE s_ℓ (a_ℓ a) ha (α x), ← hlow]
  simp only [Subgroup.mem_inf, KPApartmentData.mem_reducedFixer, hfixup, huℓ, hu, true_and]

private theorem depth_mem_iff_of_zero (hG : IsConnectedReductive G_ℓ)
    (hmax : IsMaximalSplitTorus (T := T_ℓ) t_ℓ)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_ℓ) t_ℓ)
    (θ : B.ReducedBuilding → D.ReducedBuilding) (hθ : Function.Injective θ)
    (heqv : ∀ g y, θ (g • y) = rationalExtend k ℓ G g • θ y)
    (α : B.Apartment → D.Apartment)
    (hα : ∀ x, θ (B.apartmentMap x) = D.apartmentMap (α x))
    (e : ℕ) (he : 0 < e)
    (hlin : ∀ (x : B.Apartment) (w : V B.S),
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator (S := T_ℓ) t_ℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s w) +ᵥ α x)
    (x : B.Apartment) (a : relativeRoots B.i) {u : rationalPoints G} (hu : u ∈ B.rootGroup a)
    (huℓ : rationalExtend k ℓ G u ∈ rootGroupPoints (S := S_ℓ)
      (CommGroupScheme.groupHom s_ℓ ≫ t_ℓ) (a_ℓ a))
    (hzero : x.val a u = 0) (r : ℝ) :
    rationalExtend k ℓ G u ∈ torusRestrictedRootDepthSubgroup (α x).isValuation s_ℓ (a_ℓ a) r ↔
      r ≤ 0 := by
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨d, hd, ν, hν⟩ := hS.exists_pairing_eq_pos a.property.1
  let w : V B.S := (d : ℝ)⁻¹ ⊗ₜ[ℤ] ν
  have hw : eval B.S a w = 1 := by
    rw [show w = (d : ℝ)⁻¹ ⊗ₜ[ℤ] ν from rfl, eval_tmul, hν, Int.cast_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')
  let z : V B.S := (-r / e) • w
  have hz : eval B.S a z = -r / e := by
    change eval B.S a ((-r / e) • w) = _
    rw [map_smul, hw, smul_eq_mul, mul_one]
  let zℓ : V S_ℓ := (e : ℝ) • splitCocharacterBaseChange (K := ℓ) B.S hS z
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hzℓ : eval S_ℓ (a_ℓ a) zℓ = -r := by
    change eval S_ℓ (a_ℓ a) ((e : ℝ) • splitCocharacterBaseChange (K := ℓ) B.S hS z) = _
    rw [map_smul, eval_splitCocharacterBaseChange, hz, smul_eq_mul, mul_div_cancel₀ _ he'.ne']
  let y := (rootAnnihilator B.i).mkQ z +ᵥ x
  have hy : (α y).val = cocharacterMapReal s_ℓ zℓ +ᵥ (α x).val := by
    change (α ((rootAnnihilator B.i).mkQ z +ᵥ x)).val = _
    rw [hlin]
    let wℓ := (e : ℝ) • scalarExtensionDirection ℓ s z
    have hvadd : ((rootAnnihilator (S := T_ℓ) t_ℓ).mkQ wℓ +ᵥ α x).val =
        wℓ +ᵥ (α x).val :=
      KPApartmentData.val_mk_vadd (D := D) wℓ (α x)
    rw [hvadd]
    dsimp only [wℓ]
    rw [scalarExtensionDirection_eq_descentCocharacterMap s hS]
    change ((e : ℝ) • cocharacterMapReal s_ℓ
      (splitCocharacterBaseChange (K := ℓ) B.S hS z)) +ᵥ (α x).val = _
    exact congrArg (fun w : V T_ℓ => w +ᵥ (α x).val)
      ((cocharacterMapReal s_ℓ).map_smul (e : ℝ)
        (splitCocharacterBaseChange (K := ℓ) B.S hS z)).symm
  have hdepth := torusRestrictedRootDepthSubgroup_congr hy (α y).isValuation
    ((α x).isValuation.vadd (cocharacterMapReal s_ℓ zℓ)) s_ℓ (a_ℓ a) 0
  rw [torusRestrictedRootDepthSubgroup_vadd (α x).isValuation s_ℓ zℓ (a_ℓ a) 0,
    hzℓ, zero_sub, neg_neg] at hdepth
  have hval : y.val = z +ᵥ x.val := KPApartmentData.val_mk_vadd (D := B.apartment) z x
  rw [← hdepth, zeroDepth_mem_iff t B s D hG hmax hE θ hθ heqv α hα a hu huℓ y,
    hval, RootFunctionFamily.vadd_apply, hzero, zero_add, hz,
    ← WithTop.coe_zero, WithTop.coe_le_coe, le_div_iff₀ he', zero_mul, neg_nonneg]

/-- For a zero-valued point of an original root group, some coordinate of its scalar extension
has value zero in the upper apartment. If a subgroup of coefficient automorphisms fixes
the upper characters, that coordinate is fixed by the subgroup. Its character restricts to
the original root or twice the original root. -/
theorem exists_fixed_root_of_zero_value (hG : IsConnectedReductive G_ℓ)
    (hmax : IsMaximalSplitTorus (T := T_ℓ) t_ℓ)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_ℓ) t_ℓ)
    (hs : CommGroupScheme.groupHom s ≫ t = B.i)
    (θ : B.ReducedBuilding → D.ReducedBuilding) (hθ : Function.Injective θ)
    (heqv : ∀ g y, θ (g • y) = rationalExtend k ℓ G g • θ y)
    (α : B.Apartment → D.Apartment)
    (hα : ∀ x, θ (B.apartmentMap x) = D.apartmentMap (α x))
    (e : ℕ) (he : 0 < e)
    (hlin : ∀ (x : B.Apartment) (w : V B.S),
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator (S := T_ℓ) t_ℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s w) +ᵥ α x)
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ T σ χ = χ)
    (x : B.Apartment) (a : relativeRoots B.i) {u : rationalPoints G}
    (hu : u ∈ B.rootGroup a) (hzero : x.val a u = 0) :
    ∃ χ ∈ relativeRoots (T := T_ℓ) t_ℓ, ∃ m : ℕ, (m = 1 ∨ m = 2) ∧
      s_ℓ ≫ χ = m • (a_ℓ a) ∧
      ∃ X ∈ rootGroupPoints (S := T_ℓ) t_ℓ χ,
        X ≠ 1 ∧ X ∈ ChevalleyOrigin.fixedPoints G H ∧ (α x).val χ X = 0 := by
  have : Smooth (G_ℓ).X.hom := hG.smooth
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let hSℓ := hS.baseChange b
  let hT := hmax.isSplitSubtorus.1
  have hsℓ := baseChange_factor (ℓ := ℓ) t B s hs
  have ha : (a_ℓ a) ≠ 0 :=
    (characterLattice.baseChangeEquiv b B.S hS).map_ne_zero_iff.mpr a.property.1
  let U := rationalExtend k ℓ G u
  have hU : U ∈ rootGroupPoints (S := S_ℓ) (CommGroupScheme.groupHom s_ℓ ≫ t_ℓ) (a_ℓ a) := by
    rw [hsℓ]
    exact rationalExtend_mem_rootGroupPoints (K := ℓ) B.i a hu
  obtain ⟨n, labels, m, hinj, hrange, hm⟩ :=
    exists_torusRestrictionRootDepth_enumeration (S := S_ℓ) (T := T_ℓ) (i := t_ℓ) hT s_ℓ (a_ℓ a)
  obtain ⟨X, hX, huniq⟩ :=
    (RelativeRoot.mem_subgroup_comp_torusHom_iff_existsUnique_rootPointsProduct
      (S := S_ℓ) (T := T_ℓ)
      hSℓ hT s_ℓ t_ℓ hE (a_ℓ a) ha labels hinj hrange (Over.mk (𝟙 _)) U).mp hU
  have hroot (j : Fin n) : labels j ∈ relativeRoots (T := T_ℓ) t_ℓ :=
    (hrange ▸ Set.mem_range_self j).1
  have hm12 (j : Fin n) : m j = 1 ∨ m j = 2 := by
    have hle := (nsmul_mem_and_le_two_of_restrict_eq (K := ℓ) (S := B.S) (T := T_ℓ)
      B.i (j := t_ℓ) hS s_ℓ hsℓ
      B.hasOppositeFactorPairs a.property (hroot j) (hm j).1 (hm j).2).2
    have hpos := (hm j).1
    omega
  have hbound (r : ℝ) :=
    mem_torusRestrictedRootDepthSubgroup_iff_coordinate_bounds
      (S := S_ℓ) (T := T_ℓ) (i := t_ℓ) hSℓ hT hE (α x).isValuation
      s_ℓ (a_ℓ a) ha r labels m hinj hrange (fun j => (hm j).2) X U hX
  have hdepth (r : ℝ) :=
    depth_mem_iff_of_zero t B s D hG hmax hE θ hθ heqv α hα e he hlin x a hu hU hzero r
  have hnonneg (j : Fin n) : 0 ≤ (α x).val (labels j) (X j).val := by
    simpa only [mul_zero, WithTop.coe_zero] using (hbound 0).mp ((hdepth 0).mpr le_rfl) j
  have hex : ∃ j, (α x).val (labels j) (X j).val = 0 := by
    by_contra! hne
    obtain ⟨δ, hδ, hδX⟩ := exists_gt_forall_le_of_forall_lt
      (fun j => (α x).val (labels j) (X j).val) 0
      (fun j => lt_of_le_of_ne (hnonneg j) (hne j).symm)
    have hb (j : Fin n) : ((m j * (δ / 2) : ℝ) : WithTop ℝ) ≤ (α x).val (labels j) (X j).val := by
      refine le_trans (WithTop.coe_le_coe.mpr ?_) (hδX j)
      rcases hm12 j with h | h <;> rw [h] <;> push_cast <;> linarith
    have hf := (hdepth (δ / 2)).mp ((hbound (δ / 2)).mpr hb)
    linarith
  obtain ⟨j, hj⟩ := hex
  have hj1 : (X j).val ≠ 1 := by
    intro h
    have htop := (α x).isValuation.eq_top_iff (labels j) (hroot j) (X j).val (X j).property
    rw [htop.mpr h] at hj
    exact WithTop.top_ne_coe hj
  have hjH : (X j).val ∈ ChevalleyOrigin.fixedPoints G H := by
    intro σ hσ
    let Xσ (i : Fin n) : (RelativeRoot.subgroup (S := T_ℓ) t_ℓ (labels i)).carrier
        (Over.mk (𝟙 _)) :=
      ⟨rationalConjugate k ℓ G σ (X i).val, by
        have h := (RelativeRoot.rationalConjugate_mem_subgroup_iff
          k ℓ t σ (labels i) (X i).val).mpr (X i).property
        rw [hH σ hσ] at h
        exact h⟩
    have hprod : RelativeRoot.rootPointsProduct (T := T_ℓ) t_ℓ labels (Over.mk (𝟙 _)) Xσ = U := by
      calc
        _ = rationalConjugate k ℓ G σ
            (RelativeRoot.rootPointsProduct (T := T_ℓ) t_ℓ labels (Over.mk (𝟙 _)) X) := by
          unfold RelativeRoot.rootPointsProduct
          rw [map_list_prod, List.map_ofFn]
          rfl
        _ = U := by rw [hX]; exact rationalConjugate_rationalExtend k ℓ G σ u
    exact congrArg Subtype.val (congrFun (huniq Xσ hprod) j)
  exact ⟨labels j, hroot j, m j, hm12 j, (hm j).2, (X j).val,
    (X j).property, hj1, hjH, hj⟩

end Langlands.Geometry.Building
