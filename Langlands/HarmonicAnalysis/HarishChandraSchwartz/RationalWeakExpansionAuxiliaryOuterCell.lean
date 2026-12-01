import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCAuxiliaryDistance
import Langlands.Representation.Plancherel.DynamicOppositeNonvanishing

/-! # The auxiliary parabolics and the opposite outer radical -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicCommonLeviComposition

namespace Langlands.HarishChandraSchwartz.WeakExpansion

variable {F : Type u} [Field F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (i : T.toGrp ⟶ G) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (α β : cocharacterLattice T)

local instance auxiliaryOuterCellIsAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- The parabolic of `aux(α, β)` lies in the parabolic of `α`. -/
theorem auxiliaryParabolic_le_outer :
    parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ≤
      parabolic (CommGroupScheme.groupHom α ≫ i) :=
  fun _ hx => (auxiliaryCocharacter_spec i α β).2.1 _ hx

/-- The radical of `α` lies in the parabolic of `aux(α, β)`. -/
theorem outerRadical_le_auxiliaryParabolic :
    radical (CommGroupScheme.groupHom α ≫ i) ≤
      parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) :=
  fun _ hx => (decomposition _).unipotent_le ((auxiliaryCocharacter_spec i α β).2.2 _ hx)

omit [LocallyOfFiniteType G.X.hom] in
/-- The parabolic of `α` meets the radical of `-α` trivially. -/
theorem eq_one_of_mem_outerParabolic_of_mem_negRadical {x : RationalPoint F G.X}
    (hx : x ∈ parabolic (CommGroupScheme.groupHom α ≫ i))
    (hu : x ∈ radical (CommGroupScheme.groupHom (-α) ≫ i)) : x = 1 := by
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hu
  exact Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic _ hu hx

omit [LocallyOfFiniteType G.X.hom] in
/-- The Levi subgroup of `α` normalizes the radical of `-α`. -/
theorem outerLevi_conj_mem_negRadical {m u : RationalPoint F G.X}
    (hm : m ∈ levi (CommGroupScheme.groupHom α ≫ i))
    (hu : u ∈ radical (CommGroupScheme.groupHom (-α) ≫ i)) :
    m⁻¹ * u * m ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) := by
  have hm' : m⁻¹ ∈ levi (CommGroupScheme.groupHom (-α) ≫ i) := by
    change m⁻¹ ∈ (Dynamic.centralizer (CommGroupScheme.groupHom (-α) ≫ i)).carrier
      (Over.mk (𝟙 _))
    rw [Dynamic.centralizer_groupHom_neg]
    exact (levi _).inv_mem hm
  have h := (Subgroup.mem_normalizer_iff.mp
    ((decomposition (CommGroupScheme.groupHom (-α) ≫ i)).levi_le_normalizer hm') u).mp hu
  simpa only [inv_inv] using h

include hG hi in
/-- A point of `U(aux(α, β)⁻¹) ∩ U(aux(-α, β))` lies in `U(-α)`: a relative root negative on
`aux(α, β)` and positive on `aux(-α, β)` is negative on `α`. -/
theorem auxiliary_unipotent_inf_le_neg :
    radical (CommGroupScheme.groupHom (-auxiliaryCocharacter i α β) ≫ i) ⊓
        radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) ≤
      radical (CommGroupScheme.groupHom (-α) ≫ i) := by
  apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots
    hG.smooth hG.connectedSpace hi.isSplitSubtorus.1 i
  rintro c ⟨hc, hn⟩ hp
  simp only [map_neg, neg_pos] at hp ⊢
  have h₀ := (auxiliaryCocharacter_pairing_neg_iff i hG hi α β hc).mp hp
  have h₁ := (auxiliaryCocharacter_pairing_pos_iff i hG hi (-α) β hc).mp hn
  simp only [map_neg, neg_pos, neg_eq_zero] at h₁
  omega


omit [LocallyOfFiniteType G.X.hom] in
/-- A point of both `P(α)` and `P(-α)` lies in the Levi subgroup of `α`. -/
theorem mem_outerLevi_of_mem_parabolic_of_mem_negParabolic {x : RationalPoint F G.X}
    (hx : x ∈ parabolic (CommGroupScheme.groupHom α ≫ i))
    (hx' : x ∈ parabolic (CommGroupScheme.groupHom (-α) ≫ i)) :
    x ∈ levi (CommGroupScheme.groupHom α ≫ i) := by
  have hd := decomposition (CommGroupScheme.groupHom α ≫ i)
  let m := hd.projection ⟨x, hx⟩
  have hu : (m : RationalPoint F G.X)⁻¹ * x ∈ radical (CommGroupScheme.groupHom α ≫ i) :=
    (hd.projection_eq_iff ⟨x, hx⟩ m).mp rfl
  have hm' : (m : RationalPoint F G.X) ∈ parabolic (CommGroupScheme.groupHom (-α) ≫ i) := by
    have hm := m.2
    change (m : RationalPoint F G.X) ∈
      (Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i)).carrier (Over.mk (𝟙 _)) at hm
    rw [← Dynamic.centralizer_groupHom_neg] at hm
    exact (decomposition (CommGroupScheme.groupHom (-α) ≫ i)).levi_le hm
  have h1 : (m : RationalPoint F G.X)⁻¹ * x = 1 := by
    apply eq_one_of_mem_outerParabolic_of_mem_negRadical i (-α)
    · exact (parabolic _).mul_mem ((parabolic _).inv_mem hm') hx'
    · rw [neg_neg]
      exact hu
  have hx_eq : x = m := by
    rw [inv_mul_eq_one] at h1
    exact h1.symm
  rw [hx_eq]
  exact m.2

/-- The radical of `aux(α, β)` lies in the parabolic of `α`. -/
theorem auxiliaryRadical_le_outer :
    radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ≤
      parabolic (CommGroupScheme.groupHom α ≫ i) :=
  fun _ hx => auxiliaryParabolic_le_outer i α β ((decomposition _).unipotent_le hx)

/-- The Levi subgroup of `aux(α, β)` lies in the Levi subgroup of `α`. -/
theorem auxiliaryLevi_le_outer :
    levi (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ≤
      levi (CommGroupScheme.groupHom α ≫ i) := by
  intro x hx
  change x ∈ (Dynamic.centralizer
    (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).carrier (Over.mk (𝟙 _)) at hx
  rw [(auxiliaryCocharacter_spec i α β).1] at hx
  exact hx.1

/-- The radical of `-α` lies in the radical of `aux(-α, β)`. -/
theorem negRadical_le_auxiliaryRadical :
    radical (CommGroupScheme.groupHom (-α) ≫ i) ≤
      radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) :=
  fun _ hx => (auxiliaryCocharacter_spec i (-α) β).2.2 _ hx

include hG hi in
/-- The radical of `-α` lies in the radical of `aux(α, β)⁻¹`. -/
theorem negRadical_le_auxiliaryInverseRadical :
    radical (CommGroupScheme.groupHom (-α) ≫ i) ≤
      radical (Dynamic.inverseCocharacter
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)) := by
  intro x hx
  rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
    ← groupHom_neg_comp_eq_oppositeCocharacter]
  change x ∈ (Dynamic.unipotent (CommGroupScheme.groupHom (-auxiliaryCocharacter i α β) ≫ i)).carrier
    (Over.mk (𝟙 _))
  rw [(auxiliaryCocharacter_neg_sameDynamicChamber i hG hi α β).2.1]
  exact (auxiliaryCocharacter_spec i (-α) (-β)).2.2 _ hx

/-- `U(aux(α, β)) ∩ U(aux(-α, β)) ⊆ M(α)`. -/
theorem auxiliaryRadical_inf_le_outerLevi :
    radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ⊓
        radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) ≤
      levi (CommGroupScheme.groupHom α ≫ i) := by
  rintro x ⟨hx, hx'⟩
  refine mem_outerLevi_of_mem_parabolic_of_mem_negParabolic i α
    (auxiliaryRadical_le_outer i α β hx) (auxiliaryRadical_le_outer i (-α) β hx')

include hG hi in
/-- `U(aux(α, β)⁻¹) ∩ U(aux(-α, β)⁻¹) ⊆ M(α)`. -/
theorem auxiliaryInverseRadical_inf_le_outerLevi :
    radical (Dynamic.inverseCocharacter
          (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)) ⊓
        radical (Dynamic.inverseCocharacter
          (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) ≤
      levi (CommGroupScheme.groupHom α ≫ i) := by
  rintro x ⟨hx, hx'⟩
  rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
    ← groupHom_neg_comp_eq_oppositeCocharacter] at hx hx'
  change x ∈ (Dynamic.unipotent
    (CommGroupScheme.groupHom (-auxiliaryCocharacter i α β) ≫ i)).carrier (Over.mk (𝟙 _)) at hx
  change x ∈ (Dynamic.unipotent
    (CommGroupScheme.groupHom (-auxiliaryCocharacter i (-α) β) ≫ i)).carrier
      (Over.mk (𝟙 _)) at hx'
  rw [(auxiliaryCocharacter_neg_sameDynamicChamber i hG hi α β).2.1] at hx
  rw [(auxiliaryCocharacter_neg_sameDynamicChamber i hG hi (-α) β).2.1, neg_neg] at hx'
  refine mem_outerLevi_of_mem_parabolic_of_mem_negParabolic i α
    (auxiliaryRadical_le_outer i α (-β) hx') (auxiliaryRadical_le_outer i (-α) (-β) hx)

include hG hi in
/-- `U(aux(α, β)) ∩ U(aux(-α, β)⁻¹) ⊆ U(α)`. -/
theorem auxiliary_unipotent_inf_le_outer :
    radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ⊓
        radical (Dynamic.inverseCocharacter
          (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) ≤
      radical (CommGroupScheme.groupHom α ≫ i) := by
  rintro x ⟨hx, hx'⟩
  have h := auxiliary_unipotent_inf_le_neg i hG hi (-α) β
  rw [neg_neg] at h
  rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
    ← groupHom_neg_comp_eq_oppositeCocharacter] at hx'
  exact h ⟨hx', hx⟩

section OuterCell

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

include hG hi in
/-- **The opposite outer cell.** Every point of the radical of `aux(-α, β)` is a product `n u`
with `n` in the parabolic of `aux(α, β)` and `u` in the radical of `-α`. -/
theorem auxiliary_exists_mul_outer {x : RationalPoint F G.X}
    (hx : x ∈ radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) :
    ∃ n ∈ parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i),
      ∃ u ∈ radical (CommGroupScheme.groupHom (-α) ≫ i), x = n * u := by
  let := hG.smooth
  have hZ : (Dynamic.centralizer (Dynamic.inverseCocharacter
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))).carrier (Over.mk (𝟙 _)) =
      (Dynamic.centralizer (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)).carrier
        (Over.mk (𝟙 _)) := by
    rw [Dynamic.centralizer_inverseCocharacter, (auxiliaryCocharacter_spec i α β).1,
      (auxiliaryCocharacter_spec i (-α) β).1, Dynamic.centralizer_groupHom_neg]
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Plancherel.StandardIntertwining.CommonLeviSplitting.exists_mul_of_mem
      (t := Dynamic.inverseCocharacter
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
      (m := CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) hZ hx
  refine ⟨a, ?_, b, ?_, hab⟩
  · rw [Dynamic.inverseCocharacter_inverseCocharacter] at ha
    exact (decomposition _).unipotent_le ha.1
  · apply auxiliary_unipotent_inf_le_neg i hG hi α β
    refine ⟨?_, hb.1⟩
    rw [groupHom_neg_comp_eq_oppositeCocharacter]
    exact hb.2

end OuterCell

section TestSubgroup

open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining

variable [TopologicalSpace F]

local instance auxiliaryOuterCellTopology : TopologicalSpace (RationalPoint F G.X) :=
  rationalPointTopology F G.X

/-- An open subgroup `Q` is an *outer test subgroup* for `α` and `β` if every `k ∈ Q` is a
product `o z w` with `o ∈ Q ∩ U(aux(α, β)⁻¹)`, `z` in the dynamic Levi `Z(aux(α, β))(F)` and
`w ∈ Q ∩ U(aux(α, β))` (then `z = o⁻¹ k w⁻¹` lies in `Q` as well), and `Q` has a common-Levi
splitting for the two auxiliary cocharacters `aux(α, β)` and `aux(-α, β)`. -/
def IsOuterTestSubgroup (Q : OpenSubgroup (RationalPoint F G.X)) : Prop :=
  DynamicOppositeNonvanishing.HasOppositeIwahoriFactorization
      (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) Q ∧
    CommonLeviSplitting.IsCommonLeviSplitting Q
      (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
      (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)

section Existence

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom]

local instance auxiliaryOuterCellT2SpaceF : T2Space F := BruhatTits.localField_t2Space F
local instance auxiliaryOuterCellIsTopologicalGroup :
    IsTopologicalGroup (RationalPoint F G.X) := rationalPoint_isTopologicalGroup F G
local instance auxiliaryOuterCellLocallyCompactSpace :
    LocallyCompactSpace (RationalPoint F G.X) := rationalPoint_locallyCompactSpace F G
local instance auxiliaryOuterCellNonarchimedeanGroup :
    NonarchimedeanGroup (RationalPoint F G.X) :=
  Aubert.General.RationalPointFamily.affineRationalPoint_nonarchimedeanGroup G

/-- If `χ` and `ψ` have the same Levi points, every identity neighbourhood contains a compact
open subgroup with an Iwahori factorization along `χ` and a common-Levi splitting for `χ`
and `ψ`. -/
theorem exists_factored_isCommonLeviSplitting
    {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hZ : (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) =
      (Dynamic.centralizer ψ).carrier (Over.mk (𝟙 _)))
    {W : Set (RationalPoint F G.X)} (hW : W ∈ 𝓝 (1 : RationalPoint F G.X)) :
    ∃ Q : OpenSubgroup (RationalPoint F G.X), IsCompact (Q : Set (RationalPoint F G.X)) ∧
      (Q : Set (RationalPoint F G.X)) ⊆ W ∧
      DynamicOppositeNonvanishing.HasOppositeIwahoriFactorization χ Q ∧
      CommonLeviSplitting.IsCommonLeviSplitting Q χ ψ := by
  obtain ⟨V₀, hV₀c, hV₀W⟩ := Jacquet.exists_isCompact_openSubgroup_subset hW
  obtain ⟨-, -, V, hVc, hVV₀, hVfac, -, -⟩ := CommonLeviSplitting.exists_iwahoriCut ψ V₀ hV₀c
  obtain ⟨g, hg, Q, hQc, hQV, hQfac, hQU, n, hQO⟩ :=
    CommonLeviSplitting.exists_iwahoriCut χ V hVc
  refine ⟨Q, hQc, hQV.trans (hVV₀.trans hV₀W), hQfac, ?_⟩
  have hZψ : (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) =
      (Dynamic.centralizer (Dynamic.inverseCocharacter ψ)).carrier (Over.mk (𝟙 _)) := by
    rw [Dynamic.centralizer_inverseCocharacter]
    exact hZ
  have hZχ : (Dynamic.centralizer ψ).carrier (Over.mk (𝟙 _)) =
      (Dynamic.centralizer (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)) := by
    rw [Dynamic.centralizer_inverseCocharacter]
    exact hZ.symm
  have hgψ : g ∈ (Dynamic.centralizer ψ).carrier (Over.mk (𝟙 _)) := hZ ▸ hg
  refine ⟨CommonLeviSplitting.splitsAlong_of_factor hZ hQfac,
    CommonLeviSplitting.splitsAlong_of_factor hZψ hQfac,
    CommonLeviSplitting.splitsAlong_of_conj_mem (V := V) (C := Set.range fun j : ℕ => g ^ j)
      hZ.symm hVfac ?_ ?_,
    CommonLeviSplitting.splitsAlong_of_conj_mem (V := V)
      (C := Set.range fun j : ℕ => g⁻¹ ^ j * g ^ n) hZχ hVfac ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact pow_mem hgψ j
  · intro x hx
    rw [hQU x hx, Set.forall_mem_range]
  · rintro _ ⟨j, rfl⟩
    exact mul_mem (pow_mem (inv_mem hgψ) j) (pow_mem hgψ n)
  · intro x hx
    rw [hQO x hx, Set.forall_mem_range]

/-- Every identity neighbourhood contains a compact outer test subgroup. -/
theorem exists_isOuterTestSubgroup {W : Set (RationalPoint F G.X)}
    (hW : W ∈ 𝓝 (1 : RationalPoint F G.X)) :
    ∃ Q : OpenSubgroup (RationalPoint F G.X), IsCompact (Q : Set (RationalPoint F G.X)) ∧
      (Q : Set (RationalPoint F G.X)) ⊆ W ∧ IsOuterTestSubgroup i α β Q := by
  have hZ : (Dynamic.centralizer
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).carrier (Over.mk (𝟙 _)) =
      (Dynamic.centralizer (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)).carrier
        (Over.mk (𝟙 _)) := by
    rw [(auxiliaryCocharacter_spec i α β).1, (auxiliaryCocharacter_spec i (-α) β).1,
      Dynamic.centralizer_groupHom_neg]
  obtain ⟨Q, hQc, hQW, hfac, hs⟩ := exists_factored_isCommonLeviSplitting hZ hW
  exact ⟨Q, hQc, hQW, hfac, hs⟩

end Existence

variable {i α β}

include hG hi in
/-- **Outer factorization of an outer test subgroup.** Every point of an outer test subgroup
`Q` is a product `k₁ k₂` with `k₁ ∈ Q ∩ P(α)` and `k₂ ∈ Q ∩ U(-α)`. -/
theorem IsOuterTestSubgroup.exists_mul_negRadical {Q : OpenSubgroup (RationalPoint F G.X)}
    (hQ : IsOuterTestSubgroup i α β Q) {k : RationalPoint F G.X} (hk : k ∈ Q) :
    ∃ k₁ ∈ Q, k₁ ∈ parabolic (CommGroupScheme.groupHom α ≫ i) ∧
      ∃ k₂ ∈ Q, k₂ ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) ∧ k = k₁ * k₂ := by
  obtain ⟨o, ho, z, hz, w, hw, hoQ, -, hk'⟩ := hQ.1 k⁻¹ (Q.inv_mem hk)
  obtain ⟨b, hb, hbQ, a, ha, -, hoba⟩ :=
    HasCompactOpenProduct.swap hQ.2.right_inverse o ho hoQ
  have hbU : b ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) := by
    rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
      ← groupHom_neg_comp_eq_oppositeCocharacter] at hb
    exact auxiliary_unipotent_inf_le_neg i hG hi α β hb
  have haM : a ∈ levi (CommGroupScheme.groupHom α ≫ i) :=
    auxiliaryInverseRadical_inf_le_outerLevi i hG hi α β ⟨ha.2, ha.1⟩
  have hzM : z ∈ levi (CommGroupScheme.groupHom α ≫ i) := auxiliaryLevi_le_outer i α β hz
  have hwP : w ∈ parabolic (CommGroupScheme.groupHom α ≫ i) :=
    auxiliaryRadical_le_outer i α β hw
  have hkb : k * b = (a * z * w)⁻¹ := by
    have hk2 : k = (b * a * z * w)⁻¹ := by rw [← hoba, ← hk', inv_inv]
    rw [hk2]
    group
  refine ⟨k * b, Q.mul_mem hk hbQ, ?_, b⁻¹, Q.inv_mem hbQ, (radical _).inv_mem hbU, ?_⟩
  · rw [hkb]
    exact (parabolic _).inv_mem ((parabolic _).mul_mem ((parabolic _).mul_mem
      ((decomposition _).levi_le haM) ((decomposition _).levi_le hzM)) hwP)
  · group

include hG hi in
/-- **The Levi projection of an outer test subgroup.** The projection to `M(α)` of a point
of `Q ∩ P(α)` lies in `Q`. -/
theorem IsOuterTestSubgroup.projection_mem {Q : OpenSubgroup (RationalPoint F G.X)}
    (hQ : IsOuterTestSubgroup i α β Q) (k : parabolic (CommGroupScheme.groupHom α ≫ i))
    (hk : (k : RationalPoint F G.X) ∈ Q) :
    (((decomposition (CommGroupScheme.groupHom α ≫ i)).projection k :
      levi (CommGroupScheme.groupHom α ≫ i)) : RationalPoint F G.X) ∈ Q := by
  obtain ⟨o, ho, z, hz, w, hw, hoQ, hwQ, hk'⟩ := hQ.1 k hk
  obtain ⟨a, ha, haQ, b, hb, -, hoab⟩ := hQ.2.right_inverse o ho hoQ
  obtain ⟨m, hm, hmQ, u, hu, -, hwmu⟩ := HasCompactOpenProduct.swap hQ.2.right w hw hwQ
  have haM : a ∈ levi (CommGroupScheme.groupHom α ≫ i) :=
    auxiliaryInverseRadical_inf_le_outerLevi i hG hi α β ⟨ha.2, ha.1⟩
  have hzM : z ∈ levi (CommGroupScheme.groupHom α ≫ i) := auxiliaryLevi_le_outer i α β hz
  have hmM : m ∈ levi (CommGroupScheme.groupHom α ≫ i) :=
    auxiliaryRadical_inf_le_outerLevi i α β hm
  have huU : u ∈ radical (CommGroupScheme.groupHom α ≫ i) :=
    auxiliary_unipotent_inf_le_outer i hG hi α β ⟨hu.2, hu.1⟩
  have hbU : b ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) := by
    rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
      ← groupHom_neg_comp_eq_oppositeCocharacter] at hb
    exact auxiliary_unipotent_inf_le_neg i hG hi α β hb
  have hb1 : b = 1 := by
    have hb' : b = a⁻¹ * (k : RationalPoint F G.X) * w⁻¹ * z⁻¹ := by
      rw [hk', hoab]
      group
    refine eq_one_of_mem_outerParabolic_of_mem_negRadical i α ?_ hbU
    rw [hb']
    exact (parabolic _).mul_mem ((parabolic _).mul_mem ((parabolic _).mul_mem
      ((parabolic _).inv_mem ((decomposition _).levi_le haM)) k.2)
      ((parabolic _).inv_mem (auxiliaryRadical_le_outer i α β hw)))
      ((parabolic _).inv_mem ((decomposition _).levi_le hzM))
  have hzQ : z ∈ Q := by
    have hz' : z = o⁻¹ * (k : RationalPoint F G.X) * w⁻¹ := by
      rw [hk']
      group
    rw [hz']
    exact Q.mul_mem (Q.mul_mem (Q.inv_mem hoQ) hk) (Q.inv_mem hwQ)
  have hproj : (decomposition (CommGroupScheme.groupHom α ≫ i)).projection k =
      ⟨a * z * m, (levi _).mul_mem ((levi _).mul_mem haM hzM) hmM⟩ := by
    rw [(decomposition _).projection_eq_iff]
    have e : (a * z * m)⁻¹ * (k : RationalPoint F G.X) = u := by
      rw [hk', hoab, hb1, hwmu]
      group
    exact e ▸ huU
  rw [hproj]
  exact Q.mul_mem (Q.mul_mem haQ hzQ) hmQ

include hG hi in
/-- **The target radical of a splitting subgroup.** If `V ∩ U(aux(-α, β))` splits along
`aux(α, β)`, then it is the product of `V ∩ U(aux(α, β)) ∩ U(aux(-α, β))` and `V ∩ U(-α)`. -/
theorem auxiliary_targetRadical_decomposition {V : OpenSubgroup (RationalPoint F G.X)}
    (hV : CommonLeviSplitting.SplitsAlong V
      (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
      (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) :
    ∀ x ∈ V.toSubgroup ⊓ radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i),
      ∃ b ∈ V.toSubgroup ⊓
          (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i) ⊓
            radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)),
        ∃ n ∈ V.toSubgroup ⊓ radical (CommGroupScheme.groupHom (-α) ≫ i), x = b * n := by
  rintro x ⟨hxV, hx⟩
  obtain ⟨b, hb, hbV, a, ha, haV, e⟩ := HasCompactOpenProduct.swap hV x hx hxV
  have haU : a ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) := by
    rw [show @Dynamic.inverseCocharacter _ G = @Dynamic.oppositeCocharacter _ G from rfl,
      ← groupHom_neg_comp_eq_oppositeCocharacter] at ha
    exact auxiliary_unipotent_inf_le_neg i hG hi α β ha
  exact ⟨b, ⟨hbV, hb.2, hb.1⟩, a, ⟨haV, haU⟩, e⟩

end TestSubgroup

/-- The radical of `aux(-α, β)` normalizes the radical of `-α`. -/
theorem auxiliaryRadical_conj_mem_negRadical {x n : RationalPoint F G.X}
    (hx : x ∈ radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))
    (hn : n ∈ radical (CommGroupScheme.groupHom (-α) ≫ i)) :
    x * n * x⁻¹ ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) :=
  (Subgroup.mem_normalizer_iff.mp
    ((decomposition _).le_normalizer (auxiliaryRadical_le_outer i (-α) β hx)) n).mp hn

/-- The radical of `aux(α, β)` meets the radical of `-α` trivially. -/
theorem eq_one_of_mem_auxiliaryRadical_of_mem_negRadical {x : RationalPoint F G.X}
    (hx : x ∈ radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
    (hn : x ∈ radical (CommGroupScheme.groupHom (-α) ≫ i)) : x = 1 :=
  eq_one_of_mem_outerParabolic_of_mem_negRadical i α (auxiliaryRadical_le_outer i α β hx) hn

end Langlands.HarishChandraSchwartz.WeakExpansion
