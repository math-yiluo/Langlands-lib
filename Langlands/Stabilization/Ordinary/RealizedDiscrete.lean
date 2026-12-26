import Langlands.Stabilization.Ordinary.RealizedLevels
import Langlands.Stabilization.Ordinary.Spectral.DiscreteTransfer

/-! # Realizing a tuple of central projections by one transfer tensor -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Ordinary.RealizedLevels.Discrete

universe w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} (Lv : TransferLevels G) (ζ : Z.Character)

private def archLabel (i : G.Index) : (Lv.tests ζ).infinite.Label :=
  fun w => (G.localization (.inl w)).index i

private theorem archLabel_injective : Function.Injective (archLabel Lv ζ) := by
  intro i j he
  let V : Finset (Place F) := Finset.univ.image Sum.inl
  apply G.oneToOne V (fun w => Finset.mem_image_of_mem _ (Finset.mem_univ w))
  funext v
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact congrFun he w

private def selectBlock (i : G.Index) : ∀ b : Block F,
    (Lv.tests ζ).Local b →ₗ[ℂ] (Lv.tests ζ).Local b
  | none => LinearMap.pi fun j => if j = archLabel Lv ζ i then LinearMap.proj j else 0
  | some _ => LinearMap.id

/-- Select one component by its joint infinite label, leaving every finite
factor unchanged. -/
def select (V : Finset (Place F)) (i : G.Index) :
    (Lv.tests ζ).At V →ₗ[ℂ] (Lv.tests ζ).At V :=
  PiTensorProduct.map fun b : ↥(blocks V) => selectBlock Lv ζ i b.val

theorem eval_select (V : Finset (Place F)) (i j : G.Index)
    (x : AdelicGroupPoints F (G.component j).G) (f : (Lv.tests ζ).At V) :
    (coordinates Lv ζ).eval j x V (select Lv ζ V i f) =
      if j = i then (coordinates Lv ζ).eval j x V f else 0 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    induction f using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      simp only [map_smul, select, PiTensorProduct.map_tprod, Coordinates.eval_tprod]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      rcases b with ⟨_ | p, hp⟩
      · simp only [selectBlock, Coordinates.block, Coordinates.joint, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.pi_apply]
        split_ifs with he
        · rfl
        · exact absurd rfl he
      · rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  · rw [ite_eq_right h]
    have hn := (archLabel_injective Lv ζ).ne h
    induction f using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      simp only [map_smul, select, PiTensorProduct.map_tprod, Coordinates.eval_tprod]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨none, none_mem_blocks V⟩ : ↥(blocks V))) ?_, smul_zero]
      simp only [selectBlock, Coordinates.block, Coordinates.joint, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.pi_apply]
      split_ifs with he
      · exact absurd he hn
      · rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

variable {Lv} {D : DiscreteSystem.{w} G} {L : D.Level} {V : Finset (Place F)}

/-- For a compatible discrete level, assume every component separately
can be realized. A sum of the selected tensors realizes the whole tuple. -/
theorem assemble (h : (coordinates Lv D.ζ).Fits L V) (x : AdelicDiscrete.Tests D)
    (hx : ∀ i, ∃ f, h.adelic f i = x i) : ∃ f, h.adelic f = x := by
  have : Finite G.Index := G.finite
  let := Fintype.ofFinite G.Index
  choose f hf using hx
  refine ⟨∑ i, select Lv D.ζ V i (f i), ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [← hf j, h.adelic_apply, h.adelic_apply]
    apply congrArg (L.test j).adelic
    apply Subtype.ext
    funext y
    rw [h.atLevel_apply, h.atLevel_apply, eval_select, ite_eq_left rfl]
  · intro i _ hi
    rw [h.adelic_apply]
    suffices e : h.atLevel (select Lv D.ζ V i (f i)) j = 0 by rw [e, map_zero]
    apply Subtype.ext
    funext y
    rw [h.atLevel_apply, eval_select, ite_eq_right (Ne.symm hi)]
    rfl
  · simp

/-- The actual outside subgroup at every component is the one prescribed by
the transfer levels. -/
def CompatibleLevel (Lv : TransferLevels G) (L : D.Level) : Prop :=
  ∀ i, OutsideFits (coordinates Lv D.ζ) i (L.test i)

private theorem component_realization (h : (coordinates Lv D.ζ).Fits L V) (i : G.Index)
    (x : (D.component i).A.project.range)
    (ht : ∃ t : (Lv.tests D.ζ).At (L.test i).V,
      x.val = CentralFibre.extend (L.test i).V (D.component i).A.Z (L.test i).K
        (D.component i).A.ζ (level (coordinates Lv D.ζ) i (L.test i) t)) :
    ∃ f, h.adelic f i = x := by
  obtain ⟨t, ht⟩ := ht
  obtain rfl : (L.test i).V = V := (L.places i).trans h.places
  exact ⟨t, Subtype.ext ht.symm⟩

/-- A tuple is realized by one tensor at every sufficiently large compatible
discrete level, provided such a level exists and the coverage statement holds. -/
theorem threshold (hC : CoverageStatement F G D.Z D.ζ Lv)
    (hK : ∀ i, ArchFits (coordinates Lv D.ζ) i (D.component i).A)
    (h₀ : ∃ L : D.Level, CompatibleLevel Lv L) (x : AdelicDiscrete.Tests D) :
    ∃ E : Finset (Place F), ∀ (M : D.Level) (W : Finset (Place F))
      (h : (coordinates Lv D.ζ).Fits M W), E ⊆ W → CompatibleLevel Lv M →
        ∃ f, h.adelic f = x := by
  have : Finite G.Index := G.finite
  let := Fintype.ofFinite G.Index
  obtain ⟨N, hn⟩ := h₀
  choose g hg using fun i => (x i).property
  choose E he using fun i => hC i _ (matches_component D i) (hK i) ⟨N.test i, hn i⟩ (g i)
  refine ⟨Finset.univ.biUnion E, fun M W h hw hm => assemble h x fun i => ?_⟩
  apply component_realization h i
  rw [← hg i]
  exact he i (M.test i) (by rw [M.places, h.places]
                            exact (Finset.subset_biUnion_of_mem E (Finset.mem_univ i)).trans hw)
    (fun w => by rw [M.places]; exact M.arch w) (hm i)

/-- Componentwise enlargement yields the identity on the projected tuple. -/
theorem adelic_transition (hE : EnlargementStatement F G D.Z D.ζ Lv)
    {M : D.Level} {W : Finset (Place F)} (hs : (coordinates Lv D.ζ).Fits L V)
    (ht : (coordinates Lv D.ζ).Fits M W) (h : V ⊆ W)
    (hl : CompatibleLevel Lv L) (hm : CompatibleLevel Lv M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests D.ζ).Good p)
    (t : (Lv.tests D.ζ).At V) :
    ht.adelic (transition (Lv.tests D.ζ).unit (blocks_mono h) t) = hs.adelic t := by
  funext i
  obtain rfl : (L.test i).V = V := (L.places i).trans hs.places
  obtain rfl : (M.test i).V = W := (M.places i).trans ht.places
  exact Subtype.ext (hE i _ (matches_component D i) (L.test i) (M.test i) h
    (fun w => by rw [L.places]; exact L.arch w) (hl i) (hm i) hg t)

/-- Source coverage for discrete transfer restrictions follows from component
coverage and cofinality of the compatible source levels. -/
theorem covers {S : Setting F} {d : S.Datum} {R : Realization d}
    {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ} {P : TransferData T}
    {H : GlobalKGroup F} {D' : DiscreteSystem.{w} H} (A : Restrictions (D := D) (T := T) P D')
    (hC : CoverageStatement F S.G D.Z D.ζ T.sourceLevels)
    (hK : ∀ i, ArchFits (coordinates T.sourceLevels D.ζ) i (D.component i).A)
    (hcof : ∀ E : Finset (Place F), ∃ a, E ⊆ A.places a ∧
      CompatibleLevel T.sourceLevels (A.sourceLevel a)) : A.family.Covers := by
  change ∀ x : AdelicDiscrete.Tests D, ∃ b, ∃ f : T.source.At (A.places b), (A.source b).adelic f = x
  intro x
  obtain ⟨a, _, ha⟩ := hcof ∅
  obtain ⟨E, he⟩ := threshold (D := D) (Lv := T.sourceLevels) hC hK ⟨A.sourceLevel a, ha⟩ x
  obtain ⟨b, hb, hl⟩ := hcof E
  have hs : (coordinates T.sourceLevels D.ζ).Fits (A.sourceLevel b) (A.places b) := A.source b
  obtain ⟨t, ht⟩ := he _ _ hs hb hl
  exact ⟨b, t, ht⟩

end Langlands.Stabilization.Ordinary.RealizedLevels.Discrete
