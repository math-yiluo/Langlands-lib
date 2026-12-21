import Langlands.Endoscopy.GenericIntertwining.WallInduction
import Langlands.Endoscopy.GenericIntertwining.RationalRepresentatives
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients

/-! # Representatives fixing the common wall -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct
open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {m : ℕ}

variable {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {g : RationalPoint k G.X}

/-- The whole parabolic decomposition moves by the chosen group element. -/
def conjugator (g : Γ) (he : moved χ g = ξ) : Conjugator (datum χ) (datum ξ) where
  rep := g
  carries x := by
    subst ξ
    have hm := Dynamic.mem_centralizer_conj χ g (x := x)
    simp only [constantPoint_self] at hm
    exact hm
  parabolic x := by
    subst ξ
    have hm := Dynamic.mem_parabolic_conj χ g (x := x)
    simp only [constantPoint_self] at hm
    exact hm
  radical x := by
    subst ξ
    have hm := Dynamic.mem_unipotent_conj χ g (x := x)
    simp only [constantPoint_self] at hm
    exact hm

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem undo (he : moved χ g = ξ) : moved ξ g⁻¹ = χ := by
  rw [← he, ← moved_mul, inv_mul_cancel]
  simp only [moved, innerIso_one_hom, Category.comp_id]

namespace WallData

variable (Z : WallData i m)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
/-- A relative Weyl class fixing the wall has its lifts in the wall Levi. -/
theorem mem_of_fixed [Mono i.hom.hom.left] {y : relativeWeylGroup i}
    (r : Representative Z.model.K y) (hy : relativeWeylCocharacterAction i y Z.boundary = Z.boundary) :
    (r.point : Γ) ∈ levi Z.larger := by
  apply DominantMultiple.mem_centralizer_of_comp_innerIso
  change moved Z.larger (r.point : Γ) = _
  rw [larger, r.conj, transport, hy]

variable {Z}

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
/-- The transported endpoint still refines the original outer parabolic. -/
theorem nested_target (hg : g ∈ levi Z.larger) (he : moved Z.target g = ξ)
    (hξ : OnTorus i ξ) : Dynamic.IsCompatibleNestedPair ξ Z.larger := by
  have H := (Z.pairings.nested_wall Z.move Z.model.level.reductive Z.model.level.torus).2
  have hc := undo he
  have hb := undo (moved_levi hg)
  unfold moved at hc hb
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamic.parabolic_eq_comap_of_iso ξ (G.innerIso g⁻¹),
      Dynamic.parabolic_eq_comap_of_iso Z.larger (G.innerIso g⁻¹), hc, hb]
    exact SubgroupFunctor.comap_mono H.1
  · rw [Dynamic.centralizer_eq_comap_of_iso ξ (G.innerIso g⁻¹),
      Dynamic.centralizer_eq_comap_of_iso Z.larger (G.innerIso g⁻¹), hc, hb]
    exact SubgroupFunctor.comap_mono H.2.1
  · obtain ⟨t, ht⟩ := hξ
    exact ⟨S, i, t, Z.boundary, Z.model.level.torus, ht.symm, rfl⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- Inside the transported target radical, the opposite moved source radical
cuts out exactly the intersection with the wall Levi. -/
theorem opposite_iff (hg : g ∈ levi Z.larger) (he : moved Z.target g = ξ)
    (x : radical ξ) : x.val ∈ oppositeRadical (moved Z.source g) ↔ x.val ∈ levi Z.larger := by
  let b := conjugator g he
  let y := g⁻¹ * x.val * g
  have hy : g * y * g⁻¹ = x.val := by simp [y, mul_assoc]
  have hyN : y ∈ radical Z.target := (b.radical y).mpr (by
    change g * y * g⁻¹ ∈ radical ξ
    rw [hy]; exact x.property)
  have hE := (Z.pairings.wall_radicals Z.move Z.model.level.reductive Z.model.level.torus).2.1
  have hm : y ∈ oppositeRadical Z.source ↔ y ∈ levi Z.larger := by
    exact ⟨fun h => (le_of_eq hE (show y ∈ radical Z.target ⊓ oppositeRadical Z.source from
      ⟨hyN, h⟩)).1, fun h => (le_of_eq hE.symm
        (show y ∈ levi Z.larger ⊓ radical Z.target from ⟨h, hyN⟩)).2⟩
  have hopp : moved (Dynamic.oppositeCocharacter Z.source) g =
      Dynamic.oppositeCocharacter (moved Z.source g) := Category.assoc _ _ _
  have ho : y ∈ oppositeRadical Z.source ↔ g * y * g⁻¹ ∈ oppositeRadical (moved Z.source g) :=
    (conjugator g hopp).radical y
  have hl : y ∈ levi Z.larger ↔ g * y * g⁻¹ ∈ levi Z.larger := (conjugator g (moved_levi hg)).carries y
  rw [hy] at ho hl
  exact ho.symm.trans (hm.trans hl)

/-- The actual target refinement at a chosen representative in the larger Levi. -/
abbrev endpoint (hg : g ∈ levi Z.larger) (he : moved Z.target g = ξ) (hξ : OnTorus i ξ) :=
  stages Z.model.level.reductive (nested_target hg he hξ)

/-- Coordinates on the inner target radical, with the source moved by `g`. -/
def innerTransport (hg : g ∈ levi Z.larger) (he : moved Z.target g = ξ) :
    (oppositeRadical (moved Z.source g)).subgroupOf (radical ξ) ≃ₜ*
      (radical ξ).subgroupOf (levi Z.larger) where
    toFun x := ⟨⟨x.val.val, (opposite_iff hg he x.val).mp x.property⟩, x.val.property⟩
    invFun x := ⟨⟨x.val.val, x.property⟩, (opposite_iff hg he ⟨x.val.val, x.property⟩).mpr x.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop

/-- Retain the prescribed lift when passing to the integral over the inner radical. -/
def transported (w : Lift (datum Z.source) (datum ξ)) (hg : w.rep ∈ levi Z.larger)
    (he : moved Z.target w.rep = ξ) (hξ : OnTorus i ξ) :
    Z.left.FullRadical (endpoint hg he hξ) ⟨w.rep, hg⟩ (complement w) where
  complement := by
    let : Smooth G.X.hom := Z.model.level.reductive.smooth
    apply closedComplement w
    have ht := undo (χ := Z.source) (g := w.rep) rfl
    have he' := undo he
    unfold moved at ht he' ⊢
    rw [Dynamic.centralizer_eq_comap_of_iso _ (G.innerIso w.rep⁻¹),
      Dynamic.centralizer_eq_comap_of_iso ξ (G.innerIso w.rep⁻¹), ht, he']
    exact congrArg (fun P : SubgroupFunctor G => P.comap (G.innerIso w.rep⁻¹).hom)
      (Z.pairings.centralizers Z.model.level).2.symm
  inner := innerTransport hg he
  point _ := rfl

end WallData
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
