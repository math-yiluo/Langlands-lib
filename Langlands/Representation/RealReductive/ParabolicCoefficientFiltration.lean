import Langlands.Representation.RealReductive.ParabolicBlockComparison
import Langlands.Representation.RealReductive.ParabolicCentralSupport

/-! # Isolating a coefficient by a finite parabolic filtration -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

/-- Layer projections that intertwine the parabolic actions on the common
kernel of all lower projections. Equal heights are allowed. -/
structure CoefficientFiltration (W : ModuleRep.{v,u,w} P.realParabolicPair) (ι : Type t) where
  height : ι → ℝ
  parameter : ι → P.ComplexDual
  layer : ι → ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair
  proj : ∀ i, W.Space →ₗ[ℂ] (layer i).Space
  separates : ∀ x, (∀ i, proj i x = 0) → x = 0
  compact : ∀ i x, (∀ j, height j < height i → proj j x = 0) →
    ∀ k, proj i (W.groupAction k x) = (layer i).groupAction k (proj i x)
  lie : ∀ i x, (∀ j, height j < height i → proj j x = 0) → ∀ a,
    proj i (W.lieAction a x) = P.realParabolicCoefficientLie (layer i) (parameter i) a (proj i x)

namespace CoefficientFiltration
variable {P} {W : ModuleRep.{v,u,w} P.realParabolicPair} {ι : Type t}
  (D : P.CoefficientFiltration W ι)

/-- Level of the filtration starting at the indicated height. -/
def level (i : ι) : Submodule ℂ W.Space where
  carrier := {x | ∀ j, D.height j < D.height i → D.proj j x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy j hj := by rw [map_add, hx j hj, hy j hj, add_zero]
  smul_mem' c x hx j hj := by rw [map_smul, hx j hj, smul_zero]

private theorem stable (i : ι) : PlaceComponent.IsStable W.groupAction W.lieAction (D.level i) := by
  constructor
  · intro k x hx j hj
    rw [D.compact j x (fun l hl => hx l (hl.trans hj)), hx j hj, map_zero]
  · intro a x hx j hj
    rw [D.lie j x (fun l hl => hx l (hl.trans hj)), hx j hj, map_zero]

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra
variable (p : R.envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule)
    (χ : R.envelopingCenter → ℂ)

/-- Central support allowed on one layer by parabolic center transfer. -/
def support (i : ι) : Submodule ℂ (D.layer i).Space :=
  centralSupportOver (D.layer i).lieAction
    (fun z => P.leviCenterSpecialization hz (D.parameter i) (p z)) χ

section Test
variable (hfin : ∀ i x, FiniteDimensional ℂ (envelopingCenterOrbitSpan (D.layer i).lieAction x))
    (X : ModuleRep.{v,u,w} R.harishChandraPair) (f : X.Space →ₗ[ℂ] W.Space)
    (hX : ∀ x, x ∈ generalizedEigenspace X.lieAction χ)
    (hf : ∀ a x, f (X.lieAction (P.realParabolicPairInclusion.lieHom a) x) = W.lieAction a (f x))
include hp hfin hX hf

set_option maxHeartbeats 600000 in
/-- A test with image above a cut has its projection at the cut supported
on matching Levi characters. -/
theorem proj_mem_support (i : ι) (hle : ∀ x, f x ∈ D.level i) (x : X.Space) :
    D.proj i (f x) ∈ D.support p χ i := by
  let L := (D.proj i).comp f
  have h (a : P.complexParabolicLie) (y : X.Space) :
      L (X.lieAction (P.realParabolicPairInclusion.lieHom a) y) =
        P.realParabolicCoefficientLie (D.layer i) (D.parameter i) a (L y) :=
    (congrArg (D.proj i) (hf a y)).trans (D.lie i (f y) (hle y) a)
  refine P.parabolicEvaluation_mem_centralSupportOver hz (D.parameter i) p hp
    X.lieAction (D.layer i).lieAction L ?_ ?_ ?_ (hfin i) (hX x)
  · exact fun N hN y => (h (P.realParabolicNilVector N hN) y).trans
      (P.realParabolicCoefficientLie_nil _ _ N hN _)
  · exact fun M y => (h (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] M)) y).trans
      (P.realParabolicCoefficientLie_zeroLevi _ _ M _)
  · exact fun H y => (h (P.realParabolicSplitVector H) y).trans
      (P.realParabolicCoefficientLie_split _ _ H _)

/-- If only one layer can contribute, every nonzero test starts there. -/
theorem first_nonzero [Finite ι] (i : ι) (honly : ∀ j, j ≠ i → D.support p χ j = ⊥)
    (hne : f ≠ 0) : (∀ x, f x ∈ D.level i) ∧ ∃ x, D.proj i (f x) ≠ 0 := by
  let S : Set ι := {j | ∃ x, D.proj j (f x) ≠ 0}
  have hS : S.Nonempty := by
    by_contra he
    exact hne (LinearMap.ext fun x => D.separates (f x) fun j =>
      Classical.byContradiction fun h => he ⟨j, x, h⟩)
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image S D.height (Set.toFinite _) hS
  have hle : ∀ x, f x ∈ D.level j := by
    intro x k hk
    exact Classical.byContradiction fun h => (not_le_of_gt hk) (hmin k ⟨x, h⟩)
  suffices j = i by subst j; exact ⟨hle, hj⟩
  by_contra hji
  obtain ⟨x, hx⟩ := hj
  have hm := D.proj_mem_support p hp χ hfin X f hX hf j hle x
  rw [honly j hji] at hm
  exact hx hm

end Test

include hp in
set_option maxHeartbeats 800000 in
/-- A single possible layer, with matching support contained in a copy of
the target, gives an isolated subquotient of the parabolic module. -/
theorem isolatedCoefficientSubquotient [Finite ι]
    (hfin : ∀ i x, FiniteDimensional ℂ (envelopingCenterOrbitSpan (D.layer i).lieAction x))
    (i : ι) (honly : ∀ j, j ≠ i → D.support p χ j = ⊥)
    {Z : ModuleRep.{v,u,w} P.realParabolicPair} (e : Z.Space →ₗ[ℂ] (D.layer i).Space)
    (he : Z.Intertwines (P.realParabolicCoefficient (D.layer i) (D.parameter i)) e)
    (hei : Function.Injective e) (hcover : D.support p χ i ≤ LinearMap.range e)
    (hlift : ∀ z, ∃ x ∈ D.level i, D.proj i x = e z) :
    P.IsolatedCoefficientSubquotient W Z χ := by
  let S := D.level i ⊓ (LinearMap.range e).comap (D.proj i)
  have hs : PlaceComponent.IsStable W.groupAction W.lieAction S := by
    constructor
    · intro k x hx
      obtain ⟨z, hz'⟩ := hx.2
      refine ⟨(D.stable i).1 k x hx.1, Z.groupAction k z, ?_⟩
      exact (he.1 k z).trans ((congrArg ((D.layer i).groupAction k) hz').trans
        (D.compact i x hx.1 k).symm)
    · intro a x hx
      obtain ⟨z, hz'⟩ := hx.2
      refine ⟨(D.stable i).2 a x hx.1, Z.lieAction a z, ?_⟩
      exact (he.2 a z).trans ((congrArg
        (P.realParabolicCoefficientLie (D.layer i) (D.parameter i) a) hz').trans
        (D.lie i x hx.1 a).symm)
  let U : ModuleRep.{v,u,w} P.realParabolicPair := {
    Space := S
    groupAction := PlaceComponent.restrictCompact hs
    lieAction := PlaceComponent.restrictLie hs
    isGKModule := isGKModule_restrict P.realParabolicPair hs W.isGKModule }
  let E := LinearEquiv.ofInjective e hei
  let r := ((D.proj i).comp S.subtype).codRestrict (LinearMap.range e) (fun x => x.prop.2)
  let q : U.Space →ₗ[ℂ] Z.Space := E.symm.toLinearMap.comp r
  have hq (x : U.Space) : e (q x) = D.proj i x.val :=
    congrArg Subtype.val (E.apply_symm_apply (r x))
  refine ⟨U, S.subtype, q, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, S.injective_subtype, ?_, ?_, ?_⟩
  · constructor
    · intro k x
      apply hei
      exact (hq _).trans ((D.compact i x.val x.prop.1 k).trans
        ((he.1 k (q x)).trans (congrArg ((D.layer i).groupAction k) (hq x))).symm)
    · intro a x
      apply hei
      exact (hq _).trans ((D.lie i x.val x.prop.1 a).trans
        ((he.2 a (q x)).trans (congrArg
          (P.realParabolicCoefficientLie (D.layer i) (D.parameter i) a) (hq x))).symm)
  · intro z
    obtain ⟨x, hx, hxe⟩ := hlift z
    let y : U.Space := ⟨x, hx, z, hxe.symm⟩
    exact ⟨y, hei ((hq y).trans hxe)⟩
  · intro X f hX _ hf
    by_cases hzero : f = 0
    · subst f
      exact ⟨by simp, fun _ => rfl⟩
    obtain ⟨hle, x, hx⟩ := D.first_nonzero p hp χ hfin X f hX hf i honly hzero
    constructor
    · rintro _ ⟨y, rfl⟩
      exact ⟨⟨f y, hle y, hcover (D.proj_mem_support p hp χ hfin X f hX hf i hle y)⟩, rfl⟩
    · intro hker
      obtain ⟨u, hu, heq⟩ := hker (show f x ∈ LinearMap.range f from ⟨x, rfl⟩)
      exact (hx ((congrArg (D.proj i) heq.symm).trans ((hq u).symm.trans
        ((congrArg e (LinearMap.mem_ker.mp hu)).trans (map_zero e))))).elim

end CoefficientFiltration
end Langlands.RealReductive.ParabolicPair
