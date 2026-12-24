import Langlands.Covering.KaplanSzpruch.LocalSplittings
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.BruhatTits.SpecialCompact.MoyPrasadIwahoriProduct
import Langlands.GroupScheme.Rational.StandardMinimalLeviStructure
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Compact factors and a common Iwahori basis for local splittings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.Standard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Covering.KaplanSzpruch

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : S.toGrp ⟶ G) (ν : cocharacterLattice S)

private theorem minimalPair (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) :
    IsParabolicPair (G := G) (standardParabolicPoints i ν ∅) (standardUnipotentPoints i ν ∅) := by
  let : IsAffineHom (parabolicScheme i ν ∅).X.hom := (isClosedSubgroup_parabolicHom i ν ∅).isAffineHom
  let ev := fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _))
  refine ⟨_, _, parabolicHom i ν ∅, unipotentToParabolic i ν ∅, ?_,
    (isGeometricUnipotentRadical_empty i ν hG hi hν).isUnipotentRadical,
    congrArg ev (isRepresentedBy_parabolicHom i ν ∅).2.symm, ?_⟩
  · exact (parabolicDynamic F G hG _ _ (isClosedSubgroup_parabolicHom i ν ∅)).mpr
      ⟨_, (isRepresentedBy_parabolicHom i ν ∅).2.trans
        (standardParabolic_empty_eq_dynamic_of_generic i ν hG hi hν)⟩
  · rw [unipotentToParabolic_comp]
    exact congrArg ev (isRepresentedBy_unipotentHom i ν ∅).2.symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [IsAffineHom G.X.hom] in
private theorem lattice_fg (hi : IsMaximalSplitTorus i) : (C0 S i).FG := by
  let : Group.FG (Multiplicative (cocharacterLattice S)) := AddGroup.fg_iff_mul_fg.mp
    (Module.Finite.iff_addGroup_fg.mp hi.isSplitSubtorus.1.finite_cocharacterLattice)
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective
    (((rationalPoints.map i).comp (uniformizerSection S)).rangeRestrict_surjective))

private theorem lattice_le (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) : C0 S i ≤ standardLeviPoints i ν ∅ := by
  unfold standardLeviPoints
  rw [standardLevi_empty_eq_torusCentralizer_of_generic i ν hG hi hν]
  rintro _ ⟨c, rfl⟩
  exact range_le_torusCentralizer i _ (SubgroupFunctor.mem_range.mpr ⟨uniformizerSection S c, rfl⟩)

private theorem lattice_commute (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) :
    ∀ t ∈ C0 S i, ∀ m ∈ standardLeviPoints i ν ∅, Commute t m := by
  unfold standardLeviPoints
  rw [standardLevi_empty_eq_torusCentralizer_of_generic i ν hG hi hν]
  rintro _ ⟨c, rfl⟩ m hm
  have h := hm _ (𝟙 _) (uniformizerSection S c)
  rw [Category.id_comp] at h
  exact h.symm

variable [IsAffine G.X.left]

local instance cartanPointTopology : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- The two compact factors can absorb the finite transversal of the Cartan lattice. -/
private theorem compact_factors (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) :
    (∃ C : Set (rationalPoints G), IsCompact C ∧
      ∀ g : rationalPoints G, ∃ a ∈ C, ∃ t ∈ C0 S i, ∃ b ∈ C, g = a * t * b) ∧
    (∀ V ∈ 𝓝 (1 : rationalPoints G), ∃ K : Subgroup (rationalPoints G),
      IsOpen (K : Set (rationalPoints G)) ∧ IsCompact (K : Set (rationalPoints G)) ∧
      (K : Set (rationalPoints G)) ⊆ V ∧ HasIwahoriIntersectionDecomposition K
        (standardLeviPoints i ν ∅) (standardUnipotentPoints i ν ∅)
        (standardOppositeUnipotentPoints i ν ∅)) := by
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  obtain ⟨D, x, Z, j, s, _, _, hsj, h, _, hK, _, _, hc, _, _, hb⟩ :=
    jointSpecialCompactBasisExistence F G hG S i hi ν hν
  let K := D.specialCompactSubgroup x
  constructor
  · obtain ⟨A, hA, _⟩ := hc.2.2.2.2.1
    have hsec := (hc.2.2.2.2.2.1 A hA).1
    have hrep := (specialCompactSectionMap_bijective D x ν j s h hc.1 _ hsec).2
    let B := rationalPoints.map j '' A
    have hB : IsCompact B := (hA.1.image _).isCompact
    have hk : IsCompact (K : Set (rationalPoints G)) := hK.2.1.1
    refine ⟨(K : Set (rationalPoints G)) ∪ B * (K : Set (rationalPoints G)),
      hk.union (hB.mul hk), fun g => ?_⟩
    obtain ⟨z, hz⟩ := hrep (DoubleCoset.mk K K g)
    obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp hz
    obtain ⟨_, ⟨c, rfl⟩, f, hf, hprod⟩ := Set.mem_mul.mp z.property.1
    refine ⟨a, Or.inl ha, _, ⟨c, rfl⟩, rationalPoints.map j f * b,
      Or.inr (Set.mul_mem_mul (mem_image_of_mem _ hf) hb), ?_⟩
    have he' : g = a * rationalPoints.map j z.val * b := he
    rw [he', ← hprod, map_mul, ← hsj]
    simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc, mul_assoc]
  · obtain ⟨B, hB, hstd⟩ := hb
    obtain ⟨A, q, _, hq⟩ := (hstd ∅ (empty_subset _)).2
    intro V hV
    obtain ⟨L, hL, hsub⟩ := hB.2.mem_iff.mp hV
    exact ⟨L, (hB.1 L hL).2.2.1, (hB.1 L hL).2.2.2, hsub, (hq L hL).1⟩

/-- One pair of opposite minimal parabolics supplies the global factor uniqueness,
compact factors and arbitrarily small factorizable subgroups simultaneously. -/
theorem exists_cartan_basis (hG : IsConnectedReductive G) :
    ∃ (P U Q W M T : Subgroup (rationalPoints G)) (C : Set (rationalPoints G)),
      IsParabolicPair (G := G) P U ∧ IsParabolicPair (G := G) Q W ∧
      T ≤ P ∧ T ≤ Q ∧ T ≤ M ∧ T.FG ∧ (∀ t ∈ T, ∀ m ∈ M, Commute t m) ∧
      IsCompact C ∧ (∀ g : rationalPoints G, ∃ a ∈ C, ∃ t ∈ T, ∃ b ∈ C, g = a * t * b) ∧
      Function.Injective (fun x : W × M × U => x.1.val * x.2.1.val * x.2.2.val) ∧
      ∀ V ∈ 𝓝 (1 : rationalPoints G), ∃ K : Subgroup (rationalPoints G),
        IsOpen (K : Set (rationalPoints G)) ∧ IsCompact (K : Set (rationalPoints G)) ∧
        (K : Set (rationalPoints G)) ⊆ V ∧ HasIwahoriIntersectionDecomposition K M U W := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨S, i, hi⟩ := exists_maximalSplitTorus G
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  have hn : IsGenericCocharacter i (-ν) := fun α hα => by
    rw [map_neg]
    exact neg_ne_zero.mpr (hν α hα)
  obtain ⟨⟨C, hC, hprod⟩, hb⟩ := compact_factors i ν hG hi hν
  have ht := lattice_le i ν hG hi hν
  have ht' := lattice_le i (-ν) hG hi hn
  refine ⟨_, _, _, standardOppositeUnipotentPoints i ν ∅, _, _, C,
    minimalPair i ν hG hi hν, ?_, ht.trans (standardLevi_le_standardParabolic i ν ∅ _),
    ht'.trans (standardLevi_le_standardParabolic i (-ν) ∅ _), ht, lattice_fg i hi,
    lattice_commute i ν hG hi hν, hC, hprod, ?_, hb⟩
  · unfold standardOppositeUnipotentPoints
    rw [image_empty]
    exact minimalPair i (-ν) hG hi hn
  · exact standardTripleProduct_injective i ν (relativeRootNegation F G hG S i hi)
      (isStandardCocharacter_empty_self i ν)

end Langlands.Covering.KaplanSzpruch
