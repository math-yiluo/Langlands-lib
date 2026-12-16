import Langlands.Representation.Hecke.UnitaryPlane
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison
import Langlands.GroupScheme.Rational.CyclicDynamicRootComparison
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.BruhatTits.SpecialCompact.WeakIwahoriBasisReduction
import Langlands.Geometry.Building.StandardLeviStrictUniformizerProof
import Langlands.GroupScheme.Rational.CocharacterCone

/-! # The two standard faces and root subgroups in the reduced rank-one case -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Hecke.UnitaryCongruence

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {a : characterLattice S}

/-- The rank-one root configuration of the hyperbolic plane. -/
structure Chamber (i : S.toGrp ⟶ G) (ν : cocharacterLattice S) (a : characterLattice S) : Prop where
  roots : relativeRoots i = {a, -a}
  pair : latticePairing S a ν = 2

namespace Chamber

variable (C : Chamber i ν a)
include C

theorem reverse : Chamber i (-ν) (-a) := by
  constructor
  · rw [C.roots, neg_neg, Set.pair_comm]
  · simp [C.pair]

theorem generic : IsGenericCocharacter i ν := by
  intro b hb
  rw [C.roots] at hb
  rcases hb with rfl | hb
  · rw [C.pair]; decide
  · rw [Set.mem_singleton_iff] at hb
    rw [hb, map_neg, LinearMap.neg_apply, C.pair]; decide

theorem positive : positiveRelativeRoots i ν = {a} := by
  ext b
  simp only [positiveRelativeRoots, Set.mem_ofPred_eq, C.roots, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h|rfl, hp⟩
    · exact h
    · simp [C.pair] at hp
  · rintro rfl
    exact ⟨Or.inl rfl, by rw [C.pair]; decide⟩

theorem simple : simpleRelativeRoots i ν = {a} := by
  ext b
  simp only [simpleRelativeRoots, Set.mem_ofPred_eq, C.positive, Set.mem_singleton_iff]
  refine ⟨And.left, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  rintro ⟨c,rfl,d,rfl,h⟩
  have e := congrArg (fun t => latticePairing S t ν) h
  simp [C.pair] at e

theorem indivisible : a ∈ RelativeRoot.indivisiblePositiveRoots i ν := by
  refine ⟨⟨by rw [C.roots]; exact Set.mem_insert _ _, ?_⟩, by rw [C.pair]; decide⟩
  intro b hb n hn he
  have h := congrArg (fun t => latticePairing S t ν) he
  rw [C.roots, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl <;> simp [C.pair] at h <;> omega

theorem root_eq (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    RelativeRoot.subgroup i a = standardUnipotent i ν ∅ := by
  have : Smooth G.X.hom := hG.smooth
  have : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  have hc : ∀ t ∈ relativeRoots i, t ∈ AddSubgroup.zmultiples a := by
    rw [C.roots]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro t (rfl | rfl)
    · exact AddSubgroup.mem_zmultiples _
    · exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _)
  rw [standardUnipotent_empty_eq_dynamic i ν hG hi]
  exact (RelativeRoot.dynamicUnipotent_eq_subgroup_of_cyclic_support i ν hi.isSplitSubtorus.1
    (relativeRootSystem F G hG S i hi) hc (by rw [C.pair]; decide) C.indivisible).symm

omit C in
private theorem trivial_decomposition {H : Type*} [Group H] (K : Subgroup H) :
    HasIwahoriIntersectionDecomposition K ⊤ ⊥ ⊥ := by
  have he (u : ↥(K ⊓ (⊥ : Subgroup H))) : (u : H) = 1 := u.property.2
  constructor
  · intro x y h
    have h' : (x.1 : H) * x.2.1 * x.2.2 = (y.1 : H) * y.2.1 * y.2.2 :=
      congrArg (fun x : K => (x : H)) h
    simp only [he, one_mul, mul_one] at h'
    exact Prod.ext (Subtype.ext ((he _).trans (he _).symm))
      (Prod.ext (Subtype.ext h') (Subtype.ext ((he _).trans (he _).symm)))
  · intro g
    exact ⟨(1,⟨g, g.property, Subgroup.mem_top _⟩,1), Subtype.ext (by simp [orderedIntersectionProduct])⟩

omit C in
private theorem trivial_weak {H : Type*} [Group H] (K : Subgroup H) (T : Set H) :
    WeakChamberContraction K ⊥ ⊥ T := by
  intro m _
  constructor <;> rintro _ ⟨g,hg,rfl⟩ <;> rw [show g = 1 from hg.2] <;> simp

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem component {A : CommGroupScheme (Spec (CommRingCat.of F))} (q : A.toGrp ⟶ S.toGrp)
    {g : rationalPoints G} (hg : g ∈ standardComponentCAplus i ν ∅ q) :
    ∃ ζ : cocharacterLattice S, 0 ≤ latticePairing S a ζ ∧
      rationalPoints.map i (CocharacterUniformizer.latticeSection F S (.ofAdd ζ)) = g := by
  obtain ⟨_,⟨⟨c,rfl⟩,h⟩,rfl⟩ := hg
  refine ⟨cocharacterMapInt (Additive.ofMul q) c.toAdd, ?_, ?_⟩
  · rw [← componentCharacterRestriction_pairing (q := q) c.toAdd a]
    have he := (CocharacterCone.latticeSection_mem_CAplus_iff A
      (standardParabolicComponentCharacters i ν ∅ q) c.toAdd).mp ⟨⟨c,rfl⟩, h⟩
    exact he _ ⟨a, ⟨by rw [C.simple]; rfl, Set.notMem_empty _⟩, rfl⟩
  · rw [← CocharacterUniformizer.map_latticeSection (F := F) (Additive.ofMul q) c.toAdd]
    rfl

/-- For two roots, only the minimal face needs a nontrivial weak contraction. -/
theorem basis (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    (P : Plane E (rationalPoints G)) [ProperSpace E]
    (R : letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
         letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
         P.Realized (standardLeviPoints i ν ∅) (standardUnipotentPoints i ν ∅)
          (standardOppositeUnipotentPoints i ν ∅))
    (hs : ∀ ζ : cocharacterLattice S, 0 ≤ latticePairing S a ζ → ∃ t : E,
      P.σ t = t ∧ ‖t‖ ≤ 1 ∧ t ≠ 0 ∧ P.M (rationalPoints.map i
        (CocharacterUniformizer.latticeSection F S (.ofAdd ζ))) = !![t,0;0,t⁻¹])
    (J : Set (characterLattice S)) (hJ : J ⊆ simpleRelativeRoots i ν) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : A.toGrp ⟶ S.toGrp),
      IsCompatibleStandardSplitComponent i ν J A q ∧ StandardParabolicBasisMember i ν J q P.level := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have := hG.smooth
  have := rationalPoint_isTopologicalGroup F G
  obtain ⟨A,q,hq⟩ := exists_compatibleStandardSplitComponent hG i hi ν C.generic J hJ
  refine ⟨A,q,hq, ?_⟩
  suffices h : HasIwahoriIntersectionDecomposition P.level (standardLeviPoints i ν J)
        (standardUnipotentPoints i ν J) (standardOppositeUnipotentPoints i ν J) ∧
      WeakChamberContraction P.level (standardUnipotentPoints i ν J)
        (standardOppositeUnipotentPoints i ν J) (standardComponentCAplus i ν J q) from
    ⟨h.1, hq.contractionAndCofinality_of_weak i ν hG hi C.generic hJ P.level
      R.open_level R.compact_level h.2⟩
  by_cases he : J = ∅
  · subst J
    refine ⟨R.iwahori, R.weak ?_⟩
    intro g hg
    obtain ⟨ζ,hζ,rfl⟩ := C.component q hg
    exact hs _ hζ
  have hfull : J = simpleRelativeRoots i ν := by
    rw [C.simple] at hJ ⊢
    exact (Set.subset_singleton_iff_eq.mp hJ).resolve_left he
  subst J
  have hend := (standardParabolicEndpoints F G hG S i hi ν C.generic).2.2.2
  have hop : Neg.neg '' simpleRelativeRoots i ν = simpleRelativeRoots i (-ν) := by
    rw [C.simple, C.reverse.simple, Set.image_singleton]
  unfold standardOppositeUnipotentPoints standardLeviPoints standardUnipotentPoints
  rw [hend.1, hend.2, hop, standardUnipotent_simple_eq_bot]
  exact ⟨trivial_decomposition _, trivial_weak _ _⟩

end Chamber

namespace Plane.Realized

open _root_.Topology

variable {E H Z : Type*} [NontriviallyNormedField E] [Group H] [TopologicalSpace H]
    [Group Z] {P : Plane E H} {D U L : Subgroup H}
    (R : P.Realized D U L) (j : Z →* H) (hD : j.range = D)

/-- The first diagonal entry of a parametrized diagonal subgroup. -/
def diagonalParameter (R : P.Realized D U L) (j : Z →* H) (hD : j.range = D) : Z →* Eˣ :=
  MonoidHom.toHomUnits
    { toFun := fun z => P.M (j z) 0 0
      map_one' := by simp
      map_mul' := by
        intro z z'
        have h := (R.diag (j z)).mp (by rw [← hD]; exact ⟨z, rfl⟩)
        simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h.1] }

include hD in
theorem diagonal_matrix (z : Z) : P.M (j z) =
    !![(R.diagonalParameter j hD z : E),0;0,(P.σ (R.diagonalParameter j hD z : E))⁻¹] := by
  obtain ⟨hb,hc⟩ := (R.diag (j z)).mp (by rw [← hD]; exact ⟨z, rfl⟩)
  have h := congrArg (fun m => m 1 1) (P.mul_inv (j z))
  simp [Matrix.mul_apply, Fin.sum_univ_two, hc] at h
  ext k l
  fin_cases k <;> fin_cases l
  · rfl
  · exact hb
  · exact hc
  · exact eq_inv_of_mul_eq_one_left h

variable (hinj : Function.Injective j) (hσ : Function.Involutive P.σ)
include hinj hσ in
theorem diagonal_bijective : Function.Bijective (R.diagonalParameter j hD) := by
  constructor
  · intro z z' he
    apply hinj
    apply R.embedding.injective
    rw [R.diagonal_matrix j hD z, R.diagonal_matrix j hD z', he]
  · intro x
    have hne : P.σ (x : E) ≠ 0 := by simp
    have hm : !![(x : E),0;0,(P.σ (x : E))⁻¹] ∈ Set.range P.M := by
      apply (R.range _).mpr
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hσ _, hne]
    obtain ⟨g,hg⟩ := hm
    have hd : g ∈ D := (R.diag _).mpr (by simp [hg])
    rw [← hD] at hd
    obtain ⟨z,rfl⟩ := hd
    refine ⟨z, Units.ext ?_⟩
    change P.M (j z) 0 0 = (x : E)
    rw [hg]
    rfl

/-- Identify the centralizer with field units by inverting the first-entry map. -/
def diagonalEquiv (R : P.Realized D U L) (j : Z →* H) (hD : j.range = D)
    (hinj : Function.Injective j) (hσ : Function.Involutive P.σ) : Eˣ ≃* Z :=
  (MulEquiv.ofBijective _ (R.diagonal_bijective j hD hinj hσ)).symm

include hinj hσ in
theorem diagonalEquiv_matrix (x : Eˣ) :
    P.M (j (R.diagonalEquiv j hD hinj hσ x)) = !![(x : E),0;0,(P.σ (x : E))⁻¹] := by
  have h : R.diagonalParameter j hD (R.diagonalEquiv j hD hinj hσ x) = x :=
    (R.diagonalEquiv j hD hinj hσ).symm_apply_apply x
  rw [R.diagonal_matrix j hD, h]

include hinj hσ in
theorem continuous_diagonalEquiv [TopologicalSpace Z] (hj : IsEmbedding j) :
    Continuous (R.diagonalEquiv j hD hinj hσ) := by
  apply hj.isInducing.continuous_iff.mpr
  apply R.embedding.isInducing.continuous_iff.mpr
  have hs : Continuous P.σ := Isometry.continuous (Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, P.iso])
  apply continuous_matrix
  intro k l
  simp only [Function.comp_apply, R.diagonalEquiv_matrix j hD hinj hσ]
  fin_cases k <;> fin_cases l
  · exact Units.continuous_val
  · exact continuous_const
  · exact continuous_const
  · change Continuous (fun x : Eˣ => (P.σ (x : E))⁻¹)
    simpa only [Function.comp_def, Units.val_inv_eq_inv_val, map_inv₀] using
      (hs.comp (Units.continuous_coe_inv (M := E)))

end Plane.Realized
end Langlands.Hecke.UnitaryCongruence
