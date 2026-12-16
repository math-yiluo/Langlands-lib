import Langlands.Representation.Hecke.UnitaryRankOne
import Langlands.Representation.Hecke.RenardIwahoriHeckeEscapeProof
import Langlands.BruhatTits.SpecialCompact.ValidTorusRebasingProof
import Langlands.BruhatTits.SpecialCompact.AvailableCompactCore
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.GroupScheme.Rational.RootFactorPairConsequences

/-! # From a rank-one special vertex and diagonal representatives to support escape -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke.UnitaryCongruence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [ProperSpace E]

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- The geometric input used for the comparison with the integral subgroup. -/
def HasRootVertex (D : KPBuildingDatum G) (a : characterLattice D.base.S) : Prop :=
  ∀ u : rationalPoints G, u ∈ (RelativeRoot.subgroup D.base.i a).carrier (Over.mk (𝟙 _)) → u ≠ 1 →
    ∃ x : D.base.Apartment, D.base.apartment.IsSpecialApartmentVertex x ∧
      u ∈ D.base.apartment.specialCompactSubgroup x ∧
      ∃ p, RelativeRoot.IsOppositeFactorPair D.base.i a u p ∧
        p.1 ∈ D.base.apartment.specialCompactSubgroup x ∧
        p.2 ∈ D.base.apartment.specialCompactSubgroup x

set_option maxHeartbeats 800000 in
theorem integral_special (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    {ν : cocharacterLattice D.base.S} {a : characterLattice D.base.S}
    (C : Chamber D.base.i ν a) (hv : HasRootVertex D a)
    (P : Plane E (rationalPoints G))
    (R : P.Realized (standardLeviPoints D.base.i ν ∅) (standardUnipotentPoints D.base.i ν ∅)
      (standardOppositeUnipotentPoints D.base.i ν ∅)) :
    ∃ x : D.base.Apartment, D.base.apartment.IsSpecialApartmentVertex x ∧
      D.base.apartment.specialCompactSubgroup x = P.integral := by
  have hi := D.base.isMaximalSplitTorus
  have hG := D.base.isConnectedReductive
  obtain ⟨u,he⟩ := (R.unipotents P.skew).1
  have hu : u ∈ (RelativeRoot.subgroup D.base.i a).carrier (Over.mk (𝟙 _)) := by
    rw [C.root_eq hG hi]
    exact (R.upper u).mpr ⟨_,he⟩
  have hu1 : u ≠ 1 := by
    rintro rfl
    have h := congrArg (fun m => m 0 1) he
    have hi0 : P.i ≠ 0 := norm_ne_zero_iff.mp (by rw [P.norm_i]; exact one_ne_zero)
    simp [Ne.symm hi0] at h
  obtain ⟨x,hx,hux,p,hp,hpx,_⟩ := hv u hu hu1
  refine ⟨x,hx,?_⟩
  have ha : a ∈ relativeRoots D.base.i := by rw [C.roots]; simp
  let m : normalizerPoints D.base.i := ⟨p.1 * u * p.2, hp.2.2⟩
  have hn : weylAction D.base.i m a = -a :=
    hp.weylAction_eq_neg D.base.i hi.isSplitSubtorus.1 ha.1 hu hu1
  have hma : weylAction D.base.i m⁻¹ (-a) = a := by
    rw [← hn, map_inv]
    exact (weylAction D.base.i m).symm_apply_apply a
  have hmneg : weylAction D.base.i m⁻¹ a = -a := by
    simpa only [map_neg, neg_neg] using congrArg (fun z => -z) hma
  have hconj : m.val⁻¹ * u * m.val ∈
      (RelativeRoot.subgroup D.base.i (-a)).carrier (Over.mk (𝟙 _)) := by
    simpa only [G.constantPoint_self, Subgroup.coe_inv, inv_inv, hmneg] using
      RelativeRoot.normalizer_conj_mem D.base.i a m⁻¹ hu
  have hl : (RelativeRoot.subgroup D.base.i (-a)).carrier (Over.mk (𝟙 _)) =
      standardOppositeUnipotentPoints D.base.i ν ∅ := by
    rw [C.reverse.root_eq hG hi, standardOppositeUnipotentPoints, Set.image_empty]
  obtain ⟨t,ht,het⟩ := R.opposite_unit he (hl ▸ hp.1) (hl ▸ hp.2.1) (hl ▸ hconj)
  exact R.eq_integral (availableCompactCore D hD ν C.generic x hx).2.1.2.2 hux hpx he ht het

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}

/-- Support escape for one chamber-compatible transversal in the centralizer datum. -/
def Escaping (ν : cocharacterLattice S) (P : Plane E (rationalPoints G))
    (Z : CentralizerDatum i) : Prop :=
  let dom := dominantCentralizer i ν Z.s Z.bijective
  let Cplus : Set (rationalPoints Z.Z) := (C0 S Z.s : Set _) ∩ dom
  let j := rationalPoints.map Z.j
  ∃ T₀ : Set (rationalPoints Z.Z), IsChamberCompatibleTransversal Z.s
      (positiveRelativeRoots i ν) dom T₀ ∧ 1 ∈ T₀ ∧
    ∀ T : Set (rationalPoints G), IsCompact T →
      ∃ p ∈ j '' (Cplus * T₀), ∃ q ∈ j '' (Cplus * T₀), ∃ k ∈ P.level,
        p * k * q ∉ (P.level : Set (rationalPoints G)) * (j '' Cplus) * T

set_option maxHeartbeats 1200000 in
theorem refute (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν : cocharacterLattice S} {a : characterLattice S} (C : Chamber i ν a)
    (P : Plane E (rationalPoints G))
    (R : P.Realized (standardLeviPoints i ν ∅) (standardUnipotentPoints i ν ∅)
      (standardOppositeUnipotentPoints i ν ∅))
    (hs : ∀ ζ : cocharacterLattice S, 0 ≤ latticePairing S a ζ → ∃ t : E,
      P.σ t = t ∧ ‖t‖ ≤ 1 ∧ t ≠ 0 ∧ P.M (rationalPoints.map i
        (CocharacterUniformizer.latticeSection F S (.ofAdd ζ))) = !![t,0;0,t⁻¹])
    (hv : ∀ D : KPBuildingDatum G, D.SatisfiesGroupAxioms →
      ∀ b, relativeRoots D.base.i = {b,-b} → HasRootVertex D b)
    (ht : ∀ Z : CentralizerDatum i, Escaping ν P Z) :
    ¬ RenardIwahoriHeckeSubalgebraFinitenessStatement.{u} := by
  obtain ⟨𝔅₀,h𝔅₀⟩ := bruhatTitsAvailability.{u}
  obtain ⟨𝔅,h𝔅,hS,hB⟩ := validAssignmentTorusRebasing 𝔅₀ h𝔅₀ F G hG S i hi
  subst S
  obtain rfl := eq_of_heq hB
  have := hG.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : T2Space (rationalPoints G) := R.embedding.t2Space
  let : T2Space F := BruhatTits.localField_t2Space F
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : MeasurableSpace (rationalPoints G) := borel _
  let : BorelSpace (rationalPoints G) := ⟨rfl⟩
  have hav : 𝔅.IsAvailableFor F G hG := h𝔅 F G hG
  let D := 𝔅.datum F G hG
  obtain ⟨x,hx,he⟩ := integral_special D hav.groupAxioms C (hv D hav.groupAxioms a C.roots) P R
  have hle : P.level ≤ D.base.apartment.specialCompactSubgroup x := he.symm ▸ P.level_le_integral
  have hnorm : ∀ g ∈ D.base.apartment.specialCompactSubgroup x, ∀ k ∈ P.level,
      g * k * g⁻¹ ∈ P.level := by
    rw [he]
    exact fun _ hg _ hk => P.conj_mem hg hk
  obtain ⟨T₀,hT₀,h1,hesc⟩ := ht D.base.centralizer
  exact (renardIwahoriHeckeEscape F G hG 𝔅 hav ν C.generic x hx R.openLevel R.compact_level
    hle hnorm (C.basis hG hi P R hs) T₀ hT₀ h1 Measure.haar hesc).2.2.2.2.2

end Langlands.Hecke.UnitaryCongruence
