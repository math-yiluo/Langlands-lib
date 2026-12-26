import Langlands.Endoscopy.Tempered.SplitFiniteConeStatement
import Langlands.Endoscopy.Tempered.SplitPrincipalFamilyProof
import Langlands.Endoscopy.Generic.SplitLowerRankProof
import Langlands.Endoscopy.Generic.SplitNilpotentProof
import Langlands.Endoscopy.Generic.OrbitScalingProof
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Assembling the regular and lower terms of the nilpotent cone -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered HarmonicAnalysis
  HarmonicAnalysis.Distribution CyclicConjugacy
attribute [local instance] adjointAction
universe i
namespace NilCone
variable {b : Family} {n : ℕ} {F : Type} [Field F]

private theorem nil_iff (Z : lieSpace b n F) :
    IsNilpotent Z.val ↔ Z.val ^ size b n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨_,h⟩⟩
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa only [hc, Fintype.card_fin, map_pow, Polynomial.aeval_X] using Z.val.aeval_self_charpoly

private theorem dichotomy (Z : lieSpace b n F) (h : IsNilpotent Z.val) :
    (∀ k : ℕ, Z.val ^ k = 0 ↔ size b n ≤ k) ∨ LowerNilpotent Z := by
  by_cases hl : LowerNilpotent Z
  · exact Or.inr hl
  left
  intro k
  constructor
  · intro he
    by_contra! hk
    exact hl ⟨by omega,pow_eq_zero_of_le (by omega) he⟩
  · intro hk
    exact pow_eq_zero_of_le hk ((nil_iff Z).mp h)

/-- Finiteness of the set of all rational nilpotent orbits implies finiteness
of the set of orbits of points whose penultimate power vanishes. -/
theorem lower_finite
    (h : (Set.range (fun z : {z : lieSpace b n F // IsNilpotent z.val} =>
      orbit (points b n F) z.val)).Finite) :
    (Set.range (fun z : {z : lieSpace b n F // LowerNilpotent z} =>
      orbit (points b n F) z.val)).Finite := by
  apply h.subset
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨z.val,_,z.property.2⟩,rfl⟩

/-- The adjoint action of the group commutes with multiplication by field
scalars on the Lie algebra. -/
theorem commutes_smul (b : Family) (n : ℕ) (F : Type) [Field F] :
    SMulCommClass (points b n F) F (lieSpace b n F) where
  smul_comm g a z := by
    apply Subtype.ext
    change g.val.val * (a • z.val) * (g.val⁻¹).val = a • (g.val.val * z.val * (g.val⁻¹).val)
    rw [Matrix.mul_smul, Matrix.smul_mul]

section Cone
variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace G] [MulAction G Y] [ContinuousSMul G Y]

private theorem assemble {O : Type} [Fintype O] {I : Type i}
    (D : CharacterGerm.{i,0,0,0} I Y O) (N : Set Y) (hN : IsClosed N)
    (x : O → Y) (z : D.K → Y)
    (cover : ∀ y : Y, y ∈ N ↔ (∃ r, y ∈ orbit G (x r)) ∨ ∃ j, y ∈ orbit G (z j))
    (reg : ∀ r, Generic.OrbitSupport G (x r) (D.regular r))
    (low : ∀ j, Generic.OrbitSupport G (z j) (D.lower j))
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] : D.FiniteCone G N := by
  classical
  let s := Finset.univ.image (Sum.elim x z)
  have terms (y : Y) (hy : y ∈ s) : ∃ E : Distribution Y,
      E ∈ Set.range D.regular ∪ Set.range D.lower ∧ Generic.OrbitSupport G y E := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    cases r with
    | inl r => exact ⟨_,Or.inl ⟨r,rfl⟩,reg r⟩
    | inr j => exact ⟨_,Or.inr ⟨j,rfl⟩,low j⟩
  let L (y : Y) := if hy : y ∈ s then (terms y hy).choose else 0
  refine ⟨hN,s,L,?_,?_⟩
  · ext y
    rw [cover,Set.mem_iUnion]
    constructor
    · rintro (⟨r,h⟩|⟨j,h⟩)
      · exact ⟨x r,Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨.inl r,Finset.mem_univ _,rfl⟩,h⟩⟩
      · exact ⟨z j,Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨.inr j,Finset.mem_univ _,rfl⟩,h⟩⟩
    · rintro ⟨v,hv⟩
      obtain ⟨hv,h⟩ := Set.mem_iUnion.mp hv
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hv
      cases r with
      | inl r => exact Or.inl ⟨r,h⟩
      | inr j => exact Or.inr ⟨j,h⟩
  · intro y hy
    have he : L y ∈ Set.range D.regular ∪ Set.range D.lower ∧ Generic.OrbitSupport G y (L y) := by
      unfold L
      rw [dite_eq_left hy]
      exact (terms y hy).choose_spec
    refine ⟨he.1,?_,?_,he.2.2⟩
    · rw [← he.2.1]
      exact mem_supportedOn_support _
    · rw [he.2.1]
      exact subset_closure

end Cone

end NilCone
open NilCone

set_option maxHeartbeats 800000 in
/-- The principal family together with one quotient orbital distribution for
each lower nilpotent orbit forms a character germ on the finite nilpotent cone. -/
theorem splitFiniteCone : SplitFiniteConeStatement.{i} := by
  classical
  intro p _ K T F b n G Y X hx H _ _ _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν hfin hlow I
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : T2Space Y := t2Space_of_finiteDimensional F Y
  let _ : LocallyCompactSpace Y := locallyCompactSpace_of_finiteDimensional F Y
  let _ : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  let _ : SMulCommClass G F Y := commutes_smul b n F
  obtain ⟨hact,O,hO,r₀,A,h₀,hfirst,hall,hother,hA⟩ := splitPrincipalFamily T b n X hx dg dh ν hν
  let J := Set.range (fun z : {z : Y // LowerNilpotent z} => orbit G z.val)
  let _ : Fintype J := hfin.fintype
  let Z (j : J) := j.property.choose.val
  have hZ (j : J) : LowerNilpotent (Z j) := j.property.choose.property
  have hz (j : J) : orbit G (Z j) = j.val := j.property.choose_spec
  choose B hB using fun j : J => hlow (Z j) (hZ j)
  let d (j : J) := Module.finrank F (LinearMap.range
    ((LinearMap.mulLeft F (Z j).val - LinearMap.mulRight F (Z j).val).comp (lieSpace b n F).subtype))
  let D : CharacterGerm.{i,0,0,0} I Y O := {
    K := J
    regular := fun r => (A r).integral
    lower := B
    coeff := 0
    lowerCoeff := 0
    dim := 2 * n ^ 2
    lowerDim := d
    smaller := fun j => Generic.splitLowerRank F b n (Z j) (hZ j).1 (hZ j).2 }
  refine ⟨hact,O,hO,r₀,D,rfl,hfirst,?_,?_,fun r => (hA r).2.2.2.2.1,?_,?_⟩
  · intro r hr
    rw [← h₀]
    exact hother r₀ r (Ne.symm hr)
  · intro j
    obtain ⟨m,_,μ,_,_,he⟩ := hB j
    refine ⟨Z j,⟨_,(hZ j).2⟩,?_,m,μ,he⟩
    intro h
    have hzero := (power_eq_zero_iff h _).mpr (hZ j).2
    rw [← h₀] at hzero
    have := ((hA r₀).2.1 _).mp hzero
    have := (hZ j).1
    omega
  · intro j
    exact Generic.orbitScaling (F := F) (Z j) (B j) (d j) (hB j)
      (Generic.splitNilpotent F b n (Z j) ⟨_,(hZ j).2⟩)
  · have closed : IsClosed {z : Y | IsNilpotent z.val} := by
      simp only [nil_iff]
      exact isClosed_eq (continuous_subtype_val.pow _) continuous_const
    apply assemble D _ closed (fun r => (A r).x) Z
    · intro W
      constructor
      · intro h
        rcases dichotomy W h with hm|hl
        · exact Or.inl ((hall W).mp hm).exists
        · let j : J := ⟨orbit G W,⟨W,hl⟩,rfl⟩
          right
          refine ⟨j,?_⟩
          rw [hz]
          exact mem_orbit_self W
      · rintro (⟨r,h⟩|⟨j,h⟩)
        · exact ⟨_,(power_eq_zero_iff h _).mpr (((hA r).2.1 _).mpr le_rfl)⟩
        · exact ⟨_,(power_eq_zero_iff h _).mpr (hZ j).2⟩
    · intro r
      exact ⟨(hA r).2.2.2.1,(hA r).2.2.1⟩
    · intro j
      obtain ⟨m,hb,μ,⟨ms,bs,mm,ds,hh,hr,hμ⟩,hi,he⟩ := hB j
      obtain ⟨_,hinv,_,hs,_⟩ := orbitSupport G (Z j) dg ds μ hμ hi (B j) he
      exact ⟨hs,hinv⟩

end Langlands.Endoscopy.SplitBC
