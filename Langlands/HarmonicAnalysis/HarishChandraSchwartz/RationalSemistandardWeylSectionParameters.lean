import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylOrbits
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModelSmoothComparisonProof
import Langlands.Representation.Plancherel.ActualConjugateLeviTwist

/-! # Torus parameters of the actual Weyl conjugation of semistandard orbits -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open Langlands.HarmonicAnalysis.TorusFourier

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits

section Reflect

variable {H : Type u} [Group H] [TopologicalSpace H] {M N : Subgroup H}

/-- An intertwining equivalence of pullbacks along a topological group
isomorphism is an intertwining equivalence of the original representations. -/
def pullbackReflectEquiv (f : N ≃ₜ* M) {A B : SmoothRep.{0, u, uV} ℂ M}
    (E : (SmoothRep.pullback f A).representation.Equiv (SmoothRep.pullback f B).representation) :
    A.representation.Equiv B.representation where
  toLinearEquiv := E.toLinearEquiv
  isIntertwining' x := by
    have h := E.isIntertwining' (f.symm x)
    change E.toLinearEquiv.toLinearMap ∘ₗ A.representation (f (f.symm x)) =
      B.representation (f (f.symm x)) ∘ₗ E.toLinearEquiv.toLinearMap at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h

end Reflect

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (hP : torusCentralizer i ≤ p.levi)
  (K : OpenSubgroup (rationalPoints G))
  (n : CompactLift (p := p) (q := q) hP K)
  (m : LeviModel p) (m' : LeviModel q)

set_option hygiene false in
local notation "g" => (n.val : rationalPoints G)

local instance parameterSourceAffine : IsAffine m.scheme.X.left :=
  have := m.reductive.isAffineHom
  isAffine_of_isAffineHom m.scheme.X.hom
local instance parameterTargetAffine : IsAffine m'.scheme.X.left :=
  have := m'.reductive.isAffineHom
  isAffine_of_isAffineHom m'.scheme.X.hom
local instance parameterSourceTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X
local instance parameterTargetTopology : TopologicalSpace (rationalPoints m'.scheme) :=
  rationalPointTopology F m'.scheme.X

/-- The forward parameter-model map is literal conjugation. -/
theorem pointHomeomorph_parameterIso_hom (x : rationalPoints m.scheme) :
    m'.pointHomeomorph (rationalPoints.map (parameterIso hP K n m m').hom x) =
      (leviPullback hP K n).symm (m.pointHomeomorph x) := by
  apply Subtype.ext
  change (x ≫ (parameterIso hP K n m m').hom.hom.hom) ≫ m'.inclusion.hom.hom =
    g * (x ≫ m.inclusion.hom.hom) * g⁻¹
  rw [parameterIso, SubgroupFunctor.IsRepresentedBy.isoOfComap_hom_points, comp_innerIso_hom,
    constantPoint_self]

/-- The inverse unitary character transport, through the forward parameter-model
map. -/
def conjugateCharacterInv : unitaryUnramifiedCharacters m'.normCharacters →ₜ*
    unitaryUnramifiedCharacters m.normCharacters :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (unitaryUnramifiedCharactersHomeomorph m.pointHomeomorph
        (fun a => (rationalNormCharacters m.scheme a).toMul))).comp
    ((rationalUnitaryUnramifiedCharacterRestrict (parameterIso hP K n m m').hom).comp
      (ContinuousMonoidHom.toContinuousMonoidHom
        (unitaryUnramifiedCharactersHomeomorph m'.pointHomeomorph
          (fun a => (rationalNormCharacters m'.scheme a).toMul)).symm))

/-- The inverse transport is pullback along literal conjugation. -/
theorem conjugateCharacterInv_apply (z : unitaryUnramifiedCharacters m'.normCharacters)
    (x : levi p) :
    (conjugateCharacterInv hP K n m m' z).val x = z.val ((leviPullback hP K n).symm x) := by
  let y := m.pointHomeomorph.symm x
  change z.val (m'.pointHomeomorph (rationalPoints.map (parameterIso hP K n m m').hom y)) = _
  exact congrArg z.val ((pointHomeomorph_parameterIso_hom hP K n m m' y).trans
    (congrArg (leviPullback hP K n).symm (m.pointHomeomorph.apply_symm_apply x)))

theorem conjugateCharacter_conjugateCharacterInv
    (z : unitaryUnramifiedCharacters m'.normCharacters) :
    conjugateCharacter hP K n m m' (conjugateCharacterInv hP K n m m' z) = z := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rw [conjugateCharacter_apply, conjugateCharacterInv_apply, ContinuousMulEquiv.symm_apply_apply]

theorem conjugateCharacterInv_conjugateCharacter
    (z : unitaryUnramifiedCharacters m.normCharacters) :
    conjugateCharacterInv hP K n m m' (conjugateCharacter hP K n m m' z) = z := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rw [conjugateCharacterInv_apply, conjugateCharacter_apply, ContinuousMulEquiv.apply_symm_apply]

omit [LocallyOfFiniteType G.X.hom] in
/-- Each canonical coordinate is evaluation at a lift of a valuation basis
vector to the literal Levi subgroup. -/
theorem exists_unitaryCoordinatePoint (j : Fin (rationalImageRank m.scheme)) :
    ∃ x : levi p, ∀ χ : unitaryUnramifiedCharacters m.normCharacters,
      (m.unitaryCoordinates χ j : ℂ) = (χ.val x : ℂ) := by
  obtain ⟨x, hx⟩ := rationalValuationImageProjection_surjective m.scheme
    ((rationalReductiveValuationBasis m.scheme m.reductive j).toMul)
  refine ⟨m.pointHomeomorph x, fun χ => ?_⟩
  let z := m.unitaryCoordinates χ
  have hχ := m.unitaryCoordinates.symm_apply_apply χ
  rw [← hχ]
  let := (rationalCharacterLattice F m.scheme m.reductive).2
  change (m.unitaryCoordinates (m.unitaryCoordinates.symm z) j : ℂ) =
    (rationalImageCharacterOfCoordinates m.scheme z
      (rationalValuationImageProjection m.scheme
        (m.pointHomeomorph.symm (m.pointHomeomorph x))) : ℂ)
  rw [m.unitaryCoordinates.apply_symm_apply, m.pointHomeomorph.symm_apply_apply, hx]
  exact congrArg (fun c : Circle => (c : ℂ))
    (rationalImageCharacterOfCoordinates_basis m.scheme z j).symm

/-- The source torus coordinate whose conjugate character has the given target
torus coordinate. -/
def parameterChange (z : Fin (rationalImageRank m'.scheme) → Circle) :
    Fin (rationalImageRank m.scheme) → Circle :=
  m.unitaryCoordinates (conjugateCharacterInv hP K n m m' (m'.unitaryCoordinates.symm z))

/-- The parameter change is an integer torus monomial. -/
theorem parameterChange_eq_monomial :
    ∃ a : Fin (rationalImageRank m.scheme) → Fin (rationalImageRank m'.scheme) → ℤ,
      parameterChange hP K n m m' = finiteTorusMonomial a := by
  classical
  choose x hx using exists_unitaryCoordinatePoint m
  choose a ha using fun j => m'.unitaryCoordinates_hasLaurent ((leviPullback hP K n).symm (x j))
  refine ⟨a, funext fun z => funext fun j => Circle.ext ?_⟩
  calc
    _ = ((conjugateCharacterInv hP K n m m' (m'.unitaryCoordinates.symm z)).val (x j) : ℂ) :=
      hx j _
    _ = ((m'.unitaryCoordinates.symm z).val ((leviPullback hP K n).symm (x j)) : ℂ) := by
      rw [conjugateCharacterInv_apply]
    _ = torusCharacter (a j) z := ha j z
    _ = ((finiteTorusMonomial a z) j : ℂ) := by
      rw [torusCharacter]
      exact (map_prod Circle.coeHom (fun k => z k ^ a j k) Finset.univ).symm

/-- The parameter change preserves finite smooth families. -/
theorem comp_parameterChange_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : (Fin (rationalImageRank m.scheme) → Circle) → V}
    (hf : f ∈ finiteSmoothFamilies _ V) :
    f ∘ parameterChange hP K n m m' ∈ finiteSmoothFamilies _ V := by
  obtain ⟨a, ha⟩ := parameterChange_eq_monomial hP K n m m'
  rw [ha]
  exact mem_finiteSmoothFamilies_comp_monomial hf a

/-- The conjugate character of the changed parameter is the target parameter. -/
theorem conjugateCharacter_parameterChange (z : Fin (rationalImageRank m'.scheme) → Circle) :
    conjugateCharacter hP K n m m'
        (m.unitaryCoordinates.toMulEquiv.symm (parameterChange hP K n m m' z)) =
      m'.unitaryCoordinates.toMulEquiv.symm z := by
  change conjugateCharacter hP K n m m' (m.unitaryCoordinates.symm (m.unitaryCoordinates
    (conjugateCharacterInv hP K n m m' (m'.unitaryCoordinates.symm z)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply, conjugateCharacter_conjugateCharacterInv]
  rfl

variable (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

/-- The conjugate of the source representative at the changed parameter and
the target representative at the given parameter have the same carrier. -/
def parameterChangeEquiv (z : Fin (rationalImageRank m'.scheme) → Circle) :
    (conjugateRepresentative hP K n m m' π (unitaryOrbitParameterRepresentative m.normCharacters
        π m.unitaryCoordinates.toMulEquiv (parameterChange hP K n m m' z))).val.obj.representation.Equiv
      (unitaryOrbitParameterRepresentative m'.normCharacters (conjugateBase hP K n π)
        m'.unitaryCoordinates.toMulEquiv z).val.obj.representation :=
  ActualConjugateLeviTwist.pullbackTwistEquiv (leviPullback hP K n) π.obj _ _
    (unramifiedCharacter_isOpen_ker _ _) (unramifiedCharacter_isOpen_ker _ _) (fun x => by
    have h := congrArg (fun χ => χ.val x) (conjugateCharacter_parameterChange hP K n m m' z)
    simp only [conjugateCharacter_apply] at h
    exact congrArg (fun u : ℂˣ => u) h.symm)

/-- Every representative of the conjugate orbit is reached, up to an actual
inducing equivalence, by the conjugate of a source representative. -/
theorem conjugateRepresentative_cover
    (B : UnitaryOrbitRepresentative m'.normCharacters (conjugateBase hP K n π)) :
    ∃ A : UnitaryOrbitRepresentative m.normCharacters π,
      Nonempty ((conjugateRepresentative hP K n m m' π A).val.obj.representation.Equiv
        B.val.obj.representation) := by
  obtain ⟨ζ, hζ⟩ := B.property
  let z' := m'.unitaryCoordinates.toMulEquiv ζ
  refine ⟨unitaryOrbitParameterRepresentative m.normCharacters π m.unitaryCoordinates.toMulEquiv
    (parameterChange hP K n m m' z'), ?_⟩
  have hz : unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z' =
      unitaryUnramifiedInclusion m'.normCharacters ζ := by
    change unitaryUnramifiedInclusion m'.normCharacters
      (m'.unitaryCoordinates.toMulEquiv.symm (m'.unitaryCoordinates.toMulEquiv ζ)) = _
    rw [MulEquiv.symm_apply_apply]
  have hζ' : SmoothDualClass.twist
      (unitaryTorusParameter m'.normCharacters m'.unitaryCoordinates.toMulEquiv z').val.toMonoidHom
      (unramifiedCharacter_isOpen_ker _ _)
      (Quotient.mk _ (conjugateBase hP K n π) :
        SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi q)) = Quotient.mk _ B.val := by
    rw [hz]
    exact hζ
  obtain ⟨e⟩ := Quotient.exact hζ'
  exact ⟨(parameterChangeEquiv hP K n m m' π z').trans
    (SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ) (G := levi q)).ι.mapIso e))⟩

/-- Conjugation of representatives reflects actual inducing equivalences. -/
theorem conjugateRepresentative_reflect (A B : UnitaryOrbitRepresentative m.normCharacters π)
    (E : (conjugateRepresentative hP K n m m' π A).val.obj.representation.Equiv
      (conjugateRepresentative hP K n m m' π B).val.obj.representation) :
    Nonempty (A.val.obj.representation.Equiv B.val.obj.representation) :=
  ⟨pullbackReflectEquiv (leviPullback hP K n) E⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits
