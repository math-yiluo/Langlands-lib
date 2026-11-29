import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitSections
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylRepresentativeEquiv
import Langlands.Representation.Plancherel.FiniteSmoothFamilyTransport

/-! # The unitary coordinate change for a compact Weyl lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier
open scoped CategoryTheory.MonObj

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean

variable {p q : SemistandardSpectralIndex i} (m : LeviModel p) (m' : LeviModel q)

local instance coordinatesModelAffine : IsAffine m.scheme.X.left :=
  have := m.reductive.isAffineHom
  isAffine_of_isAffineHom m.scheme.X.hom

local instance coordinatesModelTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X

local notation "Indices(" m ")" => Fin (rationalImageRank (LeviModel.scheme m))
local notation "Torus(" m ")" => (Indices(m) → Circle)

omit [LocallyOfFiniteType G.X.hom] in
private theorem exists_unitaryCoordinatePoint (j : Indices(m)) :
    ∃ x : levi p, ∀ χ : unitaryUnramifiedCharacters m.normCharacters,
      (m.unitaryCoordinates χ j : ℂ) = (χ.val x : ℂ) := by
  obtain ⟨x, hx⟩ := rationalValuationImageProjection_surjective m.scheme
    ((rationalReductiveValuationBasis m.scheme m.reductive j).toMul)
  refine ⟨m.pointHomeomorph x, fun χ => ?_⟩
  let z := m.unitaryCoordinates χ
  rw [← m.unitaryCoordinates.symm_apply_apply χ]
  let := (rationalCharacterLattice F m.scheme m.reductive).2
  change (m.unitaryCoordinates (m.unitaryCoordinates.symm z) j : ℂ) =
    (rationalImageCharacterOfCoordinates m.scheme z
      (rationalValuationImageProjection m.scheme
        (m.pointHomeomorph.symm (m.pointHomeomorph x))) : ℂ)
  rw [m.unitaryCoordinates.apply_symm_apply, m.pointHomeomorph.symm_apply_apply, hx]
  exact congrArg (fun c : Circle => (c : ℂ))
    (rationalImageCharacterOfCoordinates_basis m.scheme z j).symm

private theorem exists_monomial_of_pullback
    (f : unitaryUnramifiedCharacters m.normCharacters →
      unitaryUnramifiedCharacters m'.normCharacters)
    (pullback : levi q → levi p)
    (hf : ∀ χ x, (f χ).val x = χ.val (pullback x)) :
    ∃ a : Indices(m') → Indices(m) → ℤ,
      (fun z => m'.unitaryCoordinates (f (m.unitaryCoordinates.symm z))) =
        finiteTorusMonomial a := by
  classical
  choose x hx using exists_unitaryCoordinatePoint m'
  choose a ha using fun j => m.unitaryCoordinates_hasLaurent (pullback (x j))
  refine ⟨a, funext fun z => funext fun j => Circle.ext ?_⟩
  calc
    _ = ((f (m.unitaryCoordinates.symm z)).val (x j) : ℂ) := hx j _
    _ = ((m.unitaryCoordinates.symm z).val (pullback (x j)) : ℂ) :=
      congrArg (fun w : ℂˣ => (w : ℂ)) (hf (m.unitaryCoordinates.symm z) (x j))
    _ = torusCharacter (a j) z := ha j z
    _ = ((finiteTorusMonomial a z) j : ℂ) := by
      rw [torusCharacter]
      exact (map_prod Circle.coeHom (fun k => z k ^ a j k) Finset.univ).symm

variable (hP : torusCentralizer i ≤ p.levi) (K : OpenSubgroup (rationalPoints G))
  (n : CompactLift (p := p) (q := q) hP K)

/-- The coordinate change induced by pullback along the compact Weyl lift. -/
abbrev conjugateUnitaryCoordinates : Torus(m) ≃ₜ* Torus(m') :=
  (m.unitaryCoordinates.symm.trans (conjugateCharacterEquiv hP K n m m')).trans
    m'.unitaryCoordinates

theorem conjugateCharacterEquiv_eval
    (χ : unitaryUnramifiedCharacters m.normCharacters) (x : levi q) :
    (conjugateCharacterEquiv hP K n m m' χ).val x = χ.val (leviPullback hP K n x) :=
  (congrArg (fun w => w.val x) (conjugateCharacterEquiv_apply hP K n m m' χ)).trans
    (conjugateCharacter_apply hP K n m m' χ x)

private theorem conjugateCharacterEquiv_symm_eval
    (χ : unitaryUnramifiedCharacters m'.normCharacters) (x : levi p) :
    ((conjugateCharacterEquiv hP K n m m').symm χ).val x =
      χ.val ((leviPullback hP K n).symm x) := by
  have h := conjugateCharacterEquiv_eval m m' hP K n
    ((conjugateCharacterEquiv hP K n m m').symm χ) ((leviPullback hP K n).symm x)
  simpa only [ContinuousMulEquiv.apply_symm_apply] using h.symm

variable (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)) (z : Torus(m'))

set_option hygiene false in
local notation "A" => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv ((conjugateUnitaryCoordinates m m' hP K n).symm z)
set_option hygiene false in
local notation "Aᶜ" => conjugateRepresentative hP K n m m' π A
set_option hygiene false in
local notation "A'" => unitaryOrbitParameterRepresentative m'.normCharacters (conjugateBase hP K n π)
  m'.unitaryCoordinates.toMulEquiv z
set_option hygiene false in
local notation "ρ" => (Langlands.twist
  (m.unitaryCoordinates.symm ((conjugateUnitaryCoordinates m m' hP K n).symm z)).val.toMonoidHom
  π.obj.representation).comp (leviPullback hP K n).toMonoidHom
set_option hygiene false in
local notation "ρ'" => Langlands.twist (m'.unitaryCoordinates.symm z).val.toMonoidHom
  (conjugateBase hP K n π).obj.representation

private theorem conjugateParameter_representation : ρ = ρ' := by
  let f := conjugateCharacterEquiv hP K n m m'
  let w := m'.unitaryCoordinates.symm z
  have hchar (x : levi q) : (f.symm w).val (leviPullback hP K n x) = w.val x :=
    (conjugateCharacterEquiv_eval m m' hP K n (f.symm w) x).symm.trans
      (congrArg (fun a => a.val x) (f.apply_symm_apply w))
  have hrep : (Langlands.twist (f.symm w).val.toMonoidHom π.obj.representation).comp
        (leviPullback hP K n).toMonoidHom =
      Langlands.twist w.val.toMonoidHom (conjugateBase hP K n π).obj.representation := by
    apply MonoidHom.ext
    intro x
    exact congrArg (fun a : ℂˣ => (a : ℂ) • π.obj.representation (leviPullback hP K n x))
      (hchar x)
  have hcoord : m.unitaryCoordinates.symm
      ((conjugateUnitaryCoordinates m m' hP K n).symm z) = f.symm w :=
    m.unitaryCoordinates.symm_apply_apply _
  rw [hcoord]
  exact hrep

/-- Conjugation sends the literal twist at the source coordinate to the
literal twist at its conjugate coordinate. -/
theorem conjugateRepresentative_parameter : Aᶜ = A' := by
  apply Subtype.ext
  apply ObjectProperty.FullSubcategory.ext
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg Rep.of (conjugateParameter_representation m m' hP K n π z)

set_option maxHeartbeats 650000 in
/-- The identity vector map compares the conjugate source twist with the
literal target twist at the corresponding coordinate. -/
def conjugateParameterInducingEquiv :
    (Aᶜ).val.obj.representation.Equiv (A').val.obj.representation := by
  have e : Representation.Equiv ρ ρ' :=
    Langlands.equivOfRepresentationEq (conjugateParameter_representation m m' hP K n π z)
  exact e

/-- Reading a finite smooth family in the conjugate coordinates preserves
and reflects its smoothness. -/
theorem mem_finiteSmoothFamilies_conjugateUnitaryCoordinates_iff
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (R : Torus(m) → V) :
    R ∘ (conjugateUnitaryCoordinates m m' hP K n).symm ∈ finiteSmoothFamilies (Indices(m')) V ↔
      R ∈ finiteSmoothFamilies (Indices(m)) V := by
  let c := conjugateUnitaryCoordinates m m' hP K n
  obtain ⟨a, ha⟩ : ∃ a : Indices(m') → Indices(m) → ℤ, ⇑c = finiteTorusMonomial a :=
    exists_monomial_of_pullback m m' (conjugateCharacterEquiv hP K n m m')
      (leviPullback hP K n) (conjugateCharacterEquiv_eval m m' hP K n)
  obtain ⟨b, hb⟩ : ∃ b : Indices(m) → Indices(m') → ℤ, ⇑c.symm = finiteTorusMonomial b :=
    exists_monomial_of_pullback m' m (conjugateCharacterEquiv hP K n m m').symm
      (leviPullback hP K n).symm (conjugateCharacterEquiv_symm_eval m m' hP K n)
  change R ∘ c.symm ∈ _ ↔ R ∈ _
  constructor
  · intro hR
    have h := mem_finiteSmoothFamilies_comp_monomial hR a
    rw [← ha] at h
    have hcancel : (R ∘ c.symm) ∘ c = R :=
      funext fun z => congrArg R (c.symm_apply_apply z)
    rwa [hcancel] at h
  · intro hR
    rw [hb]
    exact mem_finiteSmoothFamilies_comp_monomial hR b

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylOrbits
