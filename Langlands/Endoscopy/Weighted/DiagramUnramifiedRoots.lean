import Langlands.Endoscopy.Weighted.DiagramNormCharacter
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter

/-! # The adapted root data of an unramified diagram torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

/-- Unramified root characters and unit group and Lie denominators. -/
structure DiagramTransferRoots.UnitData (q : DiagramTransferRoots R) : Prop where
  character : ∀ i (z : R.rootField i), ‖z‖ = 1 → q.χ i z = 1
  group : ∀ i, ‖(q.a i : R.rootField i)‖ = 1
  lie : ∀ i, ‖(q.b i : R.rootField i)‖ = 1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

section
local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "ST" L:arg => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) S

set_option maxHeartbeats 600000 in
/-- If the torus splits over the maximal unramified extension, inertia fixes
its characters in every normal splitting field. -/
theorem inertia_fixes_character (hS : IsSplitTorus (ST U).toGrp)
    (hK : IsSplitTorus (ST K).toGrp) (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F)
    (c : characterLattice (ST K)) :
    characterLattice.galoisRepresentation F K S (σ.restrictNormal K) c = c := by
  have hres : σ.restrictNormal U = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap U Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact (mem_inertiaFixedField_iff F _).mp x.property σ hσ
  let e := characterTowerEquiv F K Ω S
  let f := characterLattice.baseChange (algebraBaseMap K Ω) (ST K)
  let e' := characterTowerEquiv F U Ω S
  have hinj := (hK.characterLattice_baseChange_bijective (algebraBaseMap K Ω) (ST K)).injective
  obtain ⟨d, hd⟩ := (hS.characterLattice_baseChange_bijective (algebraBaseMap U Ω) (ST U)).surjective
    (e' (e.symm (f c)))
  have hd' := congrArg e'.symm hd
  rw [LinearEquiv.symm_apply_apply] at hd'
  apply hinj
  apply e.symm.injective
  rw [characterLattice.towerExtension_restrictNormal (T := S) σ c, ← hd',
    ← characterLattice.towerExtension_restrictNormal (T := S) σ d, hres, map_one,
    Module.End.one_apply]

end

namespace DiagramRootChart
variable (R) [FiniteDimensional F K] {γ₀ : D'.X →+ Additive Kˣ}
  (hr : DiagramGroupRegular C γ₀)

include hr in
theorem no_reversal_of_unramified
    (hS : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
    (hsplit : IsSplitTorus (baseChanged F K S.toGrp)) (i : R.Index) : ¬R.InertiaSymmetric i := by
  rintro ⟨σ, hσ, hs⟩
  have h : R.Symmetric i := ⟨_, hs⟩
  apply h.involution_ne_one hr
  rw [h.reverses.involution_eq hs]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (R.mem_rootField_iff i x).mp x.property _ ((R.mem_stabilizer_iff i _).mp
    (inertia_fixes_character (S := S) hS hsplit σ hσ (R.character i)))

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

variable [CharZero F] [CharZero K] [IsUltrametricDist K]
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z) (ho : 2 < residueChar F)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp)

theorem unitData_iff (hperiod : ¬residueChar F ∣ T.n) :
    (R.transferRoots hr hK ho s ε).UnitData ↔ ∀ i, ¬R.InertiaSymmetric i := by
  let q := R.transferRoots hr hK ho s ε
  have hu (i : R.Index) : (q.factor i).trivialOnUnits ↔ ¬R.InertiaSymmetric i :=
    (R.normCharacters hr hK).trivialOnUnits_iff hK (spectral_residue_lt hK) ho _ _ _ _ i
  refine ⟨fun h i => (hu i).mp (h.character i), fun h => ?_⟩
  have hχ (i) := (hu i).mpr (h i)
  have hab (i) := R.transferRoots_units hr hK ho s ε hperiod i (hχ i)
  exact ⟨hχ, fun i => (hab i).1, fun i => (hab i).2⟩

theorem unitData_of_unramified (hperiod : ¬residueChar F ∣ T.n)
    (hS : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
    (hsplit : IsSplitTorus (baseChanged F K S.toGrp)) :
    (R.transferRoots hr hK ho s ε).UnitData :=
  (R.unitData_iff hr hK ho s ε hperiod).mpr (R.no_reversal_of_unramified hr hS hsplit)

end DiagramRootChart
end Langlands.Endoscopy.Weighted
