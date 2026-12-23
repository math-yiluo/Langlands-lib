import Langlands.Endoscopy.CoTempered.RationalConcentration
import Langlands.Endoscopy.CoTempered.RationalRestrictionRank
import Langlands.Representation.Aubert.General.RationalJacquetRank
import Langlands.Representation.Aubert.General.TerminalLinear

/-! # Concentration across support categories of the same rank -/

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v w

namespace Langlands.Aubert.General.Complex.ParabolicFamily
open SmoothRep
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {G : Type u} [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (C : ParabolicFamily ι G) {I : Type w} [Fintype I] [DecidableEq I]
    {P : I → ObjectProperty (SmoothRep.{0,u,max u v} ℂ G)}
    (hP : Renard.IsCategoryDecomposition P) (A : SmoothRep.{0,u,max u v} ℂ G)

local notation "dm" => degreeMap C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "diff" => differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "bd" => boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "proj" => terminalProjection C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "T" => terminalFunctor C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono

/-- Project a degree onto the quotient by boundaries in a specified block. -/
def blockTerminal (k : ℕ) (q : I) :
    degreeObject C.P C.M C.U C.dec C.closed A k ⟶ (T k).obj (blockObject hP q A) :=
  ofHom ((proj (blockObject hP q A) k).comp (dm (blockProj hP q A) k))

/-- All the block quotients together detect boundaries, even at degrees
where the complex need not be exact. -/
theorem mem_boundary_iff (k : ℕ) (x : Degree C.P C.M C.U C.dec C.closed A k) :
    x ∈ bd A k ↔ ∀ q, hom (C.blockTerminal hP A k q) x = 0 := by
  constructor
  · intro hx q
    have hy := boundary_map_le C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
      (blockProj hP q A) k hx
    rw [← terminalProjection_ker] at hy
    exact hy
  · intro hx
    rw [← terminalProjection_ker]
    exact map_blockProj_jointlyInjective hP (T k) A (proj A k x) hx

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [Fintype I] in
private theorem proj_zero {q : I} (h : blockIn hP q A = 0) :
    blockProj hP q A = 0 := by
  calc
    blockProj hP q A = blockProj hP q A ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = 0 := by rw [← blockIn_proj hP q A, h, Limits.zero_comp, Limits.comp_zero]

theorem concentrated_of_blocks (m : ℕ)
    (adm : ∀ k, IsAdmissible (degreeRepresentation C.P C.M C.U C.dec C.closed A k))
    (blocks : ∀ q, blockIn hP q A = 0 ∨ C.Concentrated (blockObject hP q A) m) :
    C.Concentrated A m := by
  refine ⟨adm, ?_, ?_⟩
  · intro k hk
    apply le_antisymm
    · intro x hx
      have hx' : diff A k x = 0 := hx
      apply (C.mem_boundary_iff hP A k x).mpr
      intro q
      rcases blocks q with h | h
      · change hom ((T k).map (blockProj hP q A)) (proj A k x) = 0
        rw [proj_zero hP A h, Functor.map_zero]
        rfl
      · have hy : dm (blockProj hP q A) k x ∈ bd (blockObject hP q A) k := by
          rw [← h.exact_below k hk]
          change diff (blockObject hP q A) k (dm (blockProj hP q A) k x) = 0
          rw [← degreeMap_differential_apply, hx', map_zero]
        rw [← terminalProjection_ker] at hy
        exact hy
    · exact fun _ hx => differential_of_boundary C.P C.M C.U C.dec C.closed C.unimod
        C.anti C.mono A k hx
  · intro s hs
    let F := inductionJacquetFunctor.{u,v} (C.dec s) (C.closed s)
    change Subsingleton (F.obj A)
    refine ⟨fun x y => sub_eq_zero.mp (map_blockProj_jointlyInjective hP F A (x - y) ?_)⟩
    intro q
    rcases blocks q with h | h
    · rw [proj_zero hP A h, F.map_zero]
      rfl
    · let _ : Subsingleton (F.obj (blockObject hP q A)) := h.vanish s hs
      exact Subsingleton.elim _ _

end Langlands.Aubert.General.Complex.ParabolicFamily

namespace Langlands.Endoscopy
open scoped CategoryTheory.MonObj Classical
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart

/-- Several association classes may occur. Only the common rank matters. -/
theorem concentrated_of_rank (R : RationalChart F) (t : ℕ)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ R.X) (ha : A.HasFiniteLength)
    (hr : R.rankProperty.{u,v} t A) :
    R.removed.Concentrated.{u,max (u+1) v} A (Fintype.card R.Roots - t) := by
  let hP := rationalAubertDecomposition.{u,v} R.reductive R.i R.ν R.maximal R.generic
  apply R.removed.concentrated_of_blocks.{u,max (u+1) v} hP
  · intro k
    have hl := SharpClassFormula.degree_hasFiniteLength.{u,u,max (u+1) v}
      (parabolic R.i R.ν) (levi R.i R.ν) (unipotent R.i R.ν)
      (isSemidirectDecomposition_of_standardCocharacterStatement R.i R.ν
        standardCocharacter R.reductive R.maximal R.generic)
      (canonicalStandardUnipotent_isClosed R.reductive R.i R.ν R.maximal R.generic)
      (canonicalStandardParabolicFiniteLength.{u,v} R.reductive R.i R.ν R.maximal R.generic
        dynamicInductionFiniteLength dynamicJacquetFiniteLength) A ha k
    exact rationalPointsFiniteLengthAdmissible.{u,max (u+1) v} F R.G R.reductive _ hl
  · intro q
    by_cases h : q.out.card = t
    · right
      rw [← h]
      exact R.concentrated q.out _ ⟨SmoothRep.blockFunctor_preservesFiniteLength hP q A ha,
        SmoothRep.blockObject_mem hP q A⟩
    · left
      exact rationalAubertSupport_hom_zero R.reductive R.i R.ν R.maximal R.generic q.out t h _
        (SmoothRep.blockObject_mem hP q A) A hr _

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization

variable {G : Type u} [Group G] [TopologicalSpace G] {K : Subgroup G}
    [LocallyCompactSpace K] [NonarchimedeanGroup K] {D : IndexTwo K}
    {E : RationalRealization F K} {C : D.TerminalData E.chart.Roots}

theorem Matches.exactTerminal_of_rank (m : E.Matches C.family) {t : ℕ}
    {A : SmoothRep.{0,u,max (u+1) v} ℂ G} (h : E.restrictionRank.{u,v} t A) :
    ComponentEuler.ExactTerminal.{u,max (u+1) v,u} C A (Fintype.card E.chart.Roots - t) :=
  ComponentEuler.exactTerminal_of_chart.{u,max (u+1) v} C m.familyChart A
    (E.chart.concentrated_of_rank t _
      (SmoothRep.pullbackFunctor_preservesFiniteLength E.equiv _ h.1) h.2)

end CoTempered.RationalRealization
end Langlands.Endoscopy
