import Langlands.Endoscopy.Weighted.CoverCharts
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.Weighted.PinnedLogarithmProof
import Langlands.Endoscopy.Weighted.CentralizerHeightSide
import Langlands.Endoscopy.Weighted.DescentLeviTransport

/-! # Reading the Jordan decomposition from a geometric exponential pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] actualDescentPointTop

namespace CentralizerLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M N : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} (L : CentralizerLevi C) (f : N ⟶ L.R)

/-- Image of a representative in the Lie algebra of the connected centralizer. -/
def exponentialVector (Y : Space N) : Space P.D :=
  Lie.targetMapLinear (L.l ≫ L.p) F (Lie.targetMapLinear f F Y)

omit [CharZero F] in
theorem mapped_exponentialVector (Y : Space N) :
    Lie.targetMapLinear P.incl F (L.exponentialVector f Y) =
      Lie.targetMapLinear m F (Lie.targetMapLinear (f ≫ L.rM) F Y) := by
  have h : (L.l ≫ L.p) ≫ P.incl = L.rM ≫ m := (Category.assoc _ _ _).trans L.inLevi
  have he := congrArg (fun k => Lie.targetMapLinear k F (Lie.targetMapLinear f F Y)) h
  simp only [Lie.targetMapLinear_comp (L.l ≫ L.p) P.incl, Lie.targetMapLinear_comp L.rM m,
    LinearMap.comp_apply] at he
  rw [Lie.targetMapLinear_comp f L.rM]
  exact he

variable {Y : Space N} {u : rationalPoints M}
  (he : DiagramExpPair M (leviLieTransport (SeparableClosure F) (f ≫ L.rM) Y)
    (twistRationalMap F M u))

include he in
theorem ambient_pair :
    IsTopNilpotent G (Lie.targetMapLinear P.incl F (L.exponentialVector f Y)) ∧
    IsLieExponential G (Lie.targetMapLinear P.incl F (L.exponentialVector f Y))
      (rationalPoints.map m u) := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : Smooth M.X.hom := T.isConnectedReductive_levi.smooth
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  obtain ⟨hn, hexp, hb⟩ := (exponentialNaturality F G).1 M m
  have hbound := hb inferInstance T.isClosedSubgroup_hom T.bound
  obtain ⟨hnil, hu⟩ := ((diagramGeometricExp M inferInstance).2.2
    T.isConnectedReductive_levi hbound).1 (Lie.targetMapLinear (f ≫ L.rM) F Y) u |>.mp he
  rw [L.mapped_exponentialVector]
  exact ⟨hn _ hnil, hexp _ _ hu⟩

include he in
/-- The prime-to-residue-characteristic part fixes the ambient vector and
hence its unique exponential. This supplies the commuting relation. -/
theorem jordan_of_pair {δ : X} (hδ : δ = B.left (rationalPoints.map m u) P.point) :
    IsTwistedJordan (residueChar F) B j δ P.point (rationalPoints.map m u) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hn, hu⟩ := L.ambient_pair f he
  obtain ⟨huniq, htop⟩ := (localExponential F G T.isConnectedReductive_ambient T.bound).1 _ hn
  refine ⟨hδ, ?_, P.finite, htop _ hu⟩
  have hf : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  have hv : P.incl ≫ P.adjoint.hom = P.incl := hf.comp_eq
  have hv' := congrArg (fun k => Lie.targetMapLinear k F (L.exponentialVector f Y)) hv
  simp only [Lie.targetMapLinear_comp P.incl P.adjoint.hom, LinearMap.comp_apply] at hv'
  have ha := ((exponentialNaturality F G).1 G P.adjoint.hom).2.1 _ _ hu
  rw [hv'] at ha
  rw [B.right_eq_left_ad, ← P.mapEquiv_adjoint, rationalPoints.mapEquiv_apply, huniq.unique ha hu]

include he in
/-- Identify the subgroup logarithm by comparing both candidate
logarithms in the original group. -/
theorem log_of_pair :
    IsSubgroupLog P.incl (rationalPoints.map m u) (L.exponentialVector f Y) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hj := L.jordan_of_pair f he rfl
  have ha (x : rationalPoints G) :
      rationalPoints.map (Aut.of P.adjoint).asIso.hom x = B.ad P.point x := by
    change rationalPoints.map P.adjoint.hom x = _
    rw [← rationalPoints.mapEquiv_apply, P.mapEquiv_adjoint]
  have hf : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  obtain ⟨hc, _, _, _, _, ⟨Z, hz, -⟩, hall⟩ := (jordanLogarithm F G
    T.isConnectedReductive_ambient T.bound B i j P.realization _ _ _ hj
    (Aut.of P.adjoint) ha).2.2 _ _ hf
  have : IsClosedImmersion P.incl.hom.hom.left := hc
  have : Mono P.incl.hom.hom := Over.mono_of_mono_left _
  obtain ⟨hn, hexp, -⟩ := hall _ hz
  have hu := (localExponential F G T.isConnectedReductive_ambient T.bound).2 _ hj.unipotent
  have h : L.exponentialVector f Y = Z := Lie.targetMapLinear_injective P.incl F
    (hu.unique (L.ambient_pair f he) ⟨hn, hexp⟩)
  exact h.symm ▸ hz

end CentralizerLevi
end Langlands.Endoscopy.Weighted
