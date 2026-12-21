import Langlands.Endoscopy.Classification.AubertMatching
import Langlands.Endoscopy.Classification.AubertReplete

/-! # Common rational matching data at the two packet keys -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer HarmonicAnalysis TraceFormula
universe m n m' n' u v w i g r o a b d l
namespace PrincipalCuts

section Separation
variable {A : LocalGroup.{m}} {B : LocalGroup.{n}} {θ : MulAut A.X}
    {A' : LocalGroup.{m'}} {B' : LocalGroup.{n'}} {θ' : MulAut A'.X}
    (C : OrbitChart A A' θ θ') (J : OrbitChart B B' 1 1)

private theorem pull_conj {x y z : A.X}
    (h : twistedConj θ'.toMonoidHom (C.e x) (C.e y) = C.e z) :
    twistedConj θ.toMonoidHom x y = z := by
  apply C.e.injective
  change C.e (x⁻¹ * y * θ x) = C.e z
  rw [map_mul, map_mul, map_inv, C.twist]
  exact h

theorem Row.Separated.push [SecondCountableTopology A'.X] [SecondCountableTopology B'.X]
    {R : Row A B θ} (h : R.Separated) : (R.push C J).Separated := by
  constructor
  · intro i j x hx
    let e := R.source.equivMap C.embed
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨x,rfl⟩ := C.e.surjective x
    exact congrArg e (h.1 i j x (pull_conj C hx))
  · intro i j x hx
    let e := R.target.equivMap J.embed
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨x,rfl⟩ := J.e.surjective x
    exact congrArg e (h.2 i j x (pull_conj J hx))

end Separation
end PrincipalCuts

open PrincipalCuts Langlands.GroupScheme
open scoped PointInstances
variable {F : Type l} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)}

namespace PrincipalCuts.Rational

/-- A single normalized matching datum, independent of the packet parameter. -/
structure MatchingData (N : NormData α (Iso.refl T)) (P : Source α) (S : Stable E) where
  factors : Factors N P S
  compatible : N.CompatibleMeasures P S
  trivial : P.ω = 1
  ordinary : Ordinary S
  sourceConverges : P.Converges
  targetConverges : S.Converges
  reps : ∀ δ : N.rows E, N.Representatives E δ.val

namespace MatchingData
variable (M : MatchingData N P S)

/-- Read the matching predicate directly from the orbital forms of the norm datum. -/
def Matches (f : SchwartzBruhat (rationalPoints G)) (t : SchwartzBruhat (rationalPoints T)) : Prop :=
  ∀ δ : N.rows E,
    (S.tests M.targetConverges).orbital δ.val (test M.ordinary t) =
    (M.factors.matching M.sourceConverges M.targetConverges M.reps).row δ f

def fixed : Set (Row (group P.dg) (group S.dg) (rationalPoints.mapEquiv α)) :=
  rows M.factors M.trivial M.sourceConverges M.ordinary M.targetConverges M.reps

theorem matches_fixed (f : SchwartzBruhat (rationalPoints G)) (t : SchwartzBruhat (rationalPoints T)) :
    M.Matches f t ↔ ∀ r ∈ M.fixed, r.Matches f t :=
  (matches_rows M.factors M.trivial M.sourceConverges M.ordinary M.targetConverges M.reps f t).symm

theorem fixed_separated : ∀ r ∈ M.fixed, r.Separated := by
  rintro _ ⟨δ,rfl⟩
  exact separated M.factors M.trivial M.sourceConverges M.ordinary M.targetConverges M.reps δ

end MatchingData
end PrincipalCuts.Rational

namespace PacketTable
open PrincipalCuts.Rational
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {L : PadicField.{b} p}
    {H : L.TopologicalData} (M : MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

namespace Transfers
variable (D x) in
/-- Matching is given by the same norm datum on tests in the specified charts. -/
def UsesMatchingData : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t ↔
    M.Matches (Hecke.TestFunction.pullback C.e.toHomeomorph f)
      (Hecke.TestFunction.pullback J.e.toHomeomorph (restrict (B.group x) t.val))

variable (D x) in
/-- The row family used for Levi descent, allowing all representatives. -/
def rationalRows : D.PrincipalRows x := saturation (D.chartRows x C J M.fixed)

theorem replete_rationalRows : Replete (D.rationalRows x M C J) := by
  apply replete_saturation
  rintro _ ⟨r,hr,rfl⟩
  exact (M.fixed_separated r hr).push C J

theorem presents_fixed (hm : D.UsesMatchingData x M C J) :
    D.PresentsRows x (D.chartRows x C J M.fixed) :=
  presents_chartRows C J M.fixed (fun f t => (hm f t).trans (M.matches_fixed _ _))

theorem presents_rationalRows (hm : D.UsesMatchingData x M C J) :
    D.PresentsRows x (D.rationalRows x M C J) := (presents_fixed M C J hm).saturation

end Transfers

namespace GLComparison
variable (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    (C₀ : OrbitChart (Rational.group P.dg) (D.gl s.original).glGroup
      (rationalPoints.mapEquiv α) (D.gl s.original).twist)
    (J₀ : OrbitChart (Rational.group S.dg) (connected (B.group s.original)) 1 1)
    [SecondCountableTopology (D.gl s.original).glGroup.X]
    [SecondCountableTopology (connected (B.group s.original)).X]

theorem covers_rationalRows
    (ha : ∀ z, Y.transport.changeGL (C.e z) = C₀.e z)
    (hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (J.e z) = J₀.e z) :
    Y.CoversRows (D.rationalRows x M C J) (D.chartRows s.original C₀ J₀ M.fixed) := by
  intro R hR
  obtain ⟨r,hr,c⟩ := Y.covers_chartRows C J C₀ J₀ M.fixed ha hb R hR
  exact ⟨r,RepresentativeClosure.base hr,c⟩

theorem principalKeys_of_matchingData
    (ha : ∀ z, Y.transport.changeGL (C.e z) = C₀.e z)
    (hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (J.e z) = J₀.e z)
    (hm : D.UsesMatchingData x M C J) (hm₀ : D.UsesMatchingData s.original M C₀ J₀) :
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      ∃ f', (D.L s.original).matching (D.L s.original).principal f' (s.connected t) ∧
        Y.transport.inputTrace f = (D.L s.original).extendedTheta f' :=
  Y.principalKeys_of_rows (Transfers.presents_rationalRows M C J hm)
    (Transfers.presents_fixed M C₀ J₀ hm₀) (Y.covers_rationalRows M C J C₀ J₀ ha hb)
    (C.calibrated C₀ Y.transport.changeGL ha)

end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
