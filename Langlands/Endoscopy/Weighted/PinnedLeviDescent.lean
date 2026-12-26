import Langlands.Endoscopy.Weighted.PinnedMatching
import Langlands.Endoscopy.Weighted.PinnedMatchingLocus
import Langlands.Endoscopy.Weighted.LeviMatchingFibre
import Langlands.Endoscopy.Weighted.DiagramCentralizerLeviProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof

/-! # Descent and rational multiplicity in the pinned Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)
  {s c h b₀ g v₀ : DiagramPinned F (SeparableClosure F)}
  {L₁ : DiagramLieData s c h b₀ g} {U₁ : DiagramReferenceCoordinates D L₁.D s.datum}

/-- A common realization of the Levi preimages, integral alignment and
matching family. The inner comparison is for the very same lower face
that occurs in the map on Lie classes. -/
structure Descent (he : DiagramExistenceStatement.{0}) (hp : D.HasPinning)
    (hd : HasFixedRegularDirection D.t D.α)
    {J₀ : DiagramJordan D (W.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    (Q : DiagramUnramified C.O I.J.ε) (U₁ : DiagramReferenceCoordinates D L₁.D s.datum)
    (q : DiagramParabolicLift L₁ v₀) where
  base : Base J Q
  roots : base.direction.CentralizerData L₁ U₁
  covered : (W.target he hp hd).Covered (j := j) I Q U₁ q
  face : roots.OriginalFace covered.matching.lower
  integral : IntegralPosition covered.matching.alignment
  model : DiagramRowModel (W.target he hp hd).diagram (W.target he hp hd).model j
  locus : P.locus j = W.geometric.matchingLocus j

/-- Construct both faces, realign the right comparison, then use the
original intersection at the new realization of the lower face. -/
theorem exists_descent (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (align : DiagramGeometricAlignmentStatement.{0})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{0})
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hk : DiagramCommonClassesStatement.{0})
    (hw : WaldspurgerGroupBound F D.G) (row : W.Row j)
    (hr : DiagramRemovalStatement.{0,0}) (he : DiagramExistenceStatement.{0})
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (fibre : RegularDiagramFibre C.O (W.point (P.L.q j.val)))
    {J₀ : DiagramJordan D (W.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    {Q : DiagramUnramified C.O I.J.ε}
    (data : ∀ z : Base J Q, Nonempty (z.direction.CentralizerData L₁ U₁))
    (H₁ : DiagramOriginalBorel T U₁) (q : DiagramParabolicLift L₁ v₀)
    (hw' : v₀.RationalChamber) (hg' : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U₁.θ = L₁.T.θ) (hπ : U₁.projection = L₁.T.π)
    (reg : DiagramReferenceRegular L₁ U₁ Q.coordinate.ν (W.point (P.L.q j.val))) :
    Nonempty (W.Descent j he hp hd I Q U₁ q) := by
  have decomp := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := decomp.topological
  have := decomp.separated
  have hm := W.model j row hr he hp hd fibre
  have build : DiagramMatchingConstructionStatement.{a,b,d,e,0,0} :=
    DiagramMatchingConstruction.of_components diagramCentralizerLevi align diagramGeometricClass hc hk
  obtain ⟨z⟩ := (W.target he hp hd).exists_base Q realize hw
  obtain ⟨A₂⟩ := data z
  obtain ⟨d, ⟨N⟩, heπ, he', hi, faces⟩ := A₂.matching build coordinates hw (J.position L).1
    hm hp hd fibre I H₁ q hw' hg' hs hb ht hπ reg
  obtain ⟨N', ⟨pos⟩⟩ := exists_positioned_matching hc diagramGeometricClass hk hw (J.position L).1
    hm hp hd fibre I hb N
  obtain ⟨F₁⟩ := faces _ N'.lower
  obtain ⟨covers⟩ := CommonTwists.exists_covers N'
    ((W.target he hp hd).ambient N'.matching.realization) pos z.base A₂ H₁ F₁
  obtain ⟨refined⟩ := N'.twists.exists_refined hb
  exact ⟨z, A₂, ⟨d, N', heπ, he', hi, covers, refined⟩, F₁, pos, hm, W.locus j row⟩

namespace Descent
variable {W j} {he : DiagramExistenceStatement.{0}} {hp : D.HasPinning}
  {hd : HasFixedRegularDirection D.t D.α}
  {J₀ : DiagramJordan D (W.point (P.L.q j.val))} {I : IntegralRepresentative C.O J₀}
  {Q : DiagramUnramified C.O I.J.ε} {q : DiagramParabolicLift L₁ v₀}
  (S : W.Descent j he hp hd I Q U₁ q)

local notation "N₀" => S.covered.matching
local notation "R₀" => S.covered.refined
local notation "D₀" => S.covered.matching.twists

/-- The stable Lie class and the ambient central coordinate are determined
by the logarithm in the integral representative. -/
def parameter : Set h.lie × g.lie := (N₀).matching.parameter.q

theorem parameter_iff (p : Set h.lie × g.lie) :
    L₁.IsParameter (N₀).matching.parameter.product.Y p ↔ p = S.parameter := by
  refine ⟨(N₀).matching.parameter.unique p, ?_⟩
  rintro rfl
  exact (N₀).matching.parameter.parameter

/-- The transfer goes from the first simply connected datum to the
second. The inverse push is the map given by the torus projection. -/
theorem transfer :
    let B := (N₀).matching.parameter.product
    ∃ ψ : Isogeny c.datum b₀.datum, IsDiagramIsogeny L₁.P ψ ∧
      ∃ f z, IsDiagramSplitting Ω L₁.C f z ∧
        L₁.Realizes ψ B.Y S.parameter B.x B.y (f B.x) (z B.y).1 (z B.y).2 := by
  obtain ⟨ψ, hψ, -⟩ := diagramIsogeny.{0} L₁.T L₁.P L₁.first L₁.second
  obtain ⟨f, z, hz, -⟩ := (N₀).matching.parameter.parameter
  have h := (N₀).matching.parameter.descent
  obtain ⟨Z, hZ, -⟩ := h.2.2.1
  exact ⟨ψ, hψ, f, z, hz, ((h.2.2.2 Z hZ).2 f z hz).2.2.2 ψ hψ⟩

include S in
theorem matches_iff (x : P.L.X) :
    C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x) ↔
      J.geometric C.O x ∈ C.O.diagramLocus (W.point (P.L.q j.val)) := by
  have h := (N₀).matching.mem_iff x
  rw [S.locus, W.geometric.mem_matchingLocus] at h
  rw [← I.locus]
  exact h

/-- A surviving twist and an ordinary Lie class give an actual rational
point satisfying the original geometric equation. -/
def point (p : (D₀).Pairs) : {x // C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x)} :=
  ⟨(R₀).leviPhi p, (S.matches_iff _).mpr ((R₀).joins p I.locus)⟩

abbrev fibre (x : P.L.X) := {p : (D₀).Pairs // P.L.P.IsConjugate ⊤ x (S.point p).val}

theorem same_twist {p p' : (D₀).Pairs}
    (h : P.L.P.IsConjugate ⊤ (S.point p).val (S.point p').val) : p.1 = p'.1 := by
  obtain ⟨a, -, ha⟩ := h
  apply (R₀).same_twist
  refine ⟨a.val, a.property, ?_⟩
  rw [← (R₀).incl_leviPhi, ← (R₀).incl_leviPhi, ← P.L.conj]
  exact congrArg P.L.incl ha

theorem at_point (p : (D₀).Pairs) :
    let x := (S.point p).val
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let n := Nat.card (DiagramSurvivors Q.point.twist (D₀).t)
    m ≠ 0 ∧ Nat.card (S.fibre x) * m = n ∧ Nat.card (S.fibre x) = n / m :=
  (R₀).levi_multiplicity_at S.model I.locus p

theorem multiplicity {x : P.L.X}
    (hx : C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x)) :
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let n := Nat.card (DiagramSurvivors Q.point.twist (D₀).t)
    m ≠ 0 ∧ P.L.incl x ∈ P.locus j ∧
      ((IsEmpty (S.fibre x) ∧ ∀ a, P.R.space.conj a (P.L.incl x) ∉ P.R.coset) ∨
       (Nonempty (S.fibre x) ∧ Nat.card (S.fibre x) * m = n ∧ Nat.card (S.fibre x) = n / m)) :=
  (R₀).levi_multiplicity S.model I.locus ((S.matches_iff x).mp hx)

theorem at_unit {x : P.L.X}
    (hx : C.O.GeometricPair (W.point (P.L.q j.val)) (J.geometric C.O x))
    {a : P.R.G} (ha : P.R.space.conj a (P.L.incl x) ∈ P.R.coset) :
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let n := Nat.card (DiagramSurvivors Q.point.twist (D₀).t)
    Nonempty (S.fibre x) ∧ m ≠ 0 ∧ Nat.card (S.fibre x) * m = n ∧ Nat.card (S.fibre x) = n / m := by
  obtain ⟨hm, -, h | h⟩ := S.multiplicity hx
  · exact (h.2 a ha).elim
  exact ⟨h.1, hm, h.2⟩

end Descent
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
