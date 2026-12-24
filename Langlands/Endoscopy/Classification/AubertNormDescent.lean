import Langlands.Endoscopy.Classification.AubertNormChambers
import Langlands.Endoscopy.Classification.AubertLeviHaar
import Langlands.Endoscopy.Classification.AubertBaseField

/-! # Principal chamber descent from the norm datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts SimultaneousTransfer Langlands.GroupScheme TwistedAubert Filter HarmonicAnalysis
open scoped Classical PointInstances
universe u v w i g r o a b d k

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

namespace PrincipalData

/-- Geometric and measured conditions on the translated supports for each stable cut.
The same norm datum and rational charts work for all the levels and depths. -/
def RationalRays (A : Y.PrincipalData) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ b, SchwartzBruhat (A.ordinary (project x.G s b)).levi.X),
    ∃ (U : (A.cut s hs).Level φ)
      (V : ∀ b : ↥(weyl x.G s), (A.ordinary (project x.G s b.val)).Level (ψ b.val))
      (χ : Bool → ℂˣ),
      IsCompact (U.preimage : Set (A.cut s hs).M.X) ∧
      (∀ b, IsCompact ((V b).preimage : Set (A.ordinary (project x.G s b.val)).levi.X)) ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (X : Set (A.cut s hs).M.X)
          (Z : ∀ b : ↥(weyl x.G s), Set (A.ordinary (project x.G s b.val)).levi.X),
          let R := (A.cut s hs).data
          let Q := fun b : ↥(weyl x.G s) => (A.descent (project x.G s b.val)).data
          R.OnRay U.ambient φ (U.a.val ^ n) X ∧
          (∀ b, (Q b).OnRay (V b).data.K (ψ b.val) ((V b).a.val ^ n) (Z b)) ∧
          PinnedChambers N C.sourceModel J.targetModel (R.chart.i '' X)
            (fun b => (Q b).chart.i '' (Z b)) ∧
          (∀ b, CentralRay M C J R (Q b) X (Z b) U.a (V b).a (χ b.val) n)

theorem chambers_of_norm (A : Y.PrincipalData)
    (hr : NormRowsStatement.{k,g,g}) (hi : NormIncidenceStatement.{k,g,g,0})
    (hl : FactorLineStatement.{k,g,g}) (hf : NormFamilyStatement.{k,g,g,b,g})
    (ht : IsConnectedReductive T)
    (hlevi : ∀ q ∈ standard x.G, (A.ordinary q).levi.ReductivePoints F)
    (hrows : A.rows = D.rationalRows x M C J)
    (h : A.RationalRays M C J) : A.ChambersOver F := by
  have hT : (connected (B.group x)).ReductivePoints F := .ofEquiv ht J.e.symm
  refine ⟨Y.ambientHaar.1, hT.haar.1, fun s hs => (A.cut s hs).haar,
    fun q hq => (hlevi q hq).haar, ?_⟩
  intro s hs φ ψ
  obtain ⟨U,V,χ,hU,hV,hev⟩ := h s hs φ ψ
  refine ⟨U,V,χ,hU,hV,hev.mono ?_⟩
  intro n hn
  obtain ⟨X,Z,hX,hZ,hpin,hmotion⟩ := hn
  refine ⟨X,Z,hX,hZ,?_,?_⟩
  · rw [hrows]
    exact PinnedChambers.incidence M C J hr hi hpin
  · rw [hrows]
    exact fun b => CentralRay.deforms M C J _ _ hl hf (hmotion b)

end PrincipalData
end Langlands.Endoscopy.Classification.PacketTable.GLComparison
