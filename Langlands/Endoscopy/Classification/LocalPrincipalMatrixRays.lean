import Langlands.Endoscopy.Classification.AubertNormDescent
import Langlands.Endoscopy.Classification.LocalPrincipalCutRay
import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryRay
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixNorm

/-! # From rational matrix coordinates to the support conditions for descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open Langlands.GeneralLinear Langlands.GroupScheme SimultaneousTransfer TwistedAubert
open HarmonicAnalysis BaseChange
open scoped Classical PointInstances
universe u v w i g r o a b d k m

namespace PrincipalCuts

/-- The chosen subsets are precisely the rational parts of matrix chambers
at powers of one scale. The ambient matrix coordinates determine both
the twisted argument and the translating scalar in every projection. -/
inductive MatrixPowers {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] {α : G ≅ G}
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    (D : Descent U θ I τ) (e : OrbitModel U θ α) (twisted : Bool)
    {n : ℕ} (B : BlockShape n) {E : Type b} [Field E] [TopologicalSpace E]
    (ρ : U.X →* GeneralLinear n E) (c : Fin B.length → Eˣ) (X : ℕ → Set I.X) : Prop where
  | ofCoordinates {M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {β : M ≅ M}
      {L : LeviCoordinates α β} {i : OrbitModel I τ β} (hm : LeviModel L D e i)
      {K : Type b} [NormedField K] {J : Type} [Finite J] [Nonempty J]
      (A : L.WeightMatrices B K J) (f : J → E →+* K) (hf : ∀ j, IsEmbedding (f j))
      (hv : ∀ j x, A.value j (L.geometricInclusion (i.extend x)) =
        Matrix.GeneralLinearGroup.map (f j) (ρ (D.chart.i (matrixArgument twisted τ x))))
      (π : Kˣ) (w : Fin B.length → ℤ) (l : ℤ) (hπ : ‖(π : K)‖ < 1)
      (hg : A.descends π) (hl : 0 ≤ l) (hw : StrictAnti w) (hb : ∀ j, -l ≤ w j ∧ w j ≤ l)
      (hna : ∀ j, -l < w j → ∃ p, j < p) (hnb : ∀ j, w j < l → ∃ p, p < j)
      (hs : ∀ j p, Units.map (f j).toMonoidHom (if twisted then c p * c p else c p) = π ^ (2 * w p))
      (hx : ∀ k, X k = i.chamber (A.chamber (π ^ k) w)) :
      MatrixPowers G D e twisted B ρ c X

/-- Ordinary fixed block coordinates and the prescribed central element. -/
inductive Ordinary.MatrixRay {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] {R : LocalGroup.{g}} {P : Ordinary.{g,r} R} (D : P.Constant)
    (e : OrbitModel (connected R) 1 (Iso.refl T))
    (z : Subgroup.center P.levi.X) (X : ℕ → Set P.levi.X) : Prop where
  | ofFixed {E : Type b} [Field E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
      (ρ : (connected R).X →ₜ* GeneralLinear n E) (σ : GeneralLinear n E →* GeneralLinear n E)
      (h : D.data.FixedBlocks B ρ σ) (c : Fin B.length → Eˣ)
      (hz : ρ (D.data.chart.i z.val) = B.blockScalar E c)
      (hc : ∀ j l, j < l → ValuativeRel.valuation E (c j : E) < ValuativeRel.valuation E (c l : E))
      (hpow : MatrixPowers T D.data e false B ρ.toMonoidHom c X) :
      Ordinary.MatrixRay D e z X

end PrincipalCuts
namespace PacketTable.GLComparison
open PrincipalCuts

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
    {N : NormData α (Iso.refl T)}

/-- The actual twisted cut and a fixed central block scalar. -/
def CutLevi.MatrixRay {s : Cuts x.G.degree} (R : Y.CutLevi s)
    (e : OrbitModel (D.gl x).glGroup (D.gl x).twist α)
    (a : Subgroup.center R.M.X) (X : ℕ → Set R.M.X) : Prop :=
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  let A := Aubert.ActualCutComplex.shape s
  let v := ValuativeRel.valuation E.Carrier
  Function.Involutive (D.gl x).twist ∧
  (∀ g, Y.X.θ g ∈ A.oppositeUnipotentSubgroup E.Carrier ↔ g ∈ A.oppositeUnipotentSubgroup E.Carrier) ∧
  (∀ j : ℕ, 0 < j → ∀ g, Y.X.θ g ∈ rankPrincipalLevel E.Carrier x.G.degree j ↔
    g ∈ rankPrincipalLevel E.Carrier x.G.degree j) ∧
  ∃ c : Fin A.length → E.Carrierˣ,
    R.e a.val = A.blockScalarLevi E.Carrier c ∧
    Y.X.θ (A.blockScalar E.Carrier c) = A.blockScalar E.Carrier c ∧
    (∀ i j, i < j → v (c i : E.Carrier) < v (c j : E.Carrier)) ∧
    MatrixPowers G R.data e true A Y.target.symm.toMonoidHom c X

/-- Geometric conditions independent of the test functions and levels. -/
def PrincipalData.MatrixRays (A : Y.PrincipalData)
    (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X] :
    Prop :=
  ∀ s hs, ∃ (a : Subgroup.center (A.cut s hs).M.X)
    (w : ∀ q : ↥(weyl x.G s), Subgroup.center (A.ordinary (project x.G s q.val)).levi.X)
    (X : ℕ → Set (A.cut s hs).M.X)
    (Z : ∀ q : ↥(weyl x.G s), ℕ → Set (A.ordinary (project x.G s q.val)).levi.X)
    (χ : Bool → ℂˣ),
    (A.cut s hs).MatrixRay C.sourceModel a X ∧
    (∀ q : ↥(weyl x.G s), Ordinary.MatrixRay.{g,r,b,k} (A.descent (project x.G s q.val))
      J.targetModel (w q) (Z q)) ∧
    ∀ᶠ n : ℕ in atTop,
      let R := (A.cut s hs).data
      let Q := fun q : ↥(weyl x.G s) => (A.descent (project x.G s q.val)).data
      PinnedChambers N C.sourceModel J.targetModel (R.chart.i '' X n)
        (fun q => (Q q).chart.i '' (Z q n)) ∧
      (∀ q, CentralRay M C J R (Q q) (X n) (Z q n) a (w q) (χ q.val) n)

/-- Fixed matrix rays with the stated norm and measure comparisons work
for all the test functions in the rational support condition. -/
def MatrixRaysStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (A : Y.PrincipalData) (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X],
    A.MatrixRays M C J → A.RationalRays M C J

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
