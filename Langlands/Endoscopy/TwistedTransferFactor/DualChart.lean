import Langlands.Endoscopy.TwistedTransferFactor.Datum
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.TransferFactor.ChiEmbedding
import Langlands.GroupScheme.GaloisPointRational
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Norm charts and the two dual tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Parameter Generic Data TransferFactor

universe u v

variable {K : Type u} [Field K]

/-- Dual points of a split torus in geometric coordinates. -/
abbrev DualPoints (T : CommGroupScheme (Spec (CommRingCat.of K))) :=
  Multiplicative (cocharacterLattice T) →* ℂˣ

/-- Dual homomorphism by precomposition with pushforward of cocharacters. -/
def pullDual {T U : CommGroupScheme (Spec (CommRingCat.of K))} (f : T ⟶ U)
    (t : DualPoints U) : DualPoints T :=
  t.comp (Preadditive.rightComp (Gm (Spec (CommRingCat.of K))) f).toMultiplicative

variable {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)
  {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- Compatible dual splittings in the two matrix groups. Conjugation by `g` puts the
endoscopic element in the pinned twisted torus and aligns the two tori using `N.ξ`. -/
structure DualChart where
  jG : DualPoints N.P.torus →* ComplexGL L.n
  jH : DualPoints N.Q.torus →* ComplexGL L.n
  splitG : ∃ x σ, IsDualSplitting L.group N.P.rootDatum N.P.base jG x σ
  splitH : ∃ x σ, IsDualSplitting D.group N.Q.rootDatum N.Q.base jH x σ
  g : ComplexGL L.n
  mem : g ∈ L.dual
  s : DualPoints N.P.torus
  coordinate : g * D.s * g⁻¹ = jG s * L.twist
  compatible : ∀ u, g * jH u * g⁻¹ = jG (pullDual N.ξ u)
  twist : ∀ t, dualTwist L (jG t) = jG (pullDual N.a.torusIso.hom t)

/-- Indices in the orbit of `i` under the pinned automorphism, with no repetitions. -/
def twistOrbit (i : N.P.rootIndex) : Finset N.P.rootIndex := by
  classical
  exact (Set.toFinite {j | Equiv.Perm.SameCycle N.a.indexEquiv i j}).toFinset

def orbitRoot (i : N.P.rootIndex) : characterLattice N.P.torus :=
  ∑ j ∈ twistOrbit N i, N.P.rootDatum.root j

def orbitCoroot (i : N.P.rootIndex) : cocharacterLattice N.P.torus :=
  ∑ j ∈ twistOrbit N i, N.P.rootDatum.coroot j

/-- The root norm on a representative of the torus quotient. -/
def rootNorm (t : rationalPoints N.P.torus.toGrp) (i : N.P.rootIndex) : Kˣ :=
  Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)
    (GaloisPointComparison.rationalCoeffEquiv K (Gm (Spec (CommRingCat.of K))).toGrp
      (rationalPoints.map (CommGroupScheme.groupHom (orbitRoot N i)) t))

/-- The norm of the dual root on the torus coordinate of the endoscopic element. -/
def corootNorm (s : DualPoints N.P.torus) (i : N.P.rootIndex) : ℂˣ :=
  s (Multiplicative.ofAdd (orbitCoroot N i))

/-- The two orbit sums are fixed. The norm in the ground field descends through `ξ` and
its dual analogue is unchanged by twisted conjugation in the pinned dual torus. -/
def DualChartStatement : Prop :=
  ∀ {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart α θ),
    (∀ i, characterLattice.congr N.a.torusIso (orbitRoot N i) = orbitRoot N i ∧
      cocharacterLattice.congr N.a.torusIso (orbitCoroot N i) = orbitCoroot N i) ∧
    (∀ t t', N.ξPoints t = N.ξPoints t' → ∀ i, rootNorm N t i = rootNorm N t' i) ∧
    ∀ {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {a : W → ComplexGL L.n} (D : EndoscopicDatum L a) (C : DualChart N D),
      (∀ u, D.s * C.jH u = C.jH u * D.s ∧
        dualTwist L (C.jG (pullDual N.ξ u)) = C.jG (pullDual N.ξ u)) ∧
      ∀ v s', C.jG v * (C.g * D.s * C.g⁻¹) * (C.jG v)⁻¹ = C.jG s' * L.twist →
        ∀ i, corootNorm N C.s i = corootNorm N s' i

end Langlands.Endoscopy.TwistedTransferFactor
