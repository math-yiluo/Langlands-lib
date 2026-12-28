import Langlands.Endoscopy.CoTempered.FlagGeometric
import Langlands.Endoscopy.CoTempered.FlagCharacter
import Langlands.Endoscopy.CoTempered.FlagCoinvariants

/-! # Opposite Jacquet separation from a single positive inducing chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support
open GroupScheme RealTorusSpace Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local instance] pointSpace

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P₀ L N₀ P₁ N₁ : Subgroup (rationalPoints G)}

/-- One inducing chart in the positive chamber, recording the actual
point subgroups on which the geometric lemma is to be used. -/
structure Positive (hG : IsConnectedReductive G) (P₀ L N₀ N₁ : Subgroup (rationalPoints G))
    (B : SmoothRep.{0,u,max u v} ℂ L) where
  P : GroupScheme (Spec (CommRingCat.of k))
  M : GroupScheme (Spec (CommRingCat.of k))
  N : GroupScheme (Spec (CommRingCat.of k))
  p : P ⟶ G
  l : M ⟶ P
  r : N ⟶ P
  hp : IsParabolicSubgroup p
  hl : IsRationalLeviSubgroup l
  hr : LeviSubgroup.IsGeometricUnipotentRadical r
  hmul : IsIso (subgroupMultiplication l r)
  O : OppositeLeviParabolicData p l
  hP : pointImage p = P₀
  hL : pointImage (l ≫ p) = L
  hN : pointImage (r ≫ p) = N₀
  hR : pointImage (O.unipotent ≫ O.inclusion) = N₁
  A : CommGroupScheme (Spec (CommRingCat.of k))
  a : A.toGrp ⟶ M
  pres : ParabolicRootPresentation p l a
  reflection : haveI := pres.isCompatible.maximalSplit.isSplitSubtorus.mono
    RelativeRootReflectionData pres.data.i
  σ : letI := leviPointTopology l hl
    SmoothRep.{0,u,max u v} ℂ (rationalPoints M)
  ψ : leviUnramifiedCharacters l hl
  tempered : haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    IsNormalizedExponentTempered hl.isConnectedReductive σ
  positive : haveI := pres.isCompatible.maximalSplit.isSplitSubtorus.mono
    leviUnramifiedRealPart l hl a pres.isCompatible.splitComponent ψ ∈
      restrictedCorootChamber pres.data.i pres.data.ν pres.data.J pres.data.f reflection
  chart : letI := leviPointTopology l hl
    Representation.Equiv ((twist ψ.val.toMonoidHom σ.representation).comp
      (leviChart hp hl hL).symm.toMonoidHom) B.representation

namespace Positive
variable {hG : IsConnectedReductive G} {B : SmoothRep.{0,u,max u v} ℂ L}
  (D : Positive hG P₀ L N₀ N₁ B)

def exponent (T : SmoothRep.{0,u,max u v} ℂ L) (hi : T.IsIrreducible)
    (inc : T.representation.IntertwiningMap B.representation) (hin : Function.Injective inc) :
    letI := leviPointTopology D.l D.hl
    {χ : rationalPoints D.A.toGrp →* ℂˣ //
      (∀ t x, T.representation (leviChart D.hp D.hl D.hL (rationalPoints.map D.a t)) x =
        (χ t : ℂ) • x) ∧
      Plancherel.SplitTorus.normalizedRealPart
        D.pres.isCompatible.splitComponent.isCentralSplitTorus.1.1 χ =
        leviUnramifiedRealPart D.l D.hl D.a D.pres.isCompatible.splitComponent D.ψ} := by
  have := D.hl.isConnectedReductive.isAffineHom
  let := leviPointTopology D.l D.hl
  have := leviPoints_locallyCompactSpace D.p D.l D.hp D.hl
  have := leviPoints_nonarchimedeanGroup D.p D.l D.hp D.hl
  exact selectedCharacter D.a D.pres.isCompatible.splitComponent (leviChart D.hp D.hl D.hL).symm
    D.σ D.ψ.val.toMonoidHom T (D.chart.symm.toIntertwiningMap.comp inc)
    D.hl.isConnectedReductive D.tempered hi (D.chart.symm.injective.comp hin)
    (Plancherel.unramifiedCharacter_isOpen_ker _ D.ψ)

abbrev series :
    letI := leviPointTopology D.l D.hl
    SmoothRep.{0,u,max u v} ℂ (rationalPoints D.M) :=
  letI := leviPointTopology D.l D.hl
  haveI := leviPoints_nonarchimedeanGroup D.p D.l D.hp D.hl
  D.σ.twist D.ψ.val.toMonoidHom (Plancherel.unramifiedCharacter_isOpen_ker _ D.ψ)

def comparison (s : IsSemidirectDecomposition P₀ L N₀)
    (c : IsClosed (N₀ : Set (rationalPoints G))) (op : IsSemidirectDecomposition P₁ L N₁)
    (c' : IsClosed (N₁ : Set (rationalPoints G))) :
    letI := leviPointTopology D.l D.hl
    Representation.Equiv (((oppositeRestriction.{u,v} D.hp D.hl D.hr D.hmul D.O).obj D.series).ρ.comp
      (leviChart D.hp D.hl D.hL).symm.toMonoidHom)
      ((Aubert.General.jacquetFunctor op c').obj ((normalizedInductionFunctor s c).obj B)).representation :=
  jacquetChart.{u,v} D.hp D.hl D.hr D.hmul D.O D.hP D.hL D.hN D.hR s c op c' D.series B D.chart

/-- The character, both filtration layers and the Jacquet equivalence
are consequences of the positive chart and the selected member. -/
theorem separated (s : IsSemidirectDecomposition P₀ L N₀)
    (c : IsClosed (N₀ : Set (rationalPoints G))) (op : IsSemidirectDecomposition P₁ L N₁)
    (c' : IsClosed (N₁ : Set (rationalPoints G))) (T : SmoothRep.{0,u,max u v} ℂ L)
    (hi : T.IsIrreducible)
    (shape : Nonempty (B.representation.Equiv T.representation) ∨
      ∃ U : Rep.{max u v} ℂ L, U.ρ.IsIrreducible ∧ ¬Nonempty (U.ρ.Equiv T.representation) ∧
        Nonempty (B.representation.Equiv (T.representation.prod U.ρ)))
    (inc : T.representation.IntertwiningMap B.representation) (hin : Function.Injective inc)
    (D : Positive hG P₀ L N₀ N₁ B) :
    SeparatedJacquetPieces ((Aubert.General.jacquetFunctor op c').obj
      ((normalizedInductionFunctor s c).obj B)).obj T.obj := by
  have := hG.smooth
  have := D.hl.isConnectedReductive.isAffineHom
  let := leviPointTopology D.l D.hl
  have := leviPoints_locallyCompactSpace D.p D.l D.hp D.hl
  have := leviPoints_nonarchimedeanGroup D.p D.l D.hp D.hl
  have hc : IsClosed (L : Set (rationalPoints G)) := by
    rw [← D.hL]
    exact isClosed_pointImage_comp D.p D.l D.hp.isClosedSubgroup D.hl.isClosedSubgroup
  have : LocallyCompactSpace L := hc.locallyCompactSpace
  let e := (leviChart D.hp D.hl D.hL).symm
  let θ := D.exponent T hi inc hin
  let Y := (Aubert.General.jacquetFunctor op c').obj ((normalizedInductionFunctor s c).obj B)
  exact geometric.{u,v} D.hp D.hl D.hr D.hmul D.O D.pres hG D.reflection D.σ D.ψ D.tempered D.positive
    e B.obj T.obj Y.obj D.chart (D.comparison s c op c') hi shape θ.val θ.property.1 θ.property.2

end Positive
end Langlands.Endoscopy.CoTempered.MainDiagram.Support
