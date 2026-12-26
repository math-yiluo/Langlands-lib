import Langlands.Stabilization.Spectral.Examples.GLProjection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Geometric GroupScheme
  TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Theorem

universe v w v' w' u t z

/-! # Transfer at the central character of the discrete constituent -/

def SeparatesPair {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) {V : Finset (FinitePlace F)}
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) : Prop :=
  ∀ i, (S.rep i).HasSphericalLabel K V c → S.infinitesimal i = ν →
    ∃ T : TestTypes (K.displayed D V), ∀ J : Set I, J.Finite →
      ∃ f : D.Test, IsUnitOff K.L V f.val ∧ T.Contains (K.displayed D V).subtype f.val ∧
        (S.rep i).character f ≠ 0 ∧ ∀ k ∈ J, k ≠ i →
          (S.rep k).HasSphericalLabel K V c → S.infinitesimal k = ν → (S.rep k).character f = 0

def GLTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    {T : TraceAction A M} {B : TensorSystem T (places ram)} {R : DiscreteTests K B}
    {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {V : Finset (FinitePlace F)}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    {W : PairTransfer R E ν c} {d : I → ℂ} (X : GLPair W d)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D),
    P.Realizes K S N d → E.Inputs N → E.TraceIdentity P → ram ⊆ V → A.Large (places V) →
    SeparatesPair S ν c →
    S.part d V ν c = ∑ j ∈ X.selectedData, E.weight j • (E.source j).transferredPart V ν c

end Langlands.Stabilization.Spectral.Examples

#check Langlands.Stabilization.Spectral.Examples.SeparatesPair
#check Langlands.Stabilization.Spectral.Examples.GLTransferStatement
