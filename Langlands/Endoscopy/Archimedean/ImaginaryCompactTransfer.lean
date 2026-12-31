import Langlands.Endoscopy.Archimedean.RealMatchedTwists
import Langlands.Endoscopy.Archimedean.StableTwistCoordinates
import Langlands.Endoscopy.Archimedean.CompactTypeProjectors

/-! # Uniform projections on real K-space tests from imaginary identities -/

noncomputable section
open AlgebraicGeometry
set_option autoImplicit false
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open SpectralChamber PW PW.Levi InfinitesimalBlocks GeometricTransfer
open scoped Classical SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

universe u v w a b c d e r l s t n h y p

/-- A single system of linear projectors works on all real source components.
Each tuple of target bounds admits a common cut preserving every transferred
class with these bounds. The transfer identity is assumed on imaginary raw
traces of matching tests. -/
def ImaginaryCompactTransferStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut}
    [Finite (fixedWeyl P θ)] {K : MW.KSpace} (C : KOrbital.Data K) (Z : KDiagram C)
    [∀ d, IsAffineHom (Z.upper d).J.X.hom]
    (R : ∀ d i, (C i).Rows (Z.upper d).E), (∀ d, RegularMatching C (Z.upper d) (R d)) →
  ∀ (k : Compacts C) (b₀ : AuxiliaryCompacts Z)
    (S : ∀ i, TraceModel.{0,0,v,l,b,c,d,a,s,t,n} (tests C k i) (SpectralType P θ))
    (D : ∀ i, BlockPresentation (S i))
    {H : Z.E → Type h} {V : Z.E → Type y} [∀ d, Group (H d)] [∀ d, MulAction (H d) (V d)]
    (q : ∀ d, ParameterMap (H d) (fixedWeyl P θ) (V d) (FixedForm P θ))
    (U : ∀ d, StableTwists.{0,0,h,y,l,b,c,d,a,s,t,n,p} (targets Z b₀ d) (H d) (V d)),
    (∀ d j i, ∃ F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,0} (D i).B (D i).j (D i).δ
      ((D i).transform (S i)) ((q d).orbit ((U d).ν j)) ((U d).dim j),
      ∀ z : imaginary ((U d).dim j), ∀ f g, ComponentMatches C (Z.upper d) (R d) i f g →
        (U d).raw j z g = F z.val f) →
    (∃! L : ∀ d, KOrbital.I C →L[ℂ] (Z.upper d).SI,
      ∀ d, (Z.rows R d).IsTransfer (L d).toLinearMap) ∧
    ∃ π : TypeProjectors (tests C k) (combinedSpectrum S),
      ∀ L : ∀ d, KOrbital.I C →L[ℂ] (Z.upper d).SI,
        (∀ d, (Z.rows R d).IsTransfer (L d).toLinearMap) →
        let T := transfers Z k b₀ L
        Control (tests C k) (targets Z b₀) T ∧
        (∀ d Ψ, (U d).Realizes Ψ → ∀ (s : Finset (SpectralType P θ)) f (x : (U d).Point),
          Ψ (T d (π.apply s f)) x = if (q d).orbit ((U d).ν x.1) ∈ s then Ψ (T d f) x else 0) ∧
        ∀ Ω : ∀ d, Finset (targets Z b₀ d).Types, ∃ s : Finset (SpectralType P θ), ∀ f,
          (∀ d, (targets Z b₀ d).Image (Ω d) (T d f)) →
          HasTypes (tests C k) (s.biUnion π.bound) (π.apply s f) ∧
          ∀ d, T d (π.apply s f) = T d f

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real
