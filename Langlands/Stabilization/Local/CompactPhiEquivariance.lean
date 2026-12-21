import Langlands.Stabilization.Local.CompactPhi
import Langlands.Representation.Hecke.TestFunction

/-! # Central translations and character multipliers for the compact map -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open HarmonicAnalysis Chamber Spectral

universe u v w t r s

/-- Precompose the original weighted character by a linear map of tests. -/
def Chamber.InducingFamily.precompose {V : Type t} [AddCommGroup V] [Module ℂ V]
    (D : InducingFamily.{r,t} V) (A : Module.End ℂ V) : InducingFamily.{r,t} V :=
  { D with
    J := D.J.comp A
    rational := fun f => D.rational (A f) }

namespace CompactSpectrum

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w}
    {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I)

/-- Translation by a central element, expressed on the original character
and the induced trace, with the weight invariance of VIII.1.4(7). -/
def CentralData (z : G) (zM : M) : Prop :=
  ∀ i, ∃ (H : (S.family i).Λ) (c : ℂ),
    (∀ P x, (S.family i).ω P (x + H.val) = (S.family i).ω P x) ∧
    (∀ f a, denominator (S.family i).poles a ≠ 0 →
      (S.family i).J (Hecke.TestFunction.leftTranslate z⁻¹ f) (a, 1) =
        c * (S.family i).J f (a, 1) / monomial H a) ∧
    ∀ μ φ, S.trace i μ (O.compact.classOf (Hecke.TestFunction.leftTranslate zM⁻¹ φ)) =
      c / phase H μ * S.trace i μ (O.compact.classOf φ)

/-- Multiplication by a character changes the inducing representation.
The new presentation is allowed a different chart and normalization. -/
def MultiplierData (χ : LocallyConstant G ℂ) (χM : LocallyConstant M ℂ) : Prop :=
  ∀ i μ, ∃ j ν, ∃ c : ℂ,
    (∀ φ, S.trace i μ (O.compact.classOf (Distribution.multiplyTest χM φ)) =
      c * S.trace j ν (O.compact.classOf φ)) ∧
    ((S.family i).precompose (Distribution.multiplyTest χ)).Relabels
      ((S.family j).rescale c) μ ν

/-- Equivariance in VIII.1.4(8)–(9) on arbitrary representatives of the
output orbital class. -/
def CompactPhiEquivarianceStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I), S.Separates →
    ∀ T, S.Represents T →
    (∀ z zM, S.CentralData z zM → ∀ f φ, O.compact.classOf φ = T f →
      T (Hecke.TestFunction.leftTranslate z⁻¹ f) =
        O.compact.classOf (Hecke.TestFunction.leftTranslate zM⁻¹ φ)) ∧
    ∀ χ χM, S.MultiplierData χ χM → ∀ f φ, O.compact.classOf φ = T f →
      T (Distribution.multiplyTest χ f) = O.compact.classOf (Distribution.multiplyTest χM φ)

end CompactSpectrum
end Langlands.Stabilization.Local
