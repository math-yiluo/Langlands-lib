import Langlands.Stabilization.Local.CompactCharacter
import Langlands.Stabilization.Local.OrbitalExtension

/-! # Spectral characterization of the compact map in VIII.1.3 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open HarmonicAnalysis HarishChandraSchwartz Chamber Spectral

universe u v w t r s

/-- Change the normalization of the inducing distribution by a scalar. -/
def Chamber.InducingFamily.rescale {V : Type t} [AddCommGroup V] [Module ℂ V]
    (D : InducingFamily.{r,t} V) (c : ℂ) : InducingFamily.{r,t} V :=
  { D with
    J := D.J.comp (c • LinearMap.id)
    rational := fun f => D.rational (c • f) }

variable {M : Type u} [Group M] [TopologicalSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w}

/-- Inducing families, the traces on the orbital quotient, and the Weyl
identifications between the chosen presentations, including scalar factors. -/
structure CompactSpectrum (O : OrbitalChart D ι) (G : Type t) [Group G] [TopologicalSpace G]
    (I : Type s) where
  family : I → InducingFamily.{r,t} (SchwartzBruhat G)
  trace : ∀ i, (family i).Parameter → O.compact.Q →ₗ[ℂ] ℂ
  weyl : ∀ i j, (family i).Parameter → (family j).Parameter → ℂ → Prop
  trace_weyl : ∀ i j μ ν c, weyl i j μ ν c → trace i μ = c • trace j ν

namespace CompactSpectrum
variable {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I)

/-- The Weyl identifications give changes of variables for the unmodified
weighted characters in the defining integrals. -/
def Matches : Prop :=
  ∀ i j μ ν c, S.weyl i j μ ν c → (S.family i).Relabels ((S.family j).rescale c) μ ν

/-- Finiteness of the active elliptic families modulo imaginary twists
at any fixed level, expressed before chamber inversion. -/
def FiniteAtLevel : Prop :=
  ∀ K : CompactOpenSubgroup G, ∃ F : Finset I,
    ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f → ∀ i ∉ F,
      ∀ z, denominator (S.family i).poles z ≠ 0 → (S.family i).J f (z, 1) = 0

def Separates : Prop :=
  ∀ q q' : O.compact.Q, (∀ i μ, S.trace i μ q = S.trace i μ q') → q = q'

/-- The part of twisted Paley–Wiener used here, with uniform control
of the level for each finite set of inducing families. -/
def PaleyWiener : Prop :=
  S.Separates ∧ ∀ F : Finset I, ∃ L : CompactOpenSubgroup M,
    ∀ a : ∀ i, (S.family i).Parameter → ℂ,
      (∀ i ∉ F, a i = 0) → (∀ i, (S.family i).Polynomial (a i)) →
      (∀ i j μ ν c, S.weyl i j μ ν c → a i μ = c * a j ν) →
      ∃ φ : SchwartzBruhat M, IsBiInvariant L.toSubgroup φ ∧
        ∀ i μ, S.trace i μ (O.compact.classOf φ) = a i μ

/-- The defining trace identity in VIII.1.3(ii). -/
def Represents (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q) : Prop :=
  ∀ f i μ, S.trace i μ (T f) = (S.family i).compactJ f μ

/-- The compact map, selected using the unique existence result. -/
def compactPhi (h : ∃! T, S.Represents T) : SchwartzBruhat G →ₗ[ℂ] O.compact.Q :=
  h.exists.choose

/-- The construction for compact tests, including the level assertion
used for extension to almost compact tests in VIII.1.4(6). -/
def CompactPhiStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]
    {D : HeightChart M B} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I),
    S.Matches → S.FiniteAtLevel → S.PaleyWiener →
    (∃! T, S.Represents T) ∧
    (∀ T, S.Represents T → O.UniformLevel T) ∧
    ∀ h, S.Represents (S.compactPhi h)

end CompactSpectrum
end Langlands.Stabilization.Local
