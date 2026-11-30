import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Local constancy of elliptic orbital integrals of bi-invariant test functions on `GL_n` -/

open Filter Topology

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory

/-- The orbital integrals of the compactly supported functions bi-invariant under a fixed compact
open subgroup `K` of `GL_n(F)` are constant on one neighbourhood of a regular elliptic element
`γ`, the neighbourhood depending on `K` and `γ` but not on the function (Clozel 1991, §2,
Proposition 1, at a regular semisimple point, where the germ expansion has the single trivial
term). Here `F` is a nonarchimedean local field of characteristic zero, `0 < n`, `G = GL_n(F)`
with center `Z`, `μ` is a Haar measure on `G / Z`, and the orbital integral of `f` at `x` is the
integral over `gZ ∈ G / Z` of `f(g x g⁻¹)`, written at the representative `q.out` of `q`. -/
def EllipticHeckeOrbitalLocalConstancyStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    let Z := Subgroup.center G
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure],
    ∀ γ : G, IsRegularElliptic γ →
    ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧
        ∀ f : G → ℂ, HarishChandraSchwartz.IsBiInvariant K.toSubgroup f → HasCompactSupport f →
          ∀ x ∈ U, ∫ q, f (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μ =
            ∫ q, f (Quotient.out q * γ * (Quotient.out q)⁻¹) ∂μ

end Langlands.BaseChange
