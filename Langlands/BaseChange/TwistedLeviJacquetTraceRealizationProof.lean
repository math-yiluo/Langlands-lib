import Langlands.BaseChange.TwistedJacquetTraceRealizationProof
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction

/-!
# Relative twisted Jacquet trace realization on Levi products of `GL_n`

Rogawski (1988), Proposition 7.1, for the standard parabolic subgroups `relParabolic E B C` of
the Levi products `M_B = ∏ᵢ GL_{Bᵢ}(E)` of `GL_n(E)`, in the unnormalized convention of
`relJacquet`. The theorem `twistedLeviJacquetTraceRealization` proves
`TwistedLeviJacquetTraceRealizationStatement`. It applies the single-group-to-Levi-product
reduction `twistedLeviJacquetTraceRealizationReduction` to the single-group theorem
`twistedJacquetTraceRealization`. See the paired Markdown.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

universe u v z

/-- Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988), Proposition 7.1, for the
Levi products of `GL_n(E)`: for Haar measures `μ`, `ν` on the Levi products of a block shape `B`
and of a refinement `C`, every test function `f` on the Levi product of `C` has a test function
`φ` on that of `B`. For every admissible finite-length σ-pair `(ρ, A)`, the relative
unnormalized Jacquet module is then admissible and of finite length, and the twisted trace of
`(ρ, A)` at `φ` equals that of the Jacquet module with the descended intertwiner at `f`. The
proof applies `twistedLeviJacquetTraceRealizationReduction` to the single-group theorem
`Langlands.BaseChange.twistedJacquetTraceRealization`. -/
theorem twistedLeviJacquetTraceRealization :
    TwistedLeviJacquetTraceRealizationStatement.{u, v, z} :=
  twistedLeviJacquetTraceRealizationReduction twistedJacquetTraceRealization

end Langlands.BaseChange.TwistedLeviPaleyWiener
