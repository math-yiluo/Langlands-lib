import Langlands.Endoscopy.GLTwist
import Langlands.Endoscopy.TwistedGL.OrderedBlocks
import Langlands.Group.GL.ReverseBlocks

/-! # Transport of the inversion measure by the pinned twist -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining Plancherel.StandardIntertwining MeasureTheory

universe u z

/-- The map on integration quotients induced by the pinned twist preserves the
normalization given by a common additive Haar measure in every root coordinate. -/
def PinnedMeasureStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (_hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    let θ := glTwist c n hc
    let τ := thetaWeyl σ
    let U := B.unipotentSubgroup F.Carrier
    let V := B.reverse.unipotentSubgroup F.Carrier
    let U' := targetRadical F B σ
    let V' := targetRadical F B.reverse τ
    U'.map θ.toMonoidHom = V' ∧
    ∃ e : QuotientSpace (U := U) U' ≃ₜ QuotientSpace (U := V) V',
      (∀ (x : U') (y : V'), θ x = y →
        e (Induction.quotientMap _ x) = Induction.quotientMap _ y) ∧
      (∀ [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
        (μ : Measure F.Carrier) [μ.IsAddHaarMeasure],
        letI : MeasurableSpace (QuotientSpace (U := U) U') := borel _
        letI : MeasurableSpace (QuotientSpace (U := V) V') := borel _
        MeasurePreserving e (inversionMeasure F.canonicalTopologicalData B μ σ)
          (inversionMeasure F.canonicalTopologicalData B.reverse μ τ))

end Langlands.Endoscopy.TwistedGL
