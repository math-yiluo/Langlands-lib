import Langlands.BaseChange.CyclicCompactGermAtRank
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.BaseChange
open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel Correspondence
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables CyclicSteinbergRotationTrace

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

def IsCyclicInductionSlopeTrace {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {l s r e : ℕ} (hN : e * (r * s) = l + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) (κ : F.Carrierˣ →* Circle)
    (d : ℤ) (c : F.Carrierˣ) (φ : SphericalHeckeAlgebra F l)
    (t : s.Partition → ℂ) : Prop := open Classical in
  let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
  let P (β : s.Partition) := partitionSteinbergProduct.{u,v} F (partitionBlockShape β) hN hr he ζ
  let test (α : BlockShape s) :=
    rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (l+1) hN) (d * (r * s : ℕ))
  let μ := sphericalHaar F l
  let f := (HeckeAlgebra.Corner.toBiInvariant μ (sphericalOpenSubgroup F l)
    (sphericalOpenSubgroup_isCompact F l) φ).val
  ∃ (hP : ∀ β, IsAdmissible (P β)) (A : ∀ _β, Module.End ℂ _),
    (∀ β, IsKappaIntertwiner κ (P β) (A β)) ∧
    (∀ (values : s.Partition → ℂ) (α : BlockShape s),
      ∑ β, values β * twistedDistribution μ (P β) (hP β) (A β) (test α) =
        (-1 : ℂ) ^ (((l+1 : ℕ) : ℤ) * d - d * s) * howeGermShapePairing values α) ∧
    ∀ β, t β = twistedDistribution μ (P β) (hP β) (A β) (compactSlopeCutoff (l+1) c e f)

def CyclicInductionSphericalSlopeTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (r g h : ℕ) (hr : 0 < r),
    g + 1 = (h + 1) * r → IsCyclicAlgebra σ r →
    E.canonicalTopologicalData.ramificationIndex =
      F.canonicalTopologicalData.ramificationIndex →
    g + 1 < p →
    ∀ (κ : F.Carrierˣ →* Circle), Continuous κ →
    κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ b : SphericalHeckeAlgebra F g →ₐ[ℂ] SphericalHeckeAlgebra E h,
    IsUnramifiedInductionHeckeHom F E r g h b →
    ∀ (φ : SphericalHeckeAlgebra F g) (e s : ℕ) (he : 0 < e)
      (hF : e * (r * s) = g + 1) (hE : e * (1 * s) = h + 1)
      (d : ℤ), Int.gcd (e : ℤ) d = 1 →
    ∀ (c : F.Carrierˣ) (cE : E.Carrierˣ),
    F.canonicalTopologicalData.ord (c : F.Carrier) = -d →
    E.canonicalTopologicalData.ord (cE : E.Carrier) = -d →
    ∀ {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {πE : 𝒪[E.Carrier]} (hπE : Irreducible πE)
      (tF tE : s.Partition → ℂ),
    IsCyclicInductionSlopeTrace.{u,v} F hF hr he hπ κ d c φ tF →
    IsCyclicInductionSlopeTrace.{v,v} E hE Nat.one_pos he hπE 1 d cE (b φ) tE →
    ∀ β, tF β = tE β

end Langlands.BaseChange
end
