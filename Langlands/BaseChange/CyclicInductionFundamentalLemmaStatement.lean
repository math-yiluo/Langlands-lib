import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.UnramifiedInductionHecke
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statement: the fundamental lemma for unramified cyclic automorphic induction

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental* (1991), and Henniart–Herb, *Automorphic induction for `GL(n)`* (1995), 7.8
(printed pp. 169–170). Let `E/F` be an unramified extension of degree `d` of finite
extensions of `ℚ_p`, `κ` a character of `F^×` with kernel the norm group of `E`, `b` an
`O_F`-basis of `O_E` and `e₀` a unit of `E` with `σ₀ e₀ = (−1)^{m(d−1)} e₀`. For
`G = GL_{md}(F)`, `H = GL_m(E)` with `md < p`, and the spherical Hecke homomorphism
`b_v : 𝓗_G → 𝓗_H` of unramified automorphic induction (`IsUnramifiedInductionHeckeHom`),
every spherical `φ` on `G` and `b_v φ` have matching `κ`-orbital integrals
(`AreKappaMatching`), for the Haar measures giving the maximal compact subgroups mass one.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Correspondence Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- The fundamental lemma for unramified cyclic automorphic induction (Waldspurger 1991;
Henniart–Herb 1995, 7.8). For finite extensions `F ⊆ E` of `ℚ_p` with `E/F` unramified and
cyclic of degree `d` (generator `σ₀`), `rG + 1 = (rH + 1) d < p`, a character `κ` of `F^×`
whose kernel is the norm group of `E`, an `F`-basis `bas` of `E` that is an `O_F`-basis of
`O_E`, a unit `e₀` of `E` with `σ₀ e₀ = (−1)^{(rH+1)(d−1)} e₀`, and a homomorphism
`b : 𝓗(GL_{rG+1}(F)) → 𝓗(GL_{rH+1}(E))` with `IsUnramifiedInductionHeckeHom`: for every
spherical `φ`, the function `φ`, read on `GL_{(rH+1)d}(F)` through `finCongr`, and `b φ` have
matching `κ`-orbital integrals for the transfer factor defined by `bas`, `κ`, `σ₀`, `e₀` and
the Haar measures giving `GL_{rG+1}(O_F)` and `GL_{rH+1}(O_E)` mass one. -/
def CyclicInductionFundamentalLemmaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    (σ₀ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (d rG rH : ℕ) (hn : rG + 1 = (rH + 1) * d),
    IsCyclicAlgebra σ₀ d →
    E.canonicalTopologicalData.ramificationIndex =
      F.canonicalTopologicalData.ramificationIndex →
    rG + 1 < p →
    ∀ κ : F.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ bas : Module.Basis (Fin d) F.Carrier E.Carrier,
      (∀ x : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier x ≤ 1 ↔
        ∀ i, LocalField.residueNormalizedAbsoluteValue F.Carrier (bas.repr x i) ≤ 1) →
    ∀ e₀ : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier e₀ = 1 →
      σ₀ e₀ = (-1) ^ ((rH + 1) * (d - 1)) * e₀ →
    ∀ b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH,
      IsUnramifiedInductionHeckeHom F E d rG rH b →
      ∀ φ : SphericalHeckeAlgebra F rG,
        AreKappaMatching bas κ σ₀ e₀
          (Measure.map
            (Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv)
            (sphericalHaar F rG))
          (sphericalHaar E rH)
          (⇑φ ∘ (Units.mapEquiv
            (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv).symm)
          ⇑(b φ)

end Langlands.BaseChange
