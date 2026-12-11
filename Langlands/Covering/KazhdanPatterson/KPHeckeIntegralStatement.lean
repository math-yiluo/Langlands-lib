import Langlands.Covering.KazhdanPatterson.KPSphericalHeckeTransferStatement
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.BaseChange.OrbitalIntegral

/-! # Kazhdan–Patterson's Hecke integral identities `HI(φ, T, ξ)` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.QuotientIntegration (LeftQuotient rightTranslate)
open Langlands.TraceFormula (twistedCentralizer orbitalIntegral)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section CoverOrbital

variable {G A : Type*} [Group G] [CommGroup A]

/-- The orbital integral `∫_{G_γ \ G} f(s(x)⁻¹ δ s(x)) dν(x)` of a function `f` on the central
extension defined by `σ`, at an element `δ` of the extension, over the coset space of the
centralizer `G_γ` of `γ ∈ G`, with `s` the section `sectionMap σ` and `x` the chosen
representative of its coset. Conjugation by a lift of `x` does not depend on the lift. When
`s(c)` commutes with `δ` for every `c ∈ G_γ`, the integrand does not depend on the
representative either, and this is the orbital integral of `f` at `δ` written over `G_γ \ G`. -/
def coverOrbitalIntegral (σ : CentralTwoCocycle G A) (γ : G) (δ : σ.Extension)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ)))
    (f : σ.Extension → ℂ) : ℂ :=
  ∫ q, f ((sectionMap σ (Quotient.out q))⁻¹ * δ * sectionMap σ (Quotient.out q)) ∂ν

end CoverOrbital

section HeckeIntegral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The identity `HI(φ, T, ξ)` of Kazhdan–Patterson (1986), §5, p. 209, for a function `φ` on
`GL_r(F)`, a function `φt` on the cover in the role of `t_! φ`, `ξ` with torus `T = G_ξ`, and
an element `ξs` of the cover in the role of `t(ξ)`: for every regular right-invariant measure
`d'γ` on `T \ GL_r(F)`, `Δ(t(ξ)) ∫_{T \ G} φt(t(ξ)^γ) d'γ = Δ(ξ) ∫_{T \ G} φ(ξ^γ) d'γ`, where
`Δ` is the Weyl factor `kpWeylDiscriminantFactor` and `Δ(t(ξ)) = Δ(ξⁿ)`. -/
def KPHeckeIntegralIdentity
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ) (ξ : GeneralLinear r F)
    (ξs : σ.Extension) : Prop :=
  ∀ ν : Measure (LeftQuotient (BaseChange.glCentralizer ξ)), ν.Regular →
    (∀ g, MeasurePreserving (rightTranslate (BaseChange.glCentralizer ξ) g) ν ν) →
    (kpWeylDiscriminantFactor (ξ ^ n) : ℂ) * coverOrbitalIntegral σ ξ ξs ν φt =
      (kpWeylDiscriminantFactor ξ : ℂ) * orbitalIntegral ξ ν φ

end HeckeIntegral

/-- Kazhdan and Patterson, *Towards a generalized Shimura correspondence* (1986), §5,
Proposition 5.1 and Corollary 5.4. In the setting of `KPSphericalHeckeTransferStatement`
(`F` of characteristic zero, `|n|_F = 1`, the Kazhdan–Patterson cover `G̃` of `GL_r(F)`, `K*` from the normalized integral
splitting, `χ̃` genuine and trivial on `Z̃ ∩ K*`, `χ(z) = χ̃(s(zⁿ))`): (5.1) for every linear
map `t_!` with the values of Theorem 3.4 on the dominant double coset functions, every
spherical `φ` and every diagonal `ξ` with `ξⁿ` regular, `HI(φ, H, ξ)` holds with `t_! φ` on
the cover; (5.4) if `n` is prime to the least common multiple `N` of the composite integers
`k ≤ r`, then `HI(φ₁, T, ξ)` holds for the unit elements `φ₁` and `t_! φ₁`, supported on
`K Z` and `K* Z̃`, and every `ξ` with `ξⁿ` regular semisimple. Here `t(ξ)` is the star map
`kpTwistedStarMap`: Kazhdan and Patterson's `t = t₀ u` of §4, with the determinant correction
that makes `t(h) = s(hⁿ)` for diagonal `h` (their Theorem 4.1 (iii)) hold on the twisted cover. -/
def KPHeckeIntegralStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0),
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (r : ℕ) (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)), IsKPNormalizedIntegralSplitData G D hn →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (χt : Subgroup.center G.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ a : rootsOfUnity n F, χt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Subgroup.center G.Extension, (z : G.Extension) ∈ D.lift.range → χt z = 1) →
    (∀ z : Fˣ, χt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = χ z) →
    let K := GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
    let Kt : Subgroup G.Extension := D.lift.range
    let Zt := (Subgroup.center G.Extension).subtype
    let t : (Fin r → Fˣ) → G.Extension := fun a => sectionMap G (diagonalUnits (a ^ n))
    let IsBasis (a : Fin r → Fˣ) (φ : GeneralLinear r F → ℂ) : Prop :=
      IsSphericalCosetFunction K GeneralLinear.scalar χ (diagonalUnits a)
        (kpDiagonalHalfModulus F a) φ
    let IsCoverBasis (a : Fin r → Fˣ) (φt : G.Extension → ℂ) : Prop :=
      IsSphericalCosetFunction Kt Zt χt (t a) (kpDiagonalHalfModulus F (a ^ n)) φt
    let Hecke : Set (GeneralLinear r F → ℂ) :=
      {φ | IsSphericalHeckeFunction K GeneralLinear.scalar χ φ}
    let IsDominant (a : Fin r → Fˣ) : Prop :=
      ∀ i j : Fin r, i ≤ j → LocalField.residueNormalizedAbsoluteValue F (a i : F) ≤
        LocalField.residueNormalizedAbsoluteValue F (a j : F)
    -- The least common multiple of the composite integers `k ≤ r`.
    let N : ℕ := ((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id
    -- Proposition 5.1: the split torus, every spherical function.
    (∀ T : (GeneralLinear r F → ℂ) →ₗ[ℂ] (G.Extension → ℂ),
      (∀ a φ φt, IsDominant a → IsBasis a φ → IsCoverBasis a φt → T φ = φt) →
      ∀ φ ∈ Hecke, ∀ a : Fin r → Fˣ,
        JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n) →
        KPHeckeIntegralIdentity G φ (T φ) (diagonalUnits a)
          (kpTwistedStarMap hn (steinbergKPCocycle hc ψ n hn hA H 0) H c (diagonalUnits a))) ∧
    -- Corollary 5.4: the unit elements, every torus.
    (Nat.Coprime n N → ∀ (φ : GeneralLinear r F → ℂ) (φt : G.Extension → ℂ),
      IsSphericalCosetFunction K GeneralLinear.scalar χ 1 1 φ →
      IsSphericalCosetFunction Kt Zt χt 1 1 φt →
      ∀ ξ : GeneralLinear r F, JacquetLanglands.IsRegularSemisimple (ξ ^ n) →
        KPHeckeIntegralIdentity G φ φt ξ
          (kpTwistedStarMap hn (steinbergKPCocycle hc ψ n hn hA H 0) H c ξ))

end Langlands.KazhdanPatterson
