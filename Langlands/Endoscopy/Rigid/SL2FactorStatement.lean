import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.Data.SL2QuadraticDatum
import Langlands.GroupScheme.SpecialLinear
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne

/-! # Statements: normalized factors of `SL₂` and its quaternion form on the norm-one torus

Kaletha 2016, Theorem 4.8 and (5.1), for `G = SL₂`, `Z = μ₂` and the elliptic endoscopic datum of
a quadratic extension `E/F`, compared with Labesse–Langlands 1979, §2 and §4. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- `H¹(u → W, μ₂ → E¹)` has four elements: for an object `[Z → S]` of `𝒯` whose torus `S` is
the norm-one torus `E¹` of a quadratic extension `E/F` and with `Z(K)` of order `2`, the group
`Ȳ_{+,tor} = X_*(S̄)/I X_*(S) ≅ ½ℤ/2ℤ` of Theorem 4.8 is cyclic of order `4` (while
`H¹(F, E¹) = F^×/N(E^×)` has order `2`). -/
def NormOneRigidH1Statement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    IsLocalInvariant F K inv → ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E = 2 →
      ∀ (X : TorusObject F), X.IsValid K →
        Nonempty (X.S ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E) →
        Nat.card (pointSubgroup K X.z) = 2 →
        Nat.card (SchemeRigidH1 W X.z) = 4

/-- **The pairing term of (5.1) for `SL₂` and its quaternion form.** Let `F` be a local field of
characteristic `0`, `G = SL₂` (`XG.G ≅ SL₂`) with `Z = μ₂` its centre (`Z(K)` of order `2`),
`E/F` a quadratic extension and `(H, 𝓗, ṡ, η)` a refined endoscopic datum refining the elliptic
datum `quadraticDatum τ q hq h₂` of `E/F`, with `H ≅ E¹`. Let `t = (ψ, z) : G → G'` be a rigid
inner twist realized by `Z`; its class `[z]` is trivial when `G' ≅ SL₂` and non-trivial when
`G'(F) = SL₁(D)` for the quaternion division algebra `D`.

* For every choice of the terms `a = Δ(γ, δ)`, `b = ⟨inv(δ, δ'), ṡ_{γ,δ}⟩` of (5.1) at `(γ, δ')`,
  `b² = 1` if `[z]` is trivial and `b² = -1` if it is not: on `SL₁(D)` the pairing term is `±i`.
* A value `v` of (5.1) for `ṡ` at `(γ, δ')` is a value for the other lift `ṡ⁻¹ = -ṡ` of
  `s = -1` if `[z]` is trivial, and `-v` is a value for `ṡ⁻¹` if `[z]` is not. -/
def SL2RigidPairingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    IsLocalInvariant F K inv → ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
      (WF : Type u) [Group WF] [TopologicalSpace WF] [IsTopologicalGroup WF]
      (q : WF →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL 3)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL 3)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL 3)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL 3)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH),
      Nonempty (XG.G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)) →
      Nat.card (pointSubgroup K XG.z) = 2 →
      Nonempty (XH.G ≅ WeilGm.normOne (CommRingCat.of F) E) →
      IsRefinedEndoscopicDatum (quadraticDatum τ q hq h₂) q.toMonoidHom XG dG jG xG
        XH hXH dH jH xH ℓ ζ s →
      ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
        (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
        (δ' : t.target.affinePoints (CommAlgCat.of F F)),
        (∀ (a : ℂ) (b : ℂˣ),
          IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b →
            (t.cohomologyClass = (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass →
              b ^ 2 = 1) ∧
            (t.cohomologyClass ≠ (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass →
              b ^ 2 = -1)) ∧
        ∀ v : ℂ, IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v →
          (t.cohomologyClass = (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass →
            IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' v) ∧
          (t.cohomologyClass ≠ (RigidInnerTwist.trivial W XG.G XG.z).cohomologyClass →
            IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s⁻¹ t Δ gH δ' (-v))

open Classical in
/-- **Dependence of (5.1) on the `G'(F)`-conjugacy class: the character `κ` of Labesse–Langlands.**
With the hypotheses of `SL2RigidPairingStatement`, let `t = (ψ, z) : G → G'` be a rigid inner
twist realized by `Z`, and `x ∈ G'(K)` with `x⁻¹ σ(x)` central for every `σ ∈ Γ`, so that
conjugation by `x` preserves `G'(F)`. Let `a ∈ F^×` have a square root `r ∈ K` with `σ(x) = x`
exactly when `σ(r) = r`: for `h ∈ GL₂(F)` (`G' = SL₂`) or `h ∈ D^×` (`G'(F) = SL₁(D)`),
`x = h / √a` with `a = det h`, resp. the reduced norm of `h`. If `δ'₂ = x δ' x⁻¹` in `G'(F)`, then
for every value `v` of (5.1) at `(γ, δ')`, `η(a) · v` is a value at `(γ, δ'₂)`, where `η(a) = 1`
if `a` is a norm from `E^×` and `η(a) = -1` otherwise. -/
def SL2RigidConjugationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    IsLocalInvariant F K inv → ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
      (WF : Type u) [Group WF] [TopologicalSpace WF] [IsTopologicalGroup WF]
      (q : WF →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL 3)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL 3)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL 3)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL 3)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH),
      Nonempty (XG.G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)) →
      Nat.card (pointSubgroup K XG.z) = 2 →
      Nonempty (XH.G ≅ WeilGm.normOne (CommRingCat.of F) E) →
      IsRefinedEndoscopicDatum (quadraticDatum τ q hq h₂) q.toMonoidHom XG dG jG xG
        XH hXH dH jH xH ℓ ζ s →
      ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
        (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
        (δ' δ'₂ : t.target.affinePoints (CommAlgCat.of F F))
        (x : t.target.affinePoints (CommAlgCat.of F K)) (r : K) (a : Fˣ),
        (∀ σ : K ≃ₐ[F] K,
          x⁻¹ * σ • x ∈ Subgroup.center (t.target.affinePoints (CommAlgCat.of F K))) →
        r ^ 2 = algebraMap F K a →
        (∀ σ : K ≃ₐ[F] K, σ • x = x ↔ σ r = r) →
        t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ'₂ =
          x * t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ' * x⁻¹ →
        ∀ v : ℂ, IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v →
          IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ'₂
            ((if a ∈ (Units.map (Algebra.norm F : E →* F)).range then 1 else -1) * v)

end Langlands.Endoscopy.Rigid.SL2
