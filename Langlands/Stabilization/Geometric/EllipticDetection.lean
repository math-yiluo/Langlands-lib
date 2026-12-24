import Langlands.Stabilization.Geometric.GeometricExpansion
import Langlands.Stabilization.Geometric.TestMultipliers
import Langlands.Stabilization.Geometric.AdmissibleReplacement

/-! # Detection of the two elliptic coefficient assertions on admissible tests -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace CoefficientFamilies

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D)

/-- The admissible parts with a nonzero input in the elliptic recursion. -/
def activeEllipticParts : Set (ζ.Part S) :=
  {p | elliptic.allowed p ∧ (C.invariant elliptic p ≠ 0 ∨ C.lowerFibre elliptic p ≠ 0)}

/-- Arithmetic compatibility of transfer on the elliptic indices. For a
relevant pair with admissible source and target, one point in the target
locus has a Weyl tuple defined over the number field. -/
def EllipticImagePolynomials : Prop :=
  ∀ x ∈ C.lowerEll, (C.proper.aux x.1).basis.admissibleΔE x.2.val →
    ∀ δ, (C.proper.aux x.1).image x.2 = some δ → D.admissibleΔE δ →
      ∃ y ∈ ζ.locus S δ.1, ∃ a, G.weylTuple S y = localizePolynomial F S a

/-- The two equivalences of Lemma 7.2 for the elliptic expansions, with
the quasi-split residual tested before restriction of its coefficients. -/
def EllipticCriteria : Prop :=
  ((∀ γ ∈ C.ΓEell, D.admissibleΓ γ → C.aEndEll γ = C.aEll γ) ↔ C.FormsAgree elliptic) ∧
  ∀ h, (∀ δ ∈ C.ΔEell, D.admissibleΔE δ → δ ∉ C.Δell → C.bEll h δ = 0) ↔
    C.ResidualStable elliptic h

end CoefficientFamilies

open GeometricTests in
/-- It suffices to realize admissible germs on the active parts. In the
Hecke case with a finite place, the input on lower images concerns only
Weyl tuples and the test variation is supplied by stable multipliers. -/
def EllipticDetectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F) (Z : GlobalCentralTorus G)
    (ζ : Z.Character) (S : Finset (Place F)), ζ.WeylConstant S →
    (∀ (T : GeometricTests ζ S) (D : DistributionBasis ζ S T)
      (C : CoefficientFamilies.{u,v,w,r} D), C.EllipticInputs → C.FormSupport elliptic →
        D.LocalVariation orbital → D.StableSpan →
        D.AdmissibleReplacement C.activeEllipticParts → C.EllipticCriteria) ∧
    ∀ (v₀ : FinitePlace F) (hv : Sum.inr v₀ ∈ S)
      (harch : ∀ q : InfinitePlace F, Sum.inl q ∈ S)
      (hZ : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (K : ArchCompact Z S)
      (D : DistributionBasis ζ S (hecke ζ S harch hZ K)) (Q : GlobalCentre G)
      (N : D.RegularNormalization) (_E : D.RegularStableBasis) (M : D.StableMultipliers N)
      (C : CoefficientFamilies.{u,v,w,r} D),
      Z.WeylRegularity S → M.Separates → M.FiniteOrder →
      UnipotentLocalizationStatement F G Z ζ S _ D Q (hecke_translationInvariant ζ S harch hZ K Q)
        v₀ hv (hecke_compactModTorus ζ S harch hZ K) (hecke_stableCutoffs ζ S harch hZ K v₀ hv) →
      C.EllipticInputs → C.FormSupport elliptic → C.EllipticImagePolynomials →
        D.AdmissibleReplacement C.activeEllipticParts ∧ C.EllipticCriteria

end Langlands.Stabilization.Geometric
