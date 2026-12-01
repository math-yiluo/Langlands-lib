import Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm

/-!
# Proportionality of the local terms of curve endomorphisms at one fixed point

For a point `x` of a proper smooth integral curve `C` over an algebraically closed field, the
trace-class local term of the graph correspondence of an endomorphism `h ≠ 1` of `C`, on an open
and closed part of its fixed locus consisting of a single point over `x`, is the length of the
local ring of that part times a constant depending only on `C` and `x`. SGA 5, Exposé III,
(4.12.1), with torsion coefficients `ℤ/ℓⁿ`, identifies the local term with the intersection
multiplicity of the graph and the diagonal; the statement here is a weakening of the `ℚ̄_ℓ` form
of that formula, obtained by passing to the limit over `n` and extending scalars, and the
Markdown page names the comparison of local terms this passage requires. Together with the
computation of the local term of a constant endomorphism it implies
`CurveAutomorphismGraphPointLocalTermStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local terms of curve endomorphisms at a fixed point are proportional to the
multiplicities** (a weakening of the `ℚ̄_ℓ` form of SGA 5, Exposé III, (4.12.1), printed
pp. 111–112, which is stated there for torsion coefficients such as `ℤ/ℓⁿ`). Let `C` be a
proper smooth integral curve over an algebraically closed field `k` of characteristic `p ≠ ℓ`
and `x` a point of `C`. There is an endomorphism `c` of the unit of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` such
that for every endomorphism `h ≠ 1` of `C` over `k`, with the graph correspondence `(C, 𝟙, h)`
of the constant complex `ℚ̄_ℓ` and its canonical coefficient map `h^* ℚ̄_ℓ ≅ ℚ̄_ℓ`, every
presentation `F` of its fixed locus, and every open and closed part `B` of the fixed locus that
is proper over `k` and has a single point `b` lying over `x`, the local term of the trace class
on `B` is `length 𝒪_{B,b} • c`. -/
def CurveEndomorphismGraphPointLocalTermProportionalStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (C : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [IsIntegral C.left] (x : C.left),
    ∃ c : End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)),
      ∀ (h : C ⟶ C), h ≠ 𝟙 C →
      ∀ (F : (Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) h
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)).inv).FixedLocus)
        (B : Over (Spec (.of k))) [QuasiCompact B.hom] [IsProper B.hom] (j : B ⟶ F.F)
        [IsOpenImmersion j.left] [IsClosedImmersion j.left] (b : B.left),
        (∀ b' : B.left, b' = b) → F.ι.left (j.left b) = x →
        ((Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) h
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
            h)).inv).traceClass F).localTerm j =
          (Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b)).toNat • c

/-- **Reduction of the one-point local term of a curve automorphism to proportionality.**
`CurveEndomorphismGraphPointLocalTermProportionalStatement`, in universe `u`, implies
`CurveAutomorphismGraphPointLocalTermStatement` in universe `u`. -/
def CurveAutomorphismGraphPointLocalTermProportionalReductionStatement : Prop :=
  CurveEndomorphismGraphPointLocalTermProportionalStatement.{u} →
    CurveAutomorphismGraphPointLocalTermStatement.{u}

end Langlands.Henniart.Laumon
