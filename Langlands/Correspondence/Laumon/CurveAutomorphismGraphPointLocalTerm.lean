import Langlands.Correspondence.Laumon.CurveAutomorphismGraphLocalTerm

/-!
# The local term of a curve automorphism at one fixed point

The trace-class local term of the graph correspondence of an automorphism of a curve, on an open
and closed part of its fixed locus consisting of a single point, is the length of the local ring
of that part; and this one-point statement implies `CurveAutomorphismGraphLocalTermStatement`.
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
/-- **The local term of an automorphism of a curve at one fixed point is its intersection
multiplicity** (the case of a single fixed point in Raynaud 1965, §4, p. 136, the remark after
formula (4)). Let `C` be a proper smooth integral curve over an algebraically closed field `k` of
characteristic `p ≠ ℓ` and `σ ≠ 1` an automorphism of `C` over `k`. Consider the graph
correspondence `(C, 𝟙, σ)` of the constant complex `ℚ̄_ℓ` with its canonical coefficient map
`σ^* ℚ̄_ℓ ≅ ℚ̄_ℓ`, and any presentation `F` of its fixed locus. Then the local term of the trace
class on any open and closed part `B` of the fixed locus that is proper over `k` and has a single
point `b` is the length of the local ring `𝒪_{B,b}`, the intersection multiplicity at `b` of the
graph and the diagonal. -/
def CurveAutomorphismGraphPointLocalTermStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (C : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [IsIntegral C.left] (σ : C ≅ C), σ.hom ≠ 𝟙 C →
    ∀ (F : (Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) σ.hom
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ σ.hom)).inv).FixedLocus)
      (B : Over (Spec (.of k))) [QuasiCompact B.hom] [IsProper B.hom] (j : B ⟶ F.F)
      [IsOpenImmersion j.left] [IsClosedImmersion j.left] (b : B.left),
      (∀ b' : B.left, b' = b) →
      ((Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) σ.hom
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          σ.hom)).inv).traceClass F).localTerm j =
        (((Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b)).toNat : ℕ) :
          End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)))

/-- **Reduction of the local terms of a curve automorphism to one fixed point.**
`CurveAutomorphismGraphPointLocalTermStatement`, in universe `u`, implies
`CurveAutomorphismGraphLocalTermStatement` in universe `u`. -/
def CurveAutomorphismGraphLocalTermPointReductionStatement : Prop :=
  CurveAutomorphismGraphPointLocalTermStatement.{u} → CurveAutomorphismGraphLocalTermStatement.{u}

end Langlands.Henniart.Laumon
