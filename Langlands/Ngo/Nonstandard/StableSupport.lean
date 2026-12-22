import Langlands.Ngo.Nonstandard.StableCharacter
import Langlands.Ngo.Support.CharacterAverage
import Langlands.Ngo.Support.CharacterSymmetry

/-! # The geometric support test for arithmetic stable summands -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {U : Scheme.{u}}

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

/-- Geometric inputs for the stable sector on the ambient base. The splitting,
lisse top and support geometry are tested on the corrected average. This does
not require a derived group action or the choice of an arithmetic summand. -/
def HasStableSupportGeometry (D : PerverseAction.{u,v} ℓ X)
    (j : U ⟶ (geometricFiberOver X).left) : Prop :=
  let S := geometricFiberOver X
  let A := D.geometricTotal
  letI := Fintype.ofFinite D.Γ
  ∃ (h : HasMiddleCut ℓ S.left 0) (s d : ℕ) (Δ : S.left → ℕ → Prop)
    (φ : D.Γ → End A) (τ : D.Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    topologicalKrullDim S.left = (s : ℕ∞) ∧ GoodDefectBound j Δ ∧
    OrdinaryCeiling ℓ A d ∧ EquivariantReflection ℓ h A s d (D.geometricAction h) ∧
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd A (φ g) = D.geometricAction h n g) ∧
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ g) = τ g) ∧
    let e := characterAverage ℓ S 1 φ
    ∀ (C : Db ℓ S.left) (r : Retract C A) (m : ℕ),
      End.of (r.r ≫ r.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
      GeometricFactorSplitting ℓ h C ∧
      ProEtale.IsLocallyFree (coeff ℓ S.left) ((ordinary ℓ S.left (2 * (d : ℤ))).obj C) ∧
      ∀ n, SupportGeometryMeeting ℓ h C s d Δ j ((perverseCohomology ℓ S.left h n).obj C)

variable {D : PerverseAction.{u,v} ℓ X} {B : ℤ → Heart ℓ X.left}
    {j : U ⟶ (geometricFiberOver X).left} [IsOpenImmersion j]
    [IrreducibleSpace (geometricFiberOver X).left]

/-- Specialization of the geometric support reduction to an arithmetic
stable grading, with the geometric reduction theorems as explicit premises. -/
theorem Stable.fullSupportMeeting (hB : D.Stable B)
    (avg : CharacterAverageStatement.{u,v}) (symm : CharacterSymmetryStatement.{u,v})
    (supp : StableSupportMeetingStatement.{u,v}) (geom : D.HasStableSupportGeometry j)
    (n : ℤ) : FullSupportMeeting j (geometricGrade (X := X) (B n)) := by
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let S := geometricFiberOver X
  let A := D.geometricTotal
  let := Fintype.ofFinite D.Γ
  obtain ⟨h, s, d, Δ, φ, τ, hdim, hΔ, hceil, hrefl, hφ, hτ, test⟩ := geom
  obtain ⟨C, r, m, he, real⟩ :=
    avg ℓ _ hE S h D.Γ 1 A d φ (D.geometricAction h) τ hφ hτ
  obtain ⟨hsplit, htop, hgeo⟩ := test C r m he real
  have hs := symm ℓ _ S h D.Γ 1 A C s d (D.geometricAction h) τ hrefl real
  have hp := hB.characterPiece h n
  refine supp ℓ _ hE S h D.Γ A C s d Δ (D.geometricAction h) τ real hdim hsplit hs hceil
    n _ _ hp real.2.2 htop U j hΔ ?_
  obtain ⟨t, ht, _⟩ := hp
  obtain ⟨q, _, hq⟩ := real.2.1 n
  obtain ⟨a, ha⟩ := hq _ t.i ht
  have : Mono a := mono_of_mono_fac ha
  intro E T i p hi hep hT
  exact hgeo n E T (i ≫ a) p inferInstance hep hT

/-- On the good open every simple factor of the restricted stable grade
has full support. No density hypothesis on that open is needed. -/
theorem Stable.fullSupportOn (hB : D.Stable B)
    (avg : CharacterAverageStatement.{u,v}) (symm : CharacterSymmetryStatement.{u,v})
    (supp : StableSupportMeetingStatement.{u,v}) (geom : D.HasStableSupportGeometry j)
    (hj : PreservesHeart ℓ j) (n : ℤ) :
    FullSupportFactors ((restrictHeart ℓ j hj).obj (geometricGrade (X := X) (B n))) := by
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let S := geometricFiberOver X
  have hne : ringChar (AlgebraicClosure k) ≠ ℓ := Fact.out
  exact FullSupportMeeting.restrict _ hE hne S.hom j hj
    (finiteLength _ hE ℓ hne S.left S.hom) (hB.fullSupportMeeting avg symm supp geom n)

end PerverseAction
end Langlands.Ngo.Nonstandard
