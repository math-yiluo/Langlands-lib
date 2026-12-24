import Langlands.Endoscopy.Weighted.DiagramPinnedDescent
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.GroupScheme.Reductive.StarCompatibleInnerTwist
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Geometric comparisons from the based root data of centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

attribute [local instance] starActionBaseChangeAffine

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- A comparison of based data for two chosen geometric pinnings,
intertwining their star actions. -/
structure DiagramStarComparison (p : GaloisPinningData F K G) (q : GaloisPinningData F K H) where
  e : RootPairing.Equiv p.toSplitPinning.rootDatum q.toSplitPinning.rootDatum
  based : ∀ a, a ∈ p.toSplitPinning.base.support ↔
    e.indexEquiv a ∈ q.toSplitPinning.base.support
  star : ∀ σ : K ≃ₐ[F] K, e.comp (p.starAction σ).val = (q.starAction σ).val.comp e

namespace DiagramStarComparison

variable {p : GaloisPinningData F K G} {q : GaloisPinningData F K H}
  (C : DiagramStarComparison p q)

/-- The pinned lift with the specified action on the lattices. -/
def pinned : p.toSplitPinning.Iso q.toSplitPinning :=
  Classical.choose (pinnedIsomorphism K _ _ p.toSplitPinning q.toSplitPinning C.e C.based).exists

theorem character (χ : characterLattice p.toSplitPinning.torus) :
    C.pinned.torusIso.inv ≫ χ = C.e.weightMap χ := by
  have h := Classical.choose_spec
    (pinnedIsomorphism K _ _ p.toSplitPinning q.toSplitPinning C.e C.based).exists
  exact congrArg (fun z : characterLattice p.toSplitPinning.torus ≃ₗ[ℤ]
    characterLattice q.toSplitPinning.torus => z χ) h.1

theorem cocharacter (ν : cocharacterLattice p.toSplitPinning.torus) :
    ν ≫ C.pinned.torusIso.hom = C.e.coweightEquiv.symm ν := by
  have h := Classical.choose_spec
    (pinnedIsomorphism K _ _ p.toSplitPinning q.toSplitPinning C.e C.based).exists
  exact congrArg (fun z : cocharacterLattice p.toSplitPinning.torus ≃ₗ[ℤ]
    cocharacterLattice q.toSplitPinning.torus => z ν) h.2.1

open StarCompatibleInnerTwist

/-- The pinned lift over an algebraically closed extension has inner
Galois discrepancies on the source, witnessed by actual group points. -/
theorem innerComparison [IsAlgClosed K] : DiagramInnerComparison C.pinned.groupIso := by
  intro σ
  let E := Comparison.ofPinnedIso p q C.pinned
  obtain ⟨A, j, hj⟩ := adjointQuotientExistence K _ q.isConnectedReductive
  let : IsClosedImmersion q.toSplitPinning.inclusion.hom.hom.left := q.isMaximalTorus.2.1
  obtain ⟨y, hy⟩ := q.toSplitPinning.exists_adjointPoint_of_weylImage hj
    (twistIso p q E σ) (twistTorusIso p q E σ) (inclusion_comp_twistIso p q E σ)
    (characterAut_twistTorusIso_mem_weylImage p q E σ C.e
      (fun χ => (C.character χ).symm) C.based (C.star σ))
  let := hj.surjective
  let := hj.locallyOfFinitePresentation
  obtain ⟨t, ht⟩ := exists_rationalPointLift j y
  rw [← ht, SplitPinning.innerAction_basePointIso_lift hj t] at hy
  let ψ := C.pinned.groupIso
  refine ⟨t ≫ ψ.inv.hom.hom, ?_⟩
  apply Iso.ext
  apply (cancel_epi ψ.inv).mp
  rw [Iso.trans_hom, ← Category.assoc, ← innerIso_hom_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact congrArg Iso.hom hy.symm


end DiagramStarComparison

end Langlands.Endoscopy.Weighted
