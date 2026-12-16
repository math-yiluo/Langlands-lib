import Langlands.GroupScheme.StabilizerDescent
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.FpqcConjugationProof
import Langlands.GroupScheme.HomScheme.AdicBaseChange

/-! # Descent to the canonical isomorphism of stabilizers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open HomScheme SubgroupFunctor

variable {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S}
  {b : SchemeAction G Z} {x y : T ⟶ Z} {U V : Over T.left}
  {g : U ⟶ ((baseChange T.hom).obj G).X}

theorem Carries.restrict (hg : Carries b x y g) (a : V ⟶ U) : Carries b x y (a ≫ g) := by
  have h := congrArg (fun t => (Over.map T.hom).map a ≫ t) hg
  rw [SchemeAction.naturality, ← Category.assoc, map_basePoint, ← Category.assoc,
    map_basePoint] at h
  rw [Carries, baseChangePointsEquiv_naturality]
  exact h

/-- Conjugation identifies the stabilizer conditions on every refinement. -/
theorem Carries.isConjugatingPoint (hg : Carries b x y g) :
    IsConjugatingPoint (range (fibreInclusion b x)) (range (fibreInclusion b y)) g := by
  intro V a t
  have h := hg.restrict a
  unfold Carries at h
  rw [mem_range_fibreInclusion_iff, mem_range_fibreInclusion_iff, map_mul,
    map_mul, map_inv, ← h]
  exact fixed_iff_conj_fixed b _ _ _

/-- The difference of two transporters lies in the source stabilizer. -/
theorem Carries.difference (hg : Carries b x y g)
    {g' : U ⟶ ((baseChange T.hom).obj G).X} (hg' : Carries b x y g') :
    g⁻¹ * g' ∈ (range (fibreInclusion b x)).carrier U := by
  unfold Carries at hg hg'
  rw [mem_range_fibreInclusion_iff, map_mul, map_inv, SchemeAction.act_mul,
    hg', ← hg, ← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one]

variable [IsCommMonObj (fibreGroup b x).X]

/-- A formula for one fpqc transporter holds on every test with any transporter. -/
theorem canonicalTransport_of_fpqc [Flat U.hom] [Surjective U.hom] [QuasiCompact U.hom]
    (hg : Carries b x y g) (e : fibreGroup b x ≅ fibreGroup b y)
    (he : (baseChange U.hom).map (e.hom ≫ fibreInclusion b y) =
      conjugationFamily (fibreInclusion b x) g) : IsCanonicalTransport b x y e := by
  intro V g' hg'
  let W := Over.mk (pullback.fst V.hom U.hom ≫ V.hom)
  let a : W ⟶ V := Over.homMk (pullback.fst V.hom U.hom) rfl
  let c : W ⟶ U := Over.homMk (pullback.snd V.hom U.hom) pullback.condition.symm
  have : Flat a.left := inferInstanceAs (Flat (pullback.fst V.hom U.hom))
  have : Surjective a.left := inferInstanceAs (Surjective (pullback.fst V.hom U.hom))
  have : QuasiCompact a.left := inferInstanceAs (QuasiCompact (pullback.fst V.hom U.hom))
  apply evaluate_injective_of_flat_surjective a
  rw [evaluate_baseChange, evaluate_conjugationFamily, ← evaluate_baseChange c, he,
    evaluate_conjugationFamily]
  exact FpqcConjugation.conjugation_eq _ _ _ ((hg.restrict c).difference (hg'.restrict a))

theorem stabilizerDescent : StabilizerDescentStatement.{u} := by
  intro S G Z T _ b x y _ U _ _ _ g hg
  obtain ⟨e, he, hu⟩ := fpqcConjugation (fibreInclusion b x) (fibreInclusion b y)
    (isClosedSubgroup_fibreInclusion b x) (isClosedSubgroup_fibreInclusion b y)
    U g hg.isConjugatingPoint (fun _ a c => (hg.restrict a).difference (hg.restrict c))
  exact ⟨e, canonicalTransport_of_fpqc hg e he, fun d hd => hu d (hd U g hg)⟩

end Langlands.GroupScheme.ActionStabilizer
