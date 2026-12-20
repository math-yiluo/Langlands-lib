import Langlands.Ngo.Nonstandard.TorsorCount
import Langlands.Ngo.Counting.SchemeTraceProof
import Langlands.Galois.CoefficientIdentification

/-! # Stable compactly supported traces and simply transitive actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint AlgebraicGeometry.PointTopology

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X)

private theorem exists_stableFrobenius :
    ∃ F : CharacterOperators ℓ k G a 1, IsCharacterFrobenius ℓ k G a 1 F ∧
      ∀ hf : GroupoidCardinality.IsFinite (SchemeTwists k G a),
      ∀ j : PadicAlgCl ℓ ≃+* ℂ, j (characterTrace ℓ k G a 1 F) =
        (neutralOrder k G k : ℂ) * stableCard hf := by
  obtain ⟨hf, hc⟩ := schemeTrace ℓ k G X a
  obtain ⟨F, hF, ht⟩ := hc 1 (fun _ => rfl)
  refine ⟨F, hF, fun h j => ?_⟩
  change j (characterTrace ℓ k G a ((1 : componentGroup k G →* (PadicAlgCl ℓ)ˣ).comp
    (componentProjection k G)) F) = _
  rw [← ht]
  simp only [map_mul, map_natCast, GroupoidCardinality.weightedCard, map_sum, map_div₀,
    stableCard, twistWeight, MonoidHom.comp_apply, MonoidHom.one_apply, Units.val_one, map_one]
  rfl

/-- Geometric Frobenius on the simultaneous translation invariants. -/
def stableFrobenius : CharacterOperators ℓ k G a 1 :=
  (exists_stableFrobenius ℓ k G a).choose

theorem isCharacterFrobenius_stable :
    IsCharacterFrobenius ℓ k G a 1 (stableFrobenius ℓ k G a) :=
  (exists_stableFrobenius ℓ k G a).choose_spec.1

/-- Alternating compactly supported trace on the stable summands. -/
def stableTrace : PadicAlgCl ℓ := characterTrace ℓ k G a 1 (stableFrobenius ℓ k G a)

theorem stableTrace_eq (hf : GroupoidCardinality.IsFinite (SchemeTwists k G a))
    (j : PadicAlgCl ℓ ≃+* ℂ) :
    j (stableTrace ℓ k G a) = (neutralOrder k G k : ℂ) * stableCard hf :=
  (exists_stableFrobenius ℓ k G a).choose_spec.2 hf j

/-- On a geometric torsor the stable trace equals the order of the neutral
group, in the original coefficient field. -/
theorem stableTrace_of_torsor (ha : IsGeometricTorsor k G a) :
    stableTrace ℓ k G a = (neutralOrder k G k : PadicAlgCl ℓ) := by
  let := geometricAction k G a
  obtain ⟨hf, hc⟩ := stableCard_of_torsor _ _ (geometricAction_frobenius k G a) ha.1 ha.2
  let j := GaloisRepresentation.padicAlgClComplexEquiv ℓ
  apply j.injective
  rw [stableTrace_eq ℓ k G a hf, hc, mul_one, map_natCast]

/-- Stable trace comparison for torsor actions and isogenous neutral groups. -/
theorem stableTrace_eq_of_torsors (H : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom]
    {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b : SchemeAction H.toGrp Y) (ha : IsGeometricTorsor k G a) (hb : IsGeometricTorsor k H b)
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] :
    stableTrace ℓ k G a = stableTrace ℓ k H b := by
  rw [stableTrace_of_torsor ℓ k G a ha, stableTrace_of_torsor ℓ k H b hb,
    neutralOrder_eq_of_isogeny k G H q k]

end Langlands.Ngo.Nonstandard
