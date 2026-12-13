import Langlands.BaseChange.Unitary.SimilitudeGeometricGramInvariant

/-! # The norm class of a geometric stabilizer invariant -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits tensorNormUnits_scalar)
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P F : Type} [Field k] [Field K] [Field P] [Field F]
  [Algebra k K] [Algebra K P] [Algebra k F] [Algebra.IsQuadraticExtension K P]

theorem normQuotient_mul_self (x : NormQuotient k K P F) : x * x = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨(Units.map (Algebra.TensorProduct.includeRight : FixedAlgebra k K F →ₐ[K]
    CentralizerAlgebra k K P F).toMonoidHom u, 1), ?_⟩
  rw [resolution_apply, map_one, div_one, tensorNormUnits_scalar,
    Algebra.IsQuadraticExtension.finrank_eq_two, sq]

private theorem div_eq_iff_change {A : Type} [CommGroup A] (c d x : A) (hx : x * x = 1) :
    c / d = x ↔ d = x * c := by
  rw [div_eq_iff_eq_mul]
  constructor
  · intro h
    rw [h, ← mul_assoc, hx, one_mul]
  · intro h
    rw [h, ← mul_assoc, hx, one_mul]

variable {B E L : Type} [Field E] [Field L] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [Algebra k L] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  [FiniteDimensional K P] [FiniteDimensional k P] [IsGalois F E] [Algebra.IsSeparable K P]
  {σ : L ≃ₐ[k] L} {l : ℕ} {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g}
  {r : GramReference (R := F) (K := K) e σ l} {c d : NormQuotient k K P F}
  {y z : (s.baseChange (L ⊗[k] F)).similitudes}

local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "φ" => tensorMap k L ι

/-- The cocycle of a twisted conjugator represents the difference of the
 two Gram classes. Quadraticity permits either orientation. -/
theorem IsTwistedGramCoordinate.geometricInvariant_iff
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (h : IsCyclicAlgebra σ l) (hd : ResolutionDescent k K P L E σ l)
    (hs : Function.Surjective (tensorNormUnits K P (FixedAlgebra k K (L ⊗[k] E))))
    (hy : IsTwistedGramCoordinate r y c) (hz : IsTwistedGramCoordinate r z d)
    {b : (CentralizerAlgebra k K P E)ˣ} {u : (FixedAlgebra k K F)ˣ}
    (hb : tensorNormUnits K P (FixedAlgebra k K E) b = fixedUnitMap K ι u) :
    HasGeometricGramInvariant F e σ l (s.pointsMap φ y) (s.pointsMap φ z) b ↔
      d = QuotientGroup.mk u * c := by
  obtain ⟨w, a, ha, rfl⟩ := hy
  obtain ⟨v, a', ha', rfl⟩ := hz
  have he : resolution k K P E (b, (1 : Eˣ)) = fixedUnitMap K ι u := by
    rw [resolution_apply, map_one, div_one, hb]
  rw [TwistedGramWitness.geometricGramInvariant_iff hn h hs w v hb,
    hasGramBoundary_iff hd (ha.relative ha') he]
  exact div_eq_iff_change (A := NormQuotient k K P F) (QuotientGroup.mk a)
    (QuotientGroup.mk a') (QuotientGroup.mk u) (normQuotient_mul_self _)

end Langlands.BaseChange.Unitary.SimilitudeTorus
