import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceTraceReduction

/-!
# The two-place character identity from the trace identity at arithmetic local models

The two-place trace identity is only needed at the local models that come from a global
division algebra: the completion `K_v` of a number field and the algebra `K_v ⊗[K] A`, for a
central division algebra `A` over `K` that is a division algebra at two finite places `v`, `w`
and split at all other places. The globalization of local division algebras
(`twoPlaceDivisionGlobalization`), the transport of the character identity between isomorphic
local models (`HasTwoPlaceCharacterIdentity.of_localModel`) and the reduction to scalar
characters of finite order then give the two-place character identity in general. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.Global Langlands.Classification
open Shimura.FiniteUnitary (IsDivisionAt IsSplitAt)
open scoped TensorProduct

universe u uV uW

/-- **The two-place trace identity at the arithmetic local models.** For every number field
`K`, central algebra `A` of dimension `n ^ 2 > 1` over `K` which is a division algebra, a
division algebra at two finite places `v ≠ w`, split at the other finite places and at the
infinite places, a third finite place `u`, every division algebra `D` over `K_v` isomorphic to
`K_v ⊗[K] A`, and every irreducible admissible representation `B` of `Dˣ` with a scalar
character of finite order, the conclusion of the two-place trace identity holds. -/
def TwoPlaceLocalModelTraceIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] (v w u : FinitePlace K) (n : ℕ),
    1 < n → v ≠ w → v ≠ u → w ≠ u → Module.finrank K A = n ^ 2 →
    (∀ x : A, x ≠ 0 → IsUnit x) → IsDivisionAt K A v → IsDivisionAt K A w →
    (∀ p : FinitePlace K, p ≠ v → p ≠ w → IsSplitAt K A p n) →
    Nonempty (InfiniteAdeles K ⊗[K] A ≃ₐ[InfiniteAdeles K]
      Matrix (Fin n) (Fin n) (InfiniteAdeles K)) →
    letI := FiniteCompletion.valuativeRel v
    haveI := FiniteCompletion.isNonarchimedeanLocalField v
    ∀ (D : Type) [DivisionRing D] [Algebra (FiniteCompletion K v) D]
      [FiniteDimensional (FiniteCompletion K v) D] [Algebra.IsCentral (FiniteCompletion K v) D]
      [TopologicalSpace D] [IsModuleTopology (FiniteCompletion K v) D],
      (FiniteCompletion K v ⊗[K] A ≃ₐ[FiniteCompletion K v] D) →
      ∀ B : SmoothRep.{0, 0, 0} ℂ Dˣ, B.representation.IsIrreducible →
        IsAdmissible B.representation →
        (∃ ω : (FiniteCompletion K v)ˣ →* ℂˣ,
          HasScalarCharacter B.representation
            (Units.map (algebraMap (FiniteCompletion K v) D : FiniteCompletion K v →* D)) ω ∧
            ∃ k : ℕ, 0 < k ∧ ω ^ k = 1) →
        HasTwoPlaceTraceIdentity (FiniteCompletion K v) D (n - 1) B

set_option maxHeartbeats 2100000 in
/-- **The two-place character identity from the arithmetic local models.** -/
theorem divisionTwoPlaceIdentity_of_localModels
    (hintegral : DivisionMatchingIntegralStatement.{0})
    (hloc : TwoPlaceLocalModelTraceIdentity) :
    DivisionTwoPlaceIdentityStatement.{u, uV, uW} := by
  refine divisionTwoPlaceIdentity_of_finiteOrder.{u, uV, uW} ?_
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn hn1 B hB hBa hχ
  obtain ⟨K, _, _, _, v, w, r, A, e, a, hvw, hvr, hwr, hAn, hunit, hv, hw, hsplit, hsInf, he,
    he', ha, hscalar⟩ := twoPlaceDivisionGlobalization.{u} F D n hn
  let P := FiniteCompletion K v
  let C := P ⊗[K] A
  let : CharZero P := Algebra.charZero_of_charZero K P
  let : ValuativeRel P := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField P := FiniteCompletion.isNonarchimedeanLocalField v
  let : TopologicalSpace C := moduleTopology P C
  let : IsModuleTopology P C := ⟨rfl⟩
  let : DivisionRing C := DivisionRing.ofIsUnitOrEqZero fun x =>
    (em (x = 0)).elim Or.inr fun hx => Or.inl (hv x hx)
  let : Algebra.IsCentral P C :=
    inferInstanceAs (Algebra.IsCentral P (Langlands.Brauer.baseChange P A))
  let : FiniteDimensional P C :=
    inferInstanceAs (FiniteDimensional P (Langlands.Brauer.baseChange P A))
  have hCp : Module.finrank P C = n ^ 2 :=
    (Algebra.finrank_eq_of_equiv_equiv e a (RingHom.ext fun x => (hscalar x).symm)).trans hn
  obtain ⟨hcont, hcont'⟩ := ha
  let eD : Cˣ ≃ₜ* Dˣ := divisionUnitsRingEquiv a hcont hcont'
  let Bp := B.pullback eD
  have hBp : Bp.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ eD).2 hB
  have hBpa : IsAdmissible Bp.representation := isAdmissible_comp_continuousMulEquiv _ eD hBa
  obtain ⟨χ, hχB, k, hk, hχk⟩ := hχ
  let χp := χ.comp (Units.map e.toMonoidHom)
  have hχp : HasScalarCharacter Bp.representation (Units.map (algebraMap P C)) χp := by
    intro z x
    have hz : eD (Units.map (algebraMap P C) z) = Units.map (algebraMap F D)
        (Units.map e.toMonoidHom z) := Units.ext (hscalar (z : P))
    change B.representation (eD (Units.map (algebraMap P C) z)) x = _
    rw [hz]
    exact hχB _ x
  obtain ⟨B₀, hB₀, hB₀a, hχ₀, ⟨eB₀⟩⟩ := exists_small_divisionRepresentation P C Bp hBp hBpa hχp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTr : HasTwoPlaceTraceIdentity P C m B₀ :=
    hloc K A v w r (m + 1) hn1 hvw hvr hwr hAn hunit hv hw hsplit hsInf C AlgEquiv.refl B₀
      hB₀ hB₀a ⟨χp, hχ₀, k, hk, MonoidHom.ext fun z => by
        rw [MonoidHom.pow_apply]
        change (χ (Units.map e.toMonoidHom z)) ^ k = 1
        rw [← MonoidHom.pow_apply, hχk]
        rfl⟩
  have hSmallB : HasTwoPlaceCharacterIdentity.{0, 0, 0} (F := P) (m + 1) B₀ :=
    hasTwoPlaceCharacterIdentity_of_traceIdentityAt hintegral hCp B₀ hTr
  have hrep : Bp.representation.comp eD.symm.toMonoidHom = B.representation := by
    ext g x
    change B.representation (eD (eD.symm g)) x = B.representation g x
    rw [eD.apply_symm_apply]
  have eB : Representation.Equiv (B₀.representation.comp (Units.map a.symm.toMonoidHom))
      B.representation := by
    rw [← hrep]
    exact SmoothRep.pullbackEquiv eD.symm eB₀.symm
  have hscalar' (z : F) : a.symm (algebraMap F D z) = algebraMap P C (e.symm z) := by
    apply a.injective
    rw [a.apply_symm_apply, hscalar, e.apply_symm_apply]
  exact hSmallB.of_localModel e.symm a.symm he' he hcont' hcont hscalar' eB

end Langlands.JacquetLanglands
