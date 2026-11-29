import Langlands.BaseChange.TwistedLeviJacquet
import Langlands.BaseChange.RelativeCuspidalInduction
import Langlands.Representation.Geometric.ParabolicOrbitInductionTransport
import Langlands.Representation.Parabolic.NaturalFirstAdjointness

/-! # Relative parabolic and radical in the product-Levi coordinates -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Parabolic

universe v z

variable (E : Type v) [Field E] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The relative radical is the product of the block unipotent radicals. -/
theorem mem_relProjection_ker_iff (q : relParabolic E B (B.flatten S)) :
    q ∈ (relProjection E B (B.flatten S)).ker ↔ q.val ∈ refinedUnipotent E B S := by
  change relProjection E B (B.flatten S) q = 1 ↔ _
  rw [← (flattenedLeviEquiv E B S).map_eq_one_iff, relProjection_flattenedLeviEquiv]
  exact mem_refinedUnipotentRadical E B S _

/-- The relative diagonal section agrees with inclusion of the refined Levi. -/
theorem relLeviSection_val_flatten
    (h : (B.flatten S).parabolic E ≤ B.parabolic E) (m : (B.flatten S).Levi E) :
    (relLeviSection h m).val = (flattenedLeviEquiv E B S m).val := by
  apply B.leviEmbedding_injective E
  rw [relLeviSection_embedding, flattenedLeviEquiv_embedding]

variable {E} {B} {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- The two quotient maps impose the same coinvariant relations in the
original representation carrier. -/
theorem relativeJacquetRelations_eq (ρ : Representation ℂ (B.Levi E) V) :
    Jacquet.relations (ρ.comp (relParabolic E B (B.flatten S)).subtype)
        (relProjection E B (B.flatten S)).ker =
      Jacquet.relations ρ (refinedUnipotent E B S) := by
  rw [Jacquet.relations_eq_span, Jacquet.relations_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩
    exact ⟨⟨⟨u.val.val, (mem_relProjection_ker_iff E B S u.val).mp u.property⟩, w⟩, rfl⟩
  · rintro ⟨⟨u, w⟩, rfl⟩
    have hp : u.val ∈ relParabolic E B (B.flatten S) := by
      rw [relParabolic_eq_refinedParabolic]
      exact refinedUnipotent_le_parabolic E B S u.property
    exact ⟨⟨⟨⟨u.val, hp⟩, (mem_relProjection_ker_iff E B S _).mpr u.property⟩, w⟩, rfl⟩

/-- The relative and refined Jacquet carriers are canonically equivalent. -/
def relativeJacquetQuotientEquiv (ρ : Representation ℂ (B.Levi E) V) :
    RelJacquetModule (B.flatten S) ρ ≃ₗ[ℂ] RefinedJacquetModule B S ρ :=
  Submodule.quotEquivOfEq _ _ (relativeJacquetRelations_eq S ρ)

@[simp]
theorem relativeJacquetQuotientEquiv_mk (ρ : Representation ℂ (B.Levi E) V) (x : V) :
    relativeJacquetQuotientEquiv S ρ (relJacquetMk (B.flatten S) ρ x) =
      refinedJacquetMk B S ρ x :=
  Submodule.quotEquivOfEq_mk _ _ _ x

section Composite

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{v} p} (T : F.TopologicalData)
  (B : BlockShape n) (S : BlockRefinement B)

/-- The inverse half-modulus of refined Jacquet cancels the half-modulus of
refined induction on the coefficient representation. -/
def relativeJacquetInducingEquiv
    (h : (B.flatten S).parabolic F.Carrier ≤ B.parabolic F.Carrier)
    (ρ : Representation ℂ (B.Levi F.Carrier) V) :
    Representation.Equiv ((relJacquet h ρ).comp (relProjection F.Carrier B (B.flatten S)))
      ((refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S)
          (T.normalizedRefinedJacquet B S ρ)).comp
        (MulEquiv.subgroupCongr (relParabolic_eq_refinedParabolic F.Carrier B S)).toMonoidHom) :=
  Representation.Equiv.mk (relativeJacquetQuotientEquiv S ρ) (by
    intro q
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp
      (relParabolic F.Carrier B (B.flatten S)).subtype) (relProjection F.Carrier B (B.flatten S)).ker y
    let m := refinedLeviProjection F.Carrier B S
      (MulEquiv.subgroupCongr (relParabolic_eq_refinedParabolic F.Carrier B S) q)
    change relativeJacquetQuotientEquiv S ρ
        (relJacquet h ρ (relProjection F.Carrier B (B.flatten S) q)
          (relJacquetMk (B.flatten S) ρ x)) =
      (T.refinedLeviHalfModulus B S m : ℂ) •
        T.normalizedRefinedJacquet B S ρ m
          (relativeJacquetQuotientEquiv S ρ (relJacquetMk (B.flatten S) ρ x))
    rw [relJacquet_mk, relativeJacquetQuotientEquiv_mk, relativeJacquetQuotientEquiv_mk,
      relLeviSection_val_flatten F.Carrier B S, relProjection_flattenedLeviEquiv]
    exact FirstAdjointness.refinedJacquetMk_levi T B S ρ m x)

/-- Both induction–Jacquet composites act on the same ambient functions after
transport of the coefficient quotient. -/
def relativeInductionJacquetEquiv
    (h : (B.flatten S).parabolic F.Carrier ≤ B.parabolic F.Carrier)
    (ρ : Representation ℂ (B.Levi F.Carrier) V) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    (Induction.smoothInduced (relParabolic F.Carrier B (B.flatten S))
        ((relJacquet h ρ).comp (relProjection F.Carrier B (B.flatten S)))).Equiv
      (T.normalizedRefinedInduced B S (T.normalizedRefinedJacquet B S ρ)) := by
  letI := T.topology
  letI := T.leviTopologicalGroup B
  exact (Induction.smoothInducedEquiv _ (relativeJacquetInducingEquiv T B S h ρ)).trans
    (smoothInducedSubgroupCongr _ _ (relParabolic_eq_refinedParabolic F.Carrier B S) _)

set_option maxHeartbeats 600000 in
/-- The comparison applies the quotient equivalence to each section value. -/
theorem relativeInductionJacquetEquiv_eval
    (h : (B.flatten S).parabolic F.Carrier ≤ B.parabolic F.Carrier)
    (ρ : Representation ℂ (B.Levi F.Carrier) V) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∀ (f : Induction.SmoothFunctions (relParabolic F.Carrier B (B.flatten S))
        ((relJacquet h ρ).comp (relProjection F.Carrier B (B.flatten S)))) (g : B.Levi F.Carrier),
      Induction.eval (refinedParabolic F.Carrier B S)
          (refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S)
            (T.normalizedRefinedJacquet B S ρ)) (relativeInductionJacquetEquiv T B S h ρ f) g =
        relativeJacquetQuotientEquiv S ρ (Induction.eval
          (relParabolic F.Carrier B (B.flatten S))
          ((relJacquet h ρ).comp (relProjection F.Carrier B (B.flatten S))) f g) := by
  let _ := T.topology
  let _ := T.leviTopologicalGroup B
  intro f g
  let P := relParabolic F.Carrier B (B.flatten S)
  let Q := refinedParabolic F.Carrier B S
  let τ := refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S)
    (T.normalizedRefinedJacquet B S ρ)
  let hPQ : P = Q := relParabolic_eq_refinedParabolic F.Carrier B S
  let e := relativeJacquetInducingEquiv T B S h ρ
  let f' := Induction.smoothInducedEquiv P e f
  change Induction.eval Q τ (smoothInducedSubgroupCongr P Q hPQ τ f') g = _
  exact (smoothInducedSubgroupCongr_eval P Q hPQ τ f' g).trans
    (Induction.smoothInducedEquiv_eval P e f g)

end Composite

end Langlands.BaseChange.TwistedLeviPaleyWiener
