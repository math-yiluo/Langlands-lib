import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.SimultaneousTransfer.SourceRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- The moving discriminant is unchanged by rational conjugation. -/
def DiscriminantConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (g p : rationalPoints G),
      sqrtDiscriminant α ((rationalTwist α).conj g p) = sqrtDiscriminant α p

/-- Common strong regularity forces the whole twisted centralizer to lie in the Levi. -/
def LeviCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M)
    (L : LeviCoordinates α β) (p : L.regular),
      ((rationalTwist β).centralizer p.val.val).map L.chart.i.toMonoidHom =
        (rationalTwist α).centralizer (L.ambient p).val

section
variable {A B : Type u} [Group A] [Group B]

theorem componentIndex_eq_relIndex (H Z : Subgroup A) : componentIndex H Z = H.relIndex Z :=
  Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (H.subgroupOf Z))

private theorem transportIndex [TopologicalSpace A] [TopologicalSpace B]
    {H Z : Subgroup A} {J Y : Subgroup B} (i : A →* B) (inj : Function.Injective i)
    (full : Z.map i = Y) (e : H ≃ₜ* J) (he : ∀ a, (e a).val = i a.val) :
    componentIndex J Y = componentIndex H Z := by
  have neutral : H.map i = J := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← show (e ⟨a, ha⟩).val = i a from he ⟨a, ha⟩]
      exact (e _).property
    · intro hx
      obtain ⟨a, ha⟩ := e.surjective ⟨x, hx⟩
      exact ⟨a.val, a.property, (he a).symm.trans (congrArg Subtype.val ha)⟩
  rw [componentIndex_eq_relIndex, componentIndex_eq_relIndex, ← full, ← neutral]
  exact Subgroup.relIndex_map_map_of_injective H Z inj

private theorem conjugateCentralizer {X : Type u} (C : TwistedSpace A X) (p : X) (g : A) :
    (C.centralizer p).map (MulAut.conj g⁻¹).toMonoidHom = C.centralizer (C.conj g p) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    change C.conj (g⁻¹ * a * g⁻¹⁻¹) (C.conj g p) = C.conj g p
    rw [inv_inv, ← C.conj_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, C.conj_mul]
    exact congrArg (C.conj g) (show C.conj a p = p from ha)
  · intro hx
    refine ⟨g * x * g⁻¹, ?_, ?_⟩
    · change C.conj (g * x * g⁻¹) p = p
      rw [C.conj_mul, C.conj_mul, show C.conj x (C.conj g p) = C.conj g p from hx,
        ← C.conj_mul, mul_inv_cancel]
      exact (C.centralizer p).one_mem
    · change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
      group
end

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {α : G ≅ G} {β : M ≅ M} {D : Source α} {R : Source β} {L : LeviCoordinates α β}

/-- The full and neutral centralizers transport together under conjugation. -/
theorem Source.index_conj (coh : D.Coherent) (p q : Regular α) (g : rationalPoints G)
    (eq : (rationalTwist α).conj g p.val = q.val) : D.index q = D.index p := by
  obtain ⟨e, he, _⟩ := coh p q g eq
  have hc := conjugateCentralizer (rationalTwist α) p.val g
  rw [eq] at hc
  exact transportIndex _ (MulAut.conj g⁻¹).injective hc e (by simpa using he)

/-- The same index occurs in the Levi and the ambient matching summands. -/
theorem SourceRestriction.index [CharZero F] (r : SourceRestriction L D R)
    (full : LeviCentralizerStatement.{u}) (p : L.regular) : D.index (L.ambient p) = R.index p.val := by
  obtain ⟨e, he, _⟩ := r.common p
  exact transportIndex L.chart.i.toMonoidHom L.chart.inj (full G M α β L p) e he

/-- The character law on normalized evaluations of quotient classes. -/
theorem Source.eval_conj [CharZero F] [IsAffineHom G.X.hom] (coh : D.Coherent)
    (h : D.Converges) (disc : DiscriminantConjugacyStatement.{u})
    (law : OrbitalCharacterStatement.{u,u}) (p q : Regular α) (g : rationalPoints G)
    (eq : (rationalTwist α).conj g p.val = q.val) (x : (D.tests h).Q) :
    (D.tests h).eval q x = ((D.ω g)⁻¹ : ℂˣ).val * (D.tests h).eval p x := by
  obtain ⟨e, he, hp⟩ := coh p q g eq
  obtain ⟨f, rfl⟩ := (D.tests h).kernel.mkQ_surjective x
  change SchwartzBruhat (rationalPoints G) at f
  change sqrtDiscriminant α q.val * orbital (rationalTwist α) q.val (D.le q) (D.neutral q) D.ω f =
    ((D.ω g)⁻¹ : ℂˣ).val * (sqrtDiscriminant α p.val *
      orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f)
  have same : sqrtDiscriminant α q.val = sqrtDiscriminant α p.val := eq ▸ disc G α g p.val
  have orb : orbital (rationalTwist α) q.val (D.le q) (D.neutral q) D.ω f =
      ((D.ω g)⁻¹ : ℂˣ).val * orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f := by
    have general (z : rationalPoints G) (hz : (rationalTwist α).conj g p.val = z)
        (hz' : neutralPoints (D.model q).i ≤ (rationalTwist α).centralizer z) :
        orbital (rationalTwist α) z hz' (D.neutral q) D.ω f =
        ((D.ω g)⁻¹ : ℂˣ).val * orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f := by
      subst z
      exact (law _ _ g _ _ (D.le p) hz' D.dg (D.neutral p) (D.neutral q) e he hp D.ω f).1
    exact general q.val eq (D.le q)
  rw [same, orb, mul_left_comm]

end Langlands.Endoscopy.SimultaneousTransfer
