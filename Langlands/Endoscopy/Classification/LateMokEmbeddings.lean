import Langlands.Endoscopy.Classification.LateCMEmbedding
import Langlands.Endoscopy.Classification.LateFinite

/-! # Embedding choices for the ambient unitary group and its simple summands -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.Shimura Global.AdelicFunctoriality
open NumberField (IsTotallyReal IsTotallyComplex)

universe u v w i g r o
namespace Late

/-- The local embedding characters at the selected nonsplit places. -/
structure EmbeddingValues {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {S : Finset (FinitePlace F)}
    (t : ∀ p : S, FinitePlacesAbove E p.val) (κ : ℂˣ) where
  δ : ∀ p : S, (FiniteCompletion E (t p).val)ˣ →ₜ* ℂˣ
  restriction : ∀ p, CMRestrictionAt p.val (t p).val κ (δ p)

/-- Match the sign and the selected components, with a bound on finite ramification. -/
def EmbeddingValues.Matches {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {S : Finset (FinitePlace F)}
    {t : ∀ p : S, FinitePlacesAbove E p.val} {κ : ℂˣ}
    (a : EmbeddingValues t κ) (d : GlobalPacket.Unitary.Datum F E) : Prop :=
  d.κ = κ.val ∧ (∀ p, d.χ.finiteComponent (t p).val = a.δ p) ∧
    ∀ q : FinitePlace E, (∀ p, q ≠ (t p).val) →
      (κ = 1 ∨ Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal) → d.χ.IsUnramifiedAt q

end Late

open Late PacketTable.SimpleLifts in
/-- The embedding choices needed in `FiniteData` are simultaneously realizable in
standard ambient parity. The input consists entirely of local characters. -/
def LateMokEmbeddingsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (H : Base T),
    letI := H.real
    ∀ [IsTotallyComplex D.E] [Algebra.IsQuadraticExtension H.F D.E],
    x.G.kind = .unitary → (cmConjugation H.F D.E).toRingEquiv = D.c →
    Nonempty H.Embeddings ∧
    ∀ (S : Finset (FinitePlace H.F)) (t : ∀ p : S, FinitePlacesAbove D.E p.val),
    (∀ p (q : FinitePlacesAbove D.E p.val), q = t p) →
    let ε := fun n : ℕ => (-1 : ℂˣ) ^ (n - 1)
    ∀ (a : EmbeddingValues t 1)
      (s : ∀ j, EmbeddingValues t (ε x.G.degree * ε (D.entry j).degree))
      (b : ∀ j, EmbeddingValues t (ε x.G.degree * ε (B.factorRank x j).val *
        ε (B.factorLength x j).val)),
    ∃ A : H.Embeddings, a.Matches A.ambient ∧
      ∀ j, (s j).Matches (A.simple j) ∧ (b j).Matches (A.primary j)

end Langlands.Endoscopy.Classification
