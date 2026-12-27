import Langlands.Stabilization.Local.Weighted.Expansions.TorusNormImage
import Langlands.LocalField.PadicBridge

/-! # Untwisting with an auxiliary group given by field norm equations -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open scoped PadicField.CanonicalLocalField

universe u

/-- Data for the product of the blocks of III.2.2 (2)–(3). -/
structure NormPresentation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (I : Type) where
  N : ℕ
  positive : 0 < N
  J : Type u
  [finite : Fintype J]
  E : J → (I → ZMod N) → IntermediateField F.Carrier (AlgebraicClosure F.Carrier)
  abelian : ∀ j m, FiniteDimensional F.Carrier (E j m) ∧ IsAbelianGalois F.Carrier (E j m)

attribute [instance] NormPresentation.finite

namespace NormPresentation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {I : Type} [Fintype I]
  {T : Type u} [CommGroup T] (P : NormPresentation F I)

abbrev Blocks := ∀ j, normBlock (P.E j)

abbrev D (i : T →* (I → F.Carrierˣ)) := torusPullback i (normBlockProduct P.E)

abbrev f (i : T →* (I → F.Carrierˣ)) := torusProjection i (normBlockProduct P.E)

end NormPresentation

/-- The non-archimedean rational torus image lemma followed by the
untwisting construction, with an embedding over a splitting field given. -/
def NormUntwistingStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {I : Type} [Fintype I]
    {T : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
    (i : T →* (I → F.Carrierˣ)) (U : OpenSubgroup T) [Finite (T ⧸ U.toSubgroup)],
    _root_.Topology.IsEmbedding i →
    ∃ P : NormPresentation F I, (P.f i).range = U.toSubgroup ∧
      ∀ [TopologicalSpace P.Blocks] [IsTopologicalGroup P.Blocks] [T2Space P.Blocks]
        {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
        [IsTopologicalGroup H] {θ : G ≃* G} (A : TwistExtension θ H T),
        (∀ t, t ∈ U ↔ A.GeneratedAt t) →
        IsClosed (torusPullback A.q (P.f i) : Set (H × P.D i)) ∧
        ∃ B : TwistExtension θ (torusPullback A.q (P.f i)) (P.D i),
          (∀ g, (B.i g).val = (A.i g, 1)) ∧ (∀ h, B.q h = h.val.2) ∧ B.t.val.1 = A.t ∧
          B.Untwists

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormUntwistingStatement
