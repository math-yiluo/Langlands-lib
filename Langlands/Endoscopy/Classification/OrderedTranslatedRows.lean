import Langlands.Endoscopy.Classification.OrderedOrbital
import Langlands.Endoscopy.SimultaneousTransfer.LeviForward

/-! # Central translations of ordered rational rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
open GroupScheme SimultaneousTransfer
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe u g

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {Y V : StableSpace F}
  {A P N B Q R : LocalGroup.{g}} {O : OrderedOrbits A P N} {U : OrderedOrbits B Q R}
  {a : LocalMatching X Y} {m : LocalMatching M V}

/-- The two rational central shifts have a common lift through the pinned
Levi norm torus over the algebraic closure. -/
structure CentralNorm (m : LocalMatching M V) (z : rationalPoints M.G)
    (w : rationalPoints V.J) : Prop where
  source : z ∈ (center M.G).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  auxiliary : w ∈ (center V.J).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  projected : V.E.project w ∈ (center V.H).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  torus : ∃ t, m.N.chart.sourceT t = baseChangeBasePoint (toAlgebraicClosure F) M.G z ∧
    m.N.chart.targetT (m.N.chart.ξPoints t) =
      baseChangeBasePoint (toAlgebraicClosure F) V.H (V.E.project w)

/-- A comparison on complete lists of rational classes. The target list is
indexed by pairs and the conjugation takes place in the auxiliary group. -/
def Classes.Reindex (C : O.Classes a) (D : U.Classes m)
    (L : LeviCoordinates X.α M.α) (W : AuxiliaryLevi Y.E V.E)
    (z : rationalPoints M.G) (w : rationalPoints V.J) (n : ℕ)
    (δ : a.N.rows Y.E) (γ₀ : m.N.rows V.E) : Prop :=
  (∃ e : Fin (U.source (D.row γ₀)).count ≃ Fin (O.source (C.row δ)).count,
    ∀ i, ∃ x, (rationalTwist X.α).conj x (L.chart.j (z^n * (D.source γ₀ i).val.val)) =
      (C.source δ (e i)).val.val) ∧
  (∃ e : (Fin (U.pos (D.row γ₀)).count × Fin (U.neg (D.row γ₀)).count) ≃
      (Fin (O.pos (C.row δ)).count × Fin (O.neg (C.row δ)).count),
    ∀ i, ∃ x, (rationalTwist Y.φ).conj x (W.up.chart.j (w^n * (D.target γ₀ i).val.val)) =
      (C.target δ (e i)).val.val)

/-- At any power where the translated Levi auxiliary point belongs to the
ambient geometric class, compare both transversals at once. -/
def TranslatedRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {X M : SourceSpace F} {Y V : StableSpace F}
    {A P N B Q R : LocalGroup.{g}} {O : OrderedOrbits A P N} {U : OrderedOrbits B Q R}
    {a : LocalMatching X Y} {m : LocalMatching M V}
    (C : O.Classes a) (D : U.Classes m)
    (L : LeviCoordinates X.α M.α) (W : AuxiliaryLevi Y.E V.E)
    (z : rationalPoints M.G) (w : rationalPoints V.J),
    CentralNorm m z w → LeviMatching.Forward L W.down a.N m.N → m.N.GaloisStable →
    ∀ (n : ℕ) (δ : a.N.rows Y.E) (γ₀ : m.N.rows V.E),
      geometricConjugate Y.φ (W.up.chart.j (w^n * γ₀.val.val)) δ.val.val →
      C.Reindex D L W z w n δ γ₀

end Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
