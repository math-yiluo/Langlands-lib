import Langlands.Ngo.Nonstandard.Globalization
import Langlands.Ngo.Nonstandard.PureTrace

/-! # From auxiliary globalizations to arithmetic perverse gradings -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v
open AlgebraicGeometry CategoryTheory
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (C F : Db ℓ X.left) (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ)

/-- Independence over the integers of the trace families on isomorphism
classes of simple objects in the arithmetic perverse heart. -/
def SimpleTraceIndependent : Prop :=
  LinearIndepOn ℤ (classTrace ℓ X) (simpleClasses ℓ X (fun _ => True))

variable (h : ∀ x, GlobalizationsAt ℓ X C F x)
    (hC : PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w C)
    (hF : PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w F)
    (hind : SimpleTraceIndependent ℓ X)

include h hC hF hind

/-- Compare every perverse degree on the common base from auxiliary
globalizations at the places in its fiber products. -/
theorem gradedComparison_of_globalizations :
    GradedComparison (perverseGrading X.hom C) (perverseGrading X.hom F) := by
  refine common_pure_of_trace_eq ℓ X ι _ w C F hC hF hind ?_
  exact funext fun z => arithmeticTrace_eq_of_globalizations ℓ X C F h z.1.val z.1.property z.2

/-- Extend the comparison from the elliptic open, identifying the restricted
fine summands separately on each side. The lifts exclude boundary constituents. -/
theorem fineComparison_of_globalizations {Y : Scheme.{u}} (a : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (j : X.left ⟶ Y) [IsOpenImmersion j]
    (_base : j ≫ a = X.hom) (hj : PreservesHeart ℓ j)
    {E : Type u} [Field E] (D : SupportCover.{u,v} ℓ E j)
    (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ)
    (K L : ℤ → Heart ℓ Y) (sK : ∀ i, D.HasSupportedLift (K i)) (sL : ∀ i, D.HasSupportedLift (L i))
    (eK : ∀ i, (restrictHeart ℓ j hj).obj (K i) ≅ perverseGrading X.hom C i)
    (eL : ∀ i, (restrictHeart ℓ j hj).obj (L i) ≅ perverseGrading X.hom F i) :
    GradedComparison K L := by
  apply (gradedComparison_iff_of_cover j hj a D hE hne sK sL).mpr
  intro i
  obtain ⟨S, hK, hL⟩ := gradedComparison_of_globalizations ℓ X C F ι w h hC hF hind i
  exact ⟨S, hK.iso (eK i).symm (Iso.refl S), hL.iso (eL i).symm (Iso.refl S)⟩

/-- Trace comparison on the larger base from the identifications of the two
restricted complexes, including stalks at points outside the elliptic locus. -/
theorem fineTrace_eq_of_globalizations (Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (j : X.left ⟶ Y.left) [IsOpenImmersion j] (base : j ≫ Y.hom = X.hom)
    {E : Type u} [Field E] (D : SupportCover.{u,v} ℓ E j)
    (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ) (K L : Db ℓ Y.left)
    (sK : ∀ i, D.HasSupportedLift (perverseGrading Y.hom K i))
    (sL : ∀ i, D.HasSupportedLift (perverseGrading Y.hom L i))
    (eK : (pull ℓ j).obj K ≅ C) (eL : (pull ℓ j).obj L ≅ F)
    (n : ℕ) (y : Y.hom.fieldPoints (FiniteField.galoisExtension k n)) :
    arithmeticTrace ℓ Y n y K = arithmeticTrace ℓ Y n y L := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace X.left := j.isOpenEmbedding.isInducing.noetherianSpace
  let hY := hasMiddleCut k (.inl inferInstance) ℓ Fact.out Y.left Y.hom 0
  let hX := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have hj : PreservesHeart ℓ j := fun M =>
    ⟨le_pull ℓ j M.obj 0 M.property.1,
      ge_pull_open ℓ j (openExtensionStable ℓ j) Y.hom M.obj 0 M.property.2⟩
  have iso {P : Db ℓ Y.left} {Q : Db ℓ X.left} (e : (pull ℓ j).obj P ≅ Q) (i : ℤ) :
      Nonempty ((restrictHeart ℓ j hj).obj (perverseGrading Y.hom P i) ≅ perverseGrading X.hom Q i) := by
    obtain ⟨f⟩ := perverseCohomology_pull_open j Y.hom hY hX P i
    exact ⟨ObjectProperty.isoMk _ f ≪≫ (perverseCohomology ℓ X.left hX i).mapIso e⟩
  exact GradedComparison.arithmeticTrace_eq Y
    (fineComparison_of_globalizations ℓ X C F ι w h hC hF hind Y.hom j base hj D hE hne
      _ _ sK sL (fun i => (iso eK i).some) (fun i => (iso eL i).some)) n y

end Langlands.Ngo.Nonstandard
