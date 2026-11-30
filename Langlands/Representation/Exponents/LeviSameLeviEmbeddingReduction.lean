import Langlands.Representation.Exponents.LeviConjugateEmbedding
import Langlands.Representation.Exponents.LeviCarrierTransport
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Common-universe association and the prescribed Levi embedding -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance sameLeviEmbeddingAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}

/-- A common irreducible constituent and a cuspidal embedding, possibly with
an inducing carrier larger than the original one, recover an embedding with
the original inducing representation and the original Levi inclusion.
The full association theorem remains an explicit input. -/
theorem exists_sameLevi_embedding_of_common_constituent
    (hAssociation : LeviSupercuspidalInductionAssociationStatement.{u, max u v})
    (hG : IsConnectedReductive G)
    (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r))
    (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication lQ rQ)) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    haveI : LocallyCompactSpace (rationalPoints M) :=
      leviPoints_locallyCompactSpace p l hp hl
    haveI : NonarchimedeanGroup (rationalPoints M) :=
      leviPoints_nonarchimedeanGroup p l hp hl
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
    haveI : LocallyCompactSpace (rationalPoints L) :=
      leviPoints_locallyCompactSpace q lQ hq hlQ
    haveI : NonarchimedeanGroup (rationalPoints L) :=
      leviPoints_nonarchimedeanGroup q lQ hq hlQ
    ∀ (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
      (ρ' : SmoothRep.{0, u, max u v} ℂ (rationalPoints L)),
      ρ.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
      ρ'.IsIrreducible →
      (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
        (p₁ : P₁ ⟶ L) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
        (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
        (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
        (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
        ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ')) →
      ∀ σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
        σ.IsIrreducible →
        SmoothRep.IsSubquotient σ ((leviInductionFunctor p l r hp hr hl hmul).obj ρ) →
        (∃ f : σ ⟶ (leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ',
          Function.Injective (SmoothRep.hom f)) →
        ∃ (Q₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (q₁ : Q₁ ⟶ G) (l₁ : M ⟶ Q₁) (r₁ : U₁ ⟶ Q₁)
          (hq₁ : IsParabolicSubgroup q₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          l₁ ≫ q₁ = l ≫ p ∧
          ∃ f : σ ⟶ (leviInductionFunctor q₁ l₁ r₁ hq₁ hr₁ hl₁ hmul₁).obj ρ,
            Function.Injective (SmoothRep.hom f) := by
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) :=
    leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) :=
    leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
  have : LocallyCompactSpace (rationalPoints L) :=
    leviPoints_locallyCompactSpace q lQ hq hlQ
  have : NonarchimedeanGroup (rationalPoints L) :=
    leviPoints_nonarchimedeanGroup q lQ hq hlQ
  intro ρ ρ' hρ hρsc hρ' hρ'sc σ hσ hsub ⟨f, hf⟩
  let ρup := SmoothRep.universeLift.{u} ρ
  have hρup : ρup.IsIrreducible :=
    (SmoothRep.isIrreducible_universeLift_iff ρ).mpr hρ
  have hρupsc : ∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
      (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
      (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
      (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
      (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
      ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρup) := by
    intro P₁ M₁ U₁ p₁ l₁ r₁ hp₁ hl₁ hr₁ hmul₁ hproper
    exact (jacquet_subsingleton_iff_of_equiv p₁ l₁ r₁ hp₁ hl₁ hr₁ hmul₁
      (SmoothRep.universeLiftEquiv.{u} ρ)).mp
      (hρsc P₁ M₁ U₁ p₁ l₁ r₁ hp₁ hl₁ hr₁ hmul₁ hproper)
  have hsubup := hsub.of_iso_right (leviInductionUniverseLiftIso p l r hp hl hr hmul ρ)
  have hsub' : SmoothRep.IsSubquotient σ
      ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ') :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨f, hf⟩
  have h := hAssociation k G hG P M N Q L U p l r hp hl hr hmul
    q lQ rQ hq hlQ hrQ hmulQ ρup ρ' hρup hρupsc hρ' hρ'sc
  have hcommon : ∃ τ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      τ.IsIrreducible ∧
      SmoothRep.IsSubquotient τ ((leviInductionFunctor p l r hp hr hl hmul).obj ρup) ∧
      SmoothRep.IsSubquotient τ ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ') :=
    ⟨σ, hσ, hsubup, hsub'⟩
  obtain ⟨g, e, he, T, hT⟩ := (h.2.out 1 4).mpr hcommon
  let T₀ : ρ ≃ₗ[ℂ] ρ' := (SmoothRep.universeLiftEquiv.{u} ρ).toLinearEquiv.trans T
  apply exists_parabolic_embedding_of_associated hG (l ≫ p) q lQ rQ hq hlQ hrQ hmulQ
    e g he ρ ρ' T₀ ?_ σ hσ ⟨SmoothRep.hom f, hf⟩
  intro m x
  exact hT m ((SmoothRep.universeLiftEquiv.{u} ρ) x)

end Langlands.Aubert.General.RepresentedParabolic
