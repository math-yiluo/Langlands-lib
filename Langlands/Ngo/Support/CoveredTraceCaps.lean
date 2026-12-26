import Langlands.Ngo.Support.CupTracePullback
import Langlands.Ngo.Support.ProductCover
import Langlands.Ngo.Support.TraceProductCaps

/-! # Cap products on an equivariant quotient of a product -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.Ngo.Counting Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- The product has a finite étale Galois quotient mapping to the space by a
finite universal homeomorphism. Deck transformations are translations on the
first factor, and the composite is equivariant for the first-factor action. -/
def HasTranslationCover {K : Type u} [Field K]
    {G : GroupScheme (Spec (.of K))} {M : Over (Spec (.of K))} (a : SchemeAction G M) : Prop :=
  ∃ (Y Z U : Over (Spec (.of K))) (_ : IsProper Y.hom) (_ : IsProper Z.hom) (_ : IsProper U.hom)
    (p : Z ⟶ G.X) (q : Z ⟶ Y) (r : Z ⟶ U) (f : U ⟶ M)
    (_ : IsFinite r.left) (_ : Etale r.left) (_ : Surjective r.left)
    (_ : IsFinite f.left) (_ : IsUniversalHomeomorphism f.left)
    (Γ : Type u) (_ : Group Γ) (_ : Fintype Γ) (σ : Γ → (Z ≅ Z)),
    IsPullback p q (toPoint G.X) (toPoint Y) ∧
    (∀ g, (σ g).hom ≫ r = r) ∧ (∀ g h, (σ g).hom ≫ (σ h).hom = (σ (g * h)).hom) ∧
    ProEtale.IsGaloisAction r.left (fun g => (σ g).hom.left) ∧
    (∀ g, ∃ x : point K ⟶ G.X, let τ := (toPoint G.X ≫ x) * 𝟙 G.X
      ∃ (b : Y ⟶ Y), IsProper b.left ∧ (σ g).hom ≫ p = p ≫ τ ∧ (σ g).hom ≫ q = q ≫ b) ∧
    ∀ (T : Over (Spec (.of K))) (u : T ⟶ G.X) (z z' : T ⟶ Z),
      z' ≫ p = u * (z ≫ p) → z' ≫ q = z ≫ q → z' ≫ r ≫ f = a.act u (z ≫ r ≫ f)

/-- A geometric action on the target complex realizes the normalized
smooth trace along the given scheme action, in degree minus one. -/
def RealizesActionTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {H A : Db ℓ (point K).left} (c : H ⊗ A ⟶ A)
    {G : GroupScheme (Spec (.of K))} [IsProper G.X.hom] (d : ℕ)
    {M : Over (Spec (.of K))} [IsProper M.hom] (a : SchemeAction G M) : Prop :=
  let F := PadicAlgCl ℓ
  let W := (fiberHomology ℓ G.X d 1 : Type _)
  let B := fun m => ((pointDbGrade ℓ K m).obj A : Type (u+1))
  ∃ (i : A ≅ compactUnit ℓ M) (N : Over (Spec (.of K))) (_ : IsProper N.hom)
    (u : N ⟶ G.X) (v : N ⟶ M), IsPullback u v (toPoint G.X) (toPoint M) ∧
    let b : pointTotal ℓ K A ≃ₗ[F] compactTotal ℓ M :=
      DirectSum.congrLinearEquiv (fun m => ((pointDbGrade ℓ K m).mapIso i).toLinearEquiv)
    ∀ (t : CupTateIso ℓ G.X d (2 * d)) (e : compactGroup ℓ G.X (2 * d - 1) ≃ₗ[F] W),
      IsFiberHomologyEquiv ℓ G.X d t 1 e →
      ∃ J, IsProductIntegral ℓ u (a.act u v) d t J ∧
        ∀ w : W, ∃ α : (𝟙_ (Db ℓ (point K).left)) ⟦(1 : ℤ)⟧ ⟶ H,
          ∀ (m : ℤ) (z : B m),
            properTotalEquiv ℓ M (b (DirectSum.of B (m - 1) (pointCapMap ℓ K (capGenerator ℓ c α) m z))) =
              J (cupPullback ℓ u (compactIncl ℓ G.X (2 * d - 1) (e.symm w)) *
                cupPullback ℓ v (properTotalEquiv ℓ M (b (DirectSum.of B m z))))

/-- Descent of the multiplication trace generators in the presence of an
actual equivariant product cover and geometric realization of the cap. -/
def CoveredTraceCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    (L : Over (Spec (.of K))) [LocallyOfFiniteType L.hom] [QuasiCompact L.hom]
    [IsSeparated L.hom] (p q : L ⟶ G.X), IsPullback p q (toPoint G.X) (toPoint G.X) →
    ∀ D, IsGroupCapTrace ℓ G d p q D →
    ∀ (M : Over (Spec (.of K))) [IsProper M.hom] (a : SchemeAction G M),
      HasTranslationCover a → ∀ (H A : Db ℓ (point K).left) (c : H ⊗ A ⟶ A),
      RealizesActionTrace ℓ c d a → TranslationCapComparison ℓ c G d D

end Langlands.Ngo.Support
