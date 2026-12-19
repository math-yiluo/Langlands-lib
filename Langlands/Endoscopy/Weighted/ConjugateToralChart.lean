import Langlands.Endoscopy.Weighted.ToralCentralizers
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.InnerAutomorphism

/-! # A chart of a rational torus from geometric conjugacy -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Pull back geometric characters along an isomorphism over the separable closure. -/
def chartPullback {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (C).obj T ≅ (C).obj U) : geometricCharacters U ≃ₗ[ℤ] geometricCharacters T :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun χ => c.hom ≫ χ
      invFun := fun χ => c.inv ≫ χ
      left_inv := fun χ => by simp
      right_inv := fun χ => by simp
      map_add' := fun χ ψ => Preadditive.comp_add _ _ _ _ _ _ }

/-- The character coordinates on the pinned torus intertwine its rational
Galois action and carry the Levi reflections to the specified reflections. -/
def PinnedChart {D : BasedDatum} (S : Set D.I) {Γ : Type v} [Group Γ]
    (r : Γ →* D.datum.Aut) (π : Gal(K/F) →* Γ)
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (P : GaloisPinningData F K M) (e : D.X ≃ₗ[ℤ] geometricCharacters P.torus) : Prop :=
  (∀ i, ∃ a ∈ S, ∀ y, P.rootDatum.reflection i (e y) = e (D.datum.reflection a y)) ∧
  ∀ σ y, characterLattice.galoisRepresentation F K P.torus σ (e y) =
    e ((r (π σ)).weightEquiv y)

/-- If conjugation puts the rational tangent vector on the pinned torus,
the pulled-back characters form a toral chart for its evaluations. -/
def ConjugateToralChartStatement {D : BasedDatum} (S : Set D.I) {Γ : Type v} [Group Γ]
    (r : Γ →* D.datum.Aut) {F : Type u} [Field F] (π : Gal(SeparableClosure F/F) →* Γ)
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (P : GaloisPinningData F (SeparableClosure F) M)
    (e : D.X ≃ₗ[ℤ] geometricCharacters P.torus) : Prop :=
  let L := SeparableClosure F
  let b := algebraBaseMap F L
  let R := GroupScheme.baseChange b
  let A := CommGroupScheme.baseChange b
  PinnedChart S r π P e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ M), Mono j.hom.hom →
    ∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ (R.obj M).X) (c : A.obj T ≅ A.obj P.torus),
      CommGroupScheme.groupHom c.hom ≫ R.map P.inclusion =
        R.map j ≫ ((R.obj M).innerIso g).hom →
    ∀ (x : lieKernel M F) (ξ : lieKernel (A.obj P.torus).toGrp L),
      Lie.targetMap (R.map P.inclusion) L ξ =
        Lie.targetMap ((R.obj M).innerIso g).hom L (Lie.kernelFieldExtension M x) →
    ∀ X : ToralPoint D L, (∀ y, X y = (Lie.characterValue (e y) ξ.val : DualNumber L).snd) →
      ToralChart S r π X (e.trans (chartPullback c))

end Langlands.Endoscopy.Weighted
