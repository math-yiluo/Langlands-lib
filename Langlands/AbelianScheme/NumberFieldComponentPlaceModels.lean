import Langlands.AbelianScheme.NumberFieldFiniteEtaleTraitModels
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes

/-! # Models at finite places of connected components and their étale maps -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Global Langlands.AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.AbelianScheme

variable {K : Type u} [Field K] [NumberField K]

/-- A connected component of a locally noetherian scheme over `K`, with the
restricted structure morphism. -/
abbrev componentOver (X : Over (Spec (.of K))) [IsLocallyNoetherian X.left]
    (c : _root_.ConnectedComponents X.left) : Over (Spec (.of K)) :=
  Over.mk (componentι X.left c ≫ X.hom)

/-- The restriction of a morphism over `K` to a source component and the
component containing its image. -/
def componentOverHom {X Y : Over (Spec (.of K))} [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) (c : _root_.ConnectedComponents X.left) :
    componentOver X c ⟶ componentOver Y (componentMap f.left c) :=
  Over.homMk (componentHom f.left c) (by
    change componentHom f.left c ≫ componentι Y.left (componentMap f.left c) ≫ Y.hom =
      componentι X.left c ≫ X.hom
    rw [componentHom_ι_assoc, Over.w])

omit [NumberField K] in
/-- The restriction of an étale morphism over `K` to a component is étale. -/
theorem componentOverHom_etale {X Y : Over (Spec (.of K))} [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) [Etale f.left]
    (c : _root_.ConnectedComponents X.left) : Etale (componentOverHom f c).left := by
  change Etale (componentHomTo f.left c (componentMap f.left c) rfl)
  unfold componentHomTo
  infer_instance

/-- **Models at finite places of components with étale maps.** Let finitely many
locally noetherian schemes `X i` over a number field `K` have finitely many
connected components, each smooth and proper over `K` and carrying an abelian
scheme. Let finitely many étale morphisms `f a : X (src a) ⟶ X (tgt a)` over `K`
be given. Outside a finite set of finite places, at each place `v`, every
component has a smooth proper model over the localization at `v` with generic
fibre the component and an abelian scheme extending the given one, and the
restriction of each `f a` to a component extends to a finite étale morphism of
models over the localization. -/
theorem exists_componentPlaceModels_with_etaleMaps {I : Type v} [Finite I]
    {α : Type w} [Finite α] (X : I → Over (Spec (.of K)))
    [∀ i, IsLocallyNoetherian (X i).left] [∀ i, Finite (_root_.ConnectedComponents (X i).left)]
    (hsp : ∀ i c, Smooth (componentOver (X i) c).hom ∧ IsProper (componentOver (X i) c).hom)
    (A : ∀ i c, AbelianScheme (componentScheme (X i).left c))
    (src tgt : α → I) (f : ∀ a, X (src a) ⟶ X (tgt a)) (hf : ∀ a, Etale (f a).left) :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S →
      ∃ (𝒳 : ∀ i, _root_.ConnectedComponents (X i).left → Scheme.{u})
        (p : ∀ i c, 𝒳 i c ⟶ Spec (.of (v.valuationSubringAtPrime K)))
        (j : ∀ i c, componentScheme (X i).left c ⟶ 𝒳 i c)
        (B : ∀ i c, AbelianScheme (𝒳 i c))
        (F : ∀ a c, 𝒳 (src a) c ⟶ 𝒳 (tgt a) (componentMap (f a).left c)),
        (∀ i c, Smooth (p i c) ∧ IsProper (p i c) ∧
          IsPullback (j i c) (componentOver (X i) c).hom (p i c) (placeGenericMap v) ∧
          Nonempty ((Langlands.AbelianScheme.baseChange (j i c)).obj (B i c) ≅ A i c)) ∧
        ∀ a c, Etale (F a c) ∧ IsFinite (F a c) ∧
          F a c ≫ p (tgt a) (componentMap (f a).left c) = p (src a) c ∧
          j (src a) c ≫ F a c = componentHom (f a).left c ≫ j (tgt a) (componentMap (f a).left c) := by
  let ι' := Σ i, _root_.ConnectedComponents (X i).left
  let α' := Σ a, _root_.ConnectedComponents (X (src a)).left
  let X' : ι' → Over (Spec (.of K)) := fun k => componentOver (X k.1) k.2
  have : ∀ k : ι', Smooth (X' k).hom := fun k => (hsp k.1 k.2).1
  have : ∀ k : ι', IsProper (X' k).hom := fun k => (hsp k.1 k.2).2
  let source : α' → ι' := fun b => ⟨src b.1, b.2⟩
  let target : α' → ι' := fun b => ⟨tgt b.1, componentMap (f b.1).left b.2⟩
  let g : ∀ b : α', X' (source b) ⟶ X' (target b) := fun b => componentOverHom (f b.1) b.2
  have hg : ∀ b : α', Etale (g b).left := fun b => by
    have := hf b.1
    exact componentOverHom_etale (f b.1) b.2
  obtain ⟨S, hS⟩ := exists_placeModelFamily_with_etaleArrows X' (fun k => A k.1 k.2)
    source target g hg
  refine ⟨S, fun v hv => ?_⟩
  obtain ⟨𝒳, p, j, B, gv, hobj, harr⟩ := hS v hv
  exact ⟨fun i c => 𝒳 ⟨i, c⟩, fun i c => p ⟨i, c⟩, fun i c => j ⟨i, c⟩, fun i c => B ⟨i, c⟩,
    fun a c => gv ⟨a, c⟩, fun i c => hobj ⟨i, c⟩, fun a c => harr ⟨a, c⟩⟩

end Langlands.AbelianScheme
