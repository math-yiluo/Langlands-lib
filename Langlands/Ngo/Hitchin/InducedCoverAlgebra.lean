import Langlands.Ngo.Hitchin.CoverAlgebra
import Langlands.GroupScheme.FixedWeil.InducedCover

/-! # Induced cover algebras from coproduct decompositions

If the translates of one map `Spec B' ⟶ Z` present the pullback of an affine cover to an
affine base as a finite coproduct, the cover algebra is induced from `B'` in the sense of
`FixedWeil.IsInducedCover`, and the fixed Weil point functors are related by
`FixedWeil.inducedIso`. -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- If maps from copies of `Spec B'` present an affine scheme as their coproduct, its global
functions are the product of copies of `B'`, by the values of the maps. -/
theorem sections_bijective_of_isIso_desc {X : Scheme.{u}} [IsAffine X] {I : Type u} [Finite I]
    {B' : CommRingCat.{u}} (l : I → (Spec B' ⟶ X)) [IsIso (Sigma.desc l)] :
    Function.Bijective fun (x : Γ(X, ⊤)) (i : I) =>
      (Scheme.ΓSpecIso B').hom ((l i).appTop x) := by
  let ψ : Γ(X, ⊤) ⟶ CommRingCat.of (I → B') :=
    Spec.preimage (inv (sigmaSpec fun _ : I => B') ≫ Sigma.desc l ≫ X.isoSpec.hom)
  have hψ : Spec.map ψ = inv (sigmaSpec fun _ : I => B') ≫ Sigma.desc l ≫ X.isoSpec.hom :=
    Spec.map_preimage _
  have hb : Function.Bijective ψ.hom := by
    rw [← isIso_SpecMap_iff, hψ]
    infer_instance
  have hc (i : I) : ψ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => B') i) =
      (l i).appTop ≫ (Scheme.ΓSpecIso B').hom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hψ, ← ι_sigmaSpec, Category.assoc,
      IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc_assoc, ← Scheme.isoSpec_hom_naturality,
      Scheme.isoSpec_Spec_hom]
  convert hb using 1
  funext x i
  exact (congrArg (fun k => k.hom x) (hc i)).symm

section Cover
variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y) {G : Type u} [Group G] (σ : G →* Aut (Over.mk p))
  {B' : Type u} [CommRing B'] [Algebra R B'] (f : Spec (CommRingCat.of B') ⟶ Z)
  (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)

omit [IsAffineHom p] in
include hf in
/-- A deck translate of `f` is again compatible with `b₀`. -/
theorem translate_comp (g : G) :
    (f ≫ (σ g).asIso.hom.left) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀ := by
  have h := Over.w (σ g).asIso.hom
  simp only [Over.mk_hom] at h
  rw [Category.assoc, h, hf]

omit [IsAffineHom p] in
theorem coverLift_comp_deck (g : G) :
    coverLift p b₀ f hf ≫ coverDeck p b₀ σ g =
      coverLift p b₀ (f ≫ (σ g).asIso.hom.left) (translate_comp p b₀ σ f hf g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, coverDeck_fst, coverLift_fst_assoc, coverLift_fst]
  · rw [Category.assoc, coverDeck_snd, coverLift_snd, coverLift_snd]

/-- If the translates of `f` by the elements `s i` present the pulled back cover as a
coproduct of copies of `Spec B'`, the cover algebra is induced from `B'` along restriction
by `f`. -/
theorem isInducedCover_of_isIso_desc {I : Type u} [Finite I] (s : I → G)
    [IsIso (Sigma.desc fun i =>
      coverLift p b₀ (f ≫ (σ (s i)).asIso.hom.left) (translate_comp p b₀ σ f hf (s i)))] :
    FixedWeil.IsInducedCover (coverAction p b₀ σ) (coverRestrict p b₀ f hf) s := by
  have h := sections_bijective_of_isIso_desc (B' := CommRingCat.of B')
    (fun i => coverLift p b₀ (f ≫ (σ (s i)).asIso.hom.left) (translate_comp p b₀ σ f hf (s i)))
  have heq (x : coverAlgebra p b₀) (i : I) :
      coverRestrict p b₀ f hf (coverAction p b₀ σ (s i)⁻¹ x) =
        (Scheme.ΓSpecIso (CommRingCat.of B')).hom ((coverLift p b₀ (f ≫ (σ (s i)).asIso.hom.left)
          (translate_comp p b₀ σ f hf (s i))).appTop x) := by
    rw [coverRestrict_apply, coverAction_apply, inv_inv]
    change (Scheme.ΓSpecIso _).hom ((coverLift p b₀ f hf ≫ coverDeck p b₀ σ (s i)).appTop x) = _
    rw [coverLift_comp_deck]
  unfold FixedWeil.IsInducedCover
  simp only [heq]
  exact h

variable {H : Type u} [Group H] (ι : H →* G) (ρ' : H →* (B' →ₐ[R] B'))
  {X : Type u} [AddCommGroup X] (τ : G →* (X ≃ₗ[ℤ] X))

/-- Induction for cover algebras: if the translates of an `H`-equivariant map `f` by coset
representatives `s i` present the pulled back cover as a coproduct of copies of `Spec B'`,
the fixed Weil point functor of the cover algebra is that of `B'` for the subgroup. -/
def coverInducedIso
    (hfρ : ∀ h, f ≫ (σ (ι h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ f)
    {I : Type u} [Finite I] (s : I → G) (hs : ∀ g : G, ∃ (i : I) (h : H), g = s i * ι h)
    [IsIso (Sigma.desc fun i =>
      coverLift p b₀ (f ≫ (σ (s i)).asIso.hom.left) (translate_comp p b₀ σ f hf (s i)))] :
    FixedWeil.pointFunctor (coverAction p b₀ σ) τ ≅ FixedWeil.pointFunctor ρ' (τ.comp ι) :=
  FixedWeil.inducedIso τ (coverRestrict_equivariant p b₀ σ f hf ι ρ' hfρ) hs
    (isInducedCover_of_isIso_desc p b₀ σ f hf s)

end Cover

end Langlands.Ngo.Hitchin
