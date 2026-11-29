import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement
import Mathlib.CategoryTheory.Conj

/-! # Conjugation and étale descent of rational algebra actions -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

variable {S T : Scheme.{u}}

/-- Pull an endomorphism back through an actual isomorphism, viewed as an
isomorphism of rational endomorphism algebras. -/
def end0Conj {A B : AbelianScheme S} (e : A ≅ B) : End0 B ≃ₐ[ℚ] End0 A :=
  let i := (rationalization S).mapIso e
  { i.symm.conj with
    map_add' := by
      intro r s
      apply CategoryTheory.End.ext
      change i.hom ≫ (r.asHom + s.asHom) ≫ i.inv =
        (i.hom ≫ r.asHom ≫ i.inv) + (i.hom ≫ s.asHom ≫ i.inv)
      simp only [Preadditive.add_comp, Preadditive.comp_add]
    commutes' := by
      intro q
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply CategoryTheory.End.ext
      change i.hom ≫ (q • 𝟙 _) ≫ i.inv = q • 𝟙 _
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id] }

/-- Conjugation uses the forward isomorphism, the local endomorphism and
the inverse isomorphism, in that order. -/
theorem end0Conj_apply {A B : AbelianScheme S} (e : A ≅ B) (r : End0 B) :
    (end0Conj e r).asHom = comp0 A B A (homToHom0 e.hom) (comp0 B B A r.asHom (homToHom0 e.inv)) :=
  rfl

/-- Rational endomorphism conjugation commutes with actual base change. -/
theorem rationalBaseChangeEnd_end0Conj (b : T ⟶ S) {A B : AbelianScheme S} (e : A ≅ B) (r : End0 B) :
    rationalBaseChangeEnd b A (end0Conj e r) =
      end0Conj ((baseChange b).mapIso e) (rationalBaseChangeEnd b B r) := by
  apply CategoryTheory.End.ext
  change rationalBaseChangeHom b (end0Conj e r).asHom =
    (end0Conj ((baseChange b).mapIso e) (rationalBaseChangeEnd b B r)).asHom
  have mapComp {X Y Z : AbelianScheme S} (f : Hom0 X Y) (g : Hom0 Y Z) :
      rationalBaseChangeHom b (comp0 X Y Z f g) =
        comp0 _ _ _ (rationalBaseChangeHom b f) (rationalBaseChangeHom b g) :=
    rationalBaseChangeHom_comp b f g
  have mapHom {X Y : AbelianScheme S} (f : X ⟶ Y) :
      rationalBaseChangeHom b (homToHom0 f) = homToHom0 ((baseChange b).map f) :=
    rationalBaseChangeHom_ofHom b f
  simp only [end0Conj_apply, mapComp, mapHom,
    rationalBaseChangeEnd_apply, Functor.mapIso_hom, Functor.mapIso_inv]

/-- Intertwining endomorphisms remain intertwined after conjugation by the
isomorphisms in a commutative square. -/
theorem end0Conj_intertwines {A B A' B' : AbelianScheme S}
    (a : A ≅ A') (b : B ≅ B') (c : A ≅ B) (d : A' ≅ B')
    (hsq : a ≪≫ d = c ≪≫ b) (f : End0 A') (g : End0 B')
    (he : comp0 _ _ _ f.asHom (homToHom0 d.hom) = comp0 _ _ _ (homToHom0 d.hom) g.asHom) :
    comp0 _ _ _ (end0Conj a f).asHom (homToHom0 c.hom) =
      comp0 _ _ _ (homToHom0 c.hom) (end0Conj b g).asHom := by
  let F := rationalization S
  let A₀ := F.mapIso a
  let B₀ := F.mapIso b
  let C₀ := F.mapIso c
  let D₀ := F.mapIso d
  have h : A₀.hom ≫ D₀.hom = C₀.hom ≫ B₀.hom := by
    simpa only [A₀, B₀, C₀, D₀, Functor.mapIso_hom, Iso.trans_hom, F.map_comp] using
      congrArg (fun i => (F.mapIso i).hom) hsq
  have he' : f.asHom ≫ D₀.hom = D₀.hom ≫ g.asHom := he
  have hc : A₀.inv ≫ C₀.hom ≫ B₀.hom = D₀.hom := by
    rw [← h, Iso.inv_hom_id_assoc]
  change (A₀.hom ≫ f.asHom ≫ A₀.inv) ≫ C₀.hom = C₀.hom ≫ B₀.hom ≫ g.asHom ≫ B₀.inv
  apply (cancel_mono B₀.hom).mp
  simp only [Category.assoc, hc, he', reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- Descend local rational algebra homomorphisms element by element. An
injective chart restriction detects all algebra homomorphism laws. -/
def descendRationalAlgebraAction (GH : ConnectedEtaleRationalHomDescentStatement.{u})
    (S : Scheme.{u}) [IsLocallyNoetherian S] [ConnectedSpace S]
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    {K : Type u} {W : K → Scheme.{u}} [∀ k, IsLocallyNoetherian (W k)] [∀ k, ConnectedSpace (W k)]
    (g : ∀ k, W k ⟶ S) (het : ∀ k, Etale (g k))
    (hcov : ∀ x : S, ∃ (k : K) (y : W k), g k y = x)
    (B : AbelianScheme S) {D : Type v} [Ring D] [Algebra ℚ D]
    (ρ : ∀ k, D →ₐ[ℚ] End0 ((baseChange (g k)).obj B))
    (hρ : ∀ (k l : K) (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z]
      (a : Z ⟶ W k) (b : Z ⟶ W l) (h : a ≫ g k = b ≫ g l) (x : D),
      comp0 _ _ _ (rationalBaseChangeHom a (ρ k x).asHom) (homToHom0 (baseChangeSquareIso _ _ a b h B).hom) =
        comp0 _ _ _ (homToHom0 (baseChangeSquareIso _ _ a b h B).hom) (rationalBaseChangeHom b (ρ l x).asHom))
    (k₀ : K) (hinj : Function.Injective (rationalBaseChangeEnd (g k₀) B)) :
    {τ : D →ₐ[ℚ] End0 B // ∀ k, (rationalBaseChangeEnd (g k) B).comp τ = ρ k} := by
  let ex (x : D) := GH S hu K W g het hcov B B (fun k => (ρ k x).asHom)
    (fun k l Z _ _ a b h => hρ k l Z a b h x)
  let t (x : D) : End0 B := CategoryTheory.End.of (ex x).choose
  have ht (k : K) (x : D) : rationalBaseChangeEnd (g k) B (t x) = ρ k x :=
    CategoryTheory.End.ext ((ex x).choose_spec k)
  let τ : D →ₐ[ℚ] End0 B :=
    { toFun := t
      map_zero' := hinj (by simp only [ht, map_zero])
      map_one' := hinj (by simp only [ht, map_one])
      map_add' := fun x y => hinj (by simp only [ht, map_add])
      map_mul' := fun x y => hinj (by simp only [ht, map_mul])
      commutes' := fun q => hinj (by
        rw [ht, (ρ k₀).commutes, (rationalBaseChangeEnd (g k₀) B).commutes]) }
  exact ⟨τ, fun k => AlgHom.ext (ht k)⟩

end Langlands.AbelianScheme
