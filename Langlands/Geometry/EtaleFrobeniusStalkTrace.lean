import Langlands.Geometry.EtaleFrobeniusBoundedTrace

/-! # The finite étale Galois trace evaluated at a point -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization
open Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
  {X Y W : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerStar ℓ f
local notation "B[" f "]" => boundedConstructibleUpperStarLowerStarAdjunction ℓ f
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w
local notation "C[" f ", " g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "I[" f "]" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f

variable {y v : W ⟶ Y} {r : Y ⟶ Y} {f g : Y ⟶ X} {x : W ⟶ X}

private theorem translate_paste (w : r ≫ f = g) (k : y ≫ g = x)
    (t : y ≫ r = v) (h : v ≫ f = x) (M : Realized ℓ X.left) :
    (D[k]).hom.app M ≫ (U[y]).map ((D[w]).hom.app M) =
      (D[h]).hom.app M ≫ (D[t]).hom.app ((U[f]).obj M) := by
  subst w k t
  have ha := boundedConstructibleUpperStarComp_assoc_app Λ ℓ y r f M
  have he : (D[h]).hom.app M =
      eqToHom (congrArg (fun q => (U[q]).obj M) h.symm) ≫ (C[y ≫ r, f]).hom.app M := by
    simp [boundedConstructibleUpperStarCompOfEq]
  rw [he, Category.assoc, show (D[(rfl : y ≫ r = y ≫ r)]).hom.app ((U[f]).obj M) =
    (C[y, r]).hom.app ((U[f]).obj M) by simp [boundedConstructibleUpperStarCompOfEq], ha]
  simp [boundedConstructibleUpperStarCompOfEq]

private theorem conjugate_map {A B : Type*} [Category A] [Category B]
    (G : A ⥤ B) {N M P Q : A} {S T V W : B} (d : S ≅ G.obj N) (d' : T ≅ G.obj M)
    (b : N ≅ P) (b' : M ≅ Q) (c : S ≅ V) (c' : T ≅ W) (u : V ≅ G.obj P) (u' : W ≅ G.obj Q)
    {e : P ⟶ Q} {z : V ⟶ W} (hn : z ≫ u'.hom = u.hom ≫ G.map e)
    (ha : d.hom ≫ G.map b.hom = c.hom ≫ u.hom)
    (hb : d'.hom ≫ G.map b'.hom = c'.hom ≫ u'.hom) :
    d.hom ≫ G.map (b.hom ≫ e ≫ b'.inv) ≫ d'.inv = c.hom ≫ z ≫ c'.inv := by
  rw [← cancel_mono (d'.hom ≫ G.map b'.hom)]
  conv_rhs => rw [hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  rw [← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id, reassoc_of% ha, hn]

set_option maxHeartbeats 300000 in
private theorem translate_counit (w : r ≫ f = f) (k : y ≫ f = x)
    (t : y ≫ r = v) (h : v ≫ f = x) (M N : Realized ℓ X.left)
    (e : (U[f]).obj N ⟶ (U[f]).obj M) :
    (D[k]).hom.app N ≫ (U[y]).map ((D[w]).hom.app N ≫
        (U[r]).map e ≫ (D[w]).inv.app M) ≫ (D[k]).inv.app M =
      (D[h]).hom.app N ≫ (U[v]).map e ≫ (D[h]).inv.app M := by
  exact conjugate_map (U[y]) ((D[k]).app N) ((D[k]).app M) ((D[w]).app N) ((D[w]).app M)
    ((D[h]).app N) ((D[h]).app M) ((D[t]).app _) ((D[t]).app _)
    ((D[t]).hom.naturality e) (translate_paste w k t h N) (translate_paste w k t h M)

private theorem map_sum_conj {A B C I : Type*} [Category A] [Category B] [Category C]
    [Preadditive A] [Preadditive B] [Preadditive C] [Fintype I]
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [G.Additive] (d : H ≅ F ⋙ G)
    {M N : A} (u : M ⟶ N) (s : I → (F.obj M ⟶ F.obj N)) (h : F.map u = ∑ i, s i) :
    H.map u = ∑ i, d.hom.app M ≫ G.map (s i) ≫ d.inv.app N := by
  have hn := d.hom.naturality u
  simp only [Functor.comp_map, h, Functor.map_sum] at hn
  rw [← comp_sum]
  rw [← sum_comp, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id]

set_option maxHeartbeats 200000 in
private theorem translate_sum {Γ : Type u} [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    (hρ : ∀ a, ρ a ≫ f = f) (M N : Realized ℓ X.left)
    (e : (U[f]).obj N ⟶ (U[f]).obj M) (u : N ⟶ M)
    (ht : (U[f]).map u = ∑ a, (D[hρ a]).hom.app N ≫ (U[ρ a]).map e ≫ (D[hρ a]).inv.app M)
    (k : y ≫ f = x) (v : Γ → (W ⟶ Y)) (t : ∀ a, y ≫ ρ a = v a)
    (h : ∀ a, v a ≫ f = x) :
    (U[x]).map u = ∑ a, (D[h a]).hom.app N ≫ (U[v a]).map e ≫ (D[h a]).inv.app M := by
  have := (B[y]).left_adjoint_additive
  refine (map_sum_conj (D[k]) _ _ ht).trans ?_
  exact Finset.sum_congr rfl fun a _ => translate_counit (hρ a) k (t a) (h a) M _ _

set_option maxHeartbeats 220000 in
theorem galoisTrace_at_lift (f : Y ⟶ X) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    [∀ a, IsIso (ρ a).left] (hρ : ∀ a, ρ a ≫ f = f)
    (hmul : ∀ a b, (ρ a).left ≫ (ρ b).left = (ρ (a * b)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun a => (ρ a).left)) (M : Realized ℓ X.left)
    (k : y ≫ f = x) (v : Γ → (W ⟶ Y)) (t : ∀ a, y ≫ ρ a = v a)
    (h : ∀ a, v a ≫ f = x) :
    (U[x]).map ((boundedConstructibleGaloisTrace ℓ f (ρ := fun a => (ρ a).left)
      (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal).app M) =
    ∑ a, (D[h a]).hom.app ((R[f]).obj ((U[f]).obj M)) ≫
      (U[v a]).map ((B[f]).counit.app ((U[f]).obj M)) ≫ (D[h a]).inv.app M := by
  exact translate_sum ρ hρ M ((R[f]).obj ((U[f]).obj M))
    ((B[f]).counit.app ((U[f]).obj M)) _ (boundedGaloisTrace_pullback f ρ hρ hmul hgal M)
    k v t h

/-- The pullback of the compactly supported Galois trace along a map equipped with a
lift is a sum indexed by the translates of that lift. -/
def GaloisTraceAtLiftStatement {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {X Y W : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
    {y : W ⟶ Y} {x : W ⟶ X}
    (f : Y ⟶ X) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    [∀ a, IsIso (ρ a).left] (hρ : ∀ a, ρ a ≫ f = f)
    (hmul : ∀ a b, (ρ a).left ≫ (ρ b).left = (ρ (a * b)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun a => (ρ a).left)) (M : Realized ℓ X.left)
    (_k : y ≫ f = x) (v : Γ → (W ⟶ Y)) (_t : ∀ a, y ≫ ρ a = v a)
    (h : ∀ a, v a ≫ f = x) : Prop :=
  (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).map
    ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun a => (ρ a).left)
      (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal).app M) =
    ∑ a, (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
      (boundedConstructibleUpperStarCompOfEq ℓ (h a)).hom.app
        ((boundedConstructibleLowerStar ℓ f).obj
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (v a)).map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ f).counit.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
      (boundedConstructibleUpperStarCompOfEq ℓ (h a)).inv.app M

set_option maxHeartbeats 250000 in
theorem galoisLowerShriekTrace_at_lift (f : Y ⟶ X) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    [∀ a, IsIso (ρ a).left] (hρ : ∀ a, ρ a ≫ f = f)
    (hmul : ∀ a b, (ρ a).left ≫ (ρ b).left = (ρ (a * b)).left)
    (hgal : ProEtale.IsGaloisAction f.left (fun a => (ρ a).left)) (M : Realized ℓ X.left)
    (k : y ≫ f = x) (v : Γ → (W ⟶ Y)) (t : ∀ a, y ≫ ρ a = v a)
    (h : ∀ a, v a ≫ f = x) :
    (U[x]).map ((boundedConstructibleGaloisLowerShriekTrace ℓ f (ρ := fun a => (ρ a).left)
      (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal).app M) =
    ∑ a, (U[x]).map ((I[f]).hom.app ((U[f]).obj M)) ≫
      (D[h a]).hom.app ((R[f]).obj ((U[f]).obj M)) ≫
      (U[v a]).map ((B[f]).counit.app ((U[f]).obj M)) ≫ (D[h a]).inv.app M := by
  have ht := galoisTrace_at_lift f ρ hρ hmul hgal M k v t h
  rw [boundedConstructibleGaloisLowerShriekTrace, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.map_comp, ht, comp_sum]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
