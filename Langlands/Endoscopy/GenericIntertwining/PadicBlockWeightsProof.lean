import Langlands.Endoscopy.GenericIntertwining.PadicBlockWeights
import Langlands.Endoscopy.GenericIntertwining.PadicArtinWeightsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonalsProof

/-! # The weight basis for a mixed block or signed square Artin pair -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

variable {m n r : ℕ} {A B s : Finset (Lattice n)}

private theorem difference_equiv (h : DifferenceLabels A B s)
    (f : Fin m ≃ ↥A) (g : Fin r ≃ ↥B) :
    ∃ j : Fin m × Fin r ≃ ↥s, ∀ a, (j a).val = (f a.1).val - (g a.2).val := by
  let t : ↥A × ↥B → ↥s := fun a => ⟨a.1.val - a.2.val, h.1 _ a.1.property _ a.2.property⟩
  have ht : Function.Bijective t := by
    constructor
    · intro a b hab
      exact (h.2 _ (t b).property).unique (congrArg Subtype.val hab) rfl
    · intro z
      obtain ⟨a,ha,-⟩ := h.2 _ z.property
      exact ⟨a, Subtype.ext ha⟩
  exact ⟨(f.prodCongr g).trans (Equiv.ofBijective t ht), fun _ => rfl⟩

private theorem square_equiv {δ : ℂ} (h : SquareLabels δ A s) (f : Fin m ≃ ↥A) :
    ∃ j : SquareIndex m δ ≃ ↥s,
      ∀ a, (j a).val = (f a.val.1).val + (f a.val.2).val := by
  let l (i : Fin m) := (f i).val
  have hl : Function.Injective l := Subtype.val_injective.comp f.injective
  have he (p : SquareIndex m δ) : l p.val.1 + l p.val.2 ∈ s := by
    apply h.1 _ (f _).property _ (f _).property
    exact p.property.imp (fun h => hl.ne h.ne) And.right
  let t : SquareIndex m δ → ↥s := fun p => ⟨_, he p⟩
  have ht : Function.Bijective t := by
    constructor
    · rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,q⟩,hkq⟩ e
      have e' : l i + l j = l k + l q := congrArg Subtype.val e
      have hi : i ≤ j := hij.elim le_of_lt (fun h => h.1.le)
      have hk : k ≤ q := hkq.elim le_of_lt (fun h => h.1.le)
      apply Subtype.ext
      change (i,j) = (k,q)
      rcases h.2.2 _ (f i).property _ (f j).property _ (f k).property _ (f q).property e' with
        ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Prod.ext (hl h₁) (hl h₂)
      · have := hl h₁
        have := hl h₂
        apply Prod.ext <;> dsimp <;> omega
    · intro z
      obtain ⟨a,ha,b,hb,hor,hab⟩ := h.2.1 _ z.property
      obtain ⟨i,hi⟩ := f.surjective ⟨a,ha⟩
      obtain ⟨j,hj⟩ := f.surjective ⟨b,hb⟩
      have hi' : l i = a := congrArg Subtype.val hi
      have hj' : l j = b := congrArg Subtype.val hj
      have hsum : l i + l j = z.val := by rw [hi', hj', hab]
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact ⟨⟨(i,j),Or.inl lt⟩,Subtype.ext hsum⟩
      · have hs := hor.resolve_left (not_not.mpr (hi'.symm.trans hj'))
        exact ⟨⟨(i,i),Or.inr ⟨rfl,hs⟩⟩,Subtype.ext hsum⟩
      · exact ⟨⟨(j,i),Or.inl gt⟩,Subtype.ext ((add_comm _ _).trans hsum)⟩
  exact ⟨Equiv.ofBijective t ht, fun _ => rfl⟩

private theorem transport {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {P Q : Pair.{u,v} F E} (e : WeilDeligneRepresentation.Equiv P Q)
    (w : weilSubgroup F E) (τ : Lattice n →+ Additive ℂˣ)
    (h : LiftScalar.HasWeights (Q.representation w) τ s) :
    LiftScalar.HasWeights (P.representation w) τ s := by
  obtain ⟨f,b,hb,hd⟩ := h
  let j := e.representationEquiv.toLinearEquiv
  have he (v : P) : j (P.representation w v) = Q.representation w (j v) :=
    LinearMap.congr_fun (e.representationEquiv.isIntertwining' w) v
  have hmat : LinearMap.toMatrix (b.map j.symm) (b.map j.symm) (P.representation w) =
      LinearMap.toMatrix b b (Q.representation w) := by
    ext i k
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, he,
      LinearEquiv.apply_symm_apply]
  exact ⟨f, b.map j.symm, hmat.symm ▸ hb, fun i => by rw [hmat, hd]⟩

end ArtinBlocks

open ArtinBlocks

theorem padicBlockWeights : PadicBlockWeightsStatement.{u,v} := by
  intro p _ F e w hw k n L X pair hp χ hχ χ' hχ' hne hr τ A B ha hb hs
  obtain ⟨f,C,U,hX,hu,hd⟩ := ha
  have h := hp χ hχ χ' hχ' hne hr
  have diag := classicalBlockDiagonals (w⁻¹,1) (X χ).2 C U hX hu
  have artin := (padicArtinWeights.{u,v,0} F e).2 (baseExtension F) w hw
  by_cases opp : χ' = -χ
  · obtain ⟨eqv⟩ := h.2 opp
    obtain ⟨j,hj⟩ := square_equiv (hs opp) f
    have hδ : squareSign k * squareSign k = 1 := by cases k <;> simp [squareSign]
    obtain ⟨g,D,V,hZ,hv,hd'⟩ := diag.2.2 _ hδ
    refine transport eqv w τ (artin.2 _ τ _ (g.trans j) D V hZ hv ?_)
    intro i
    simp only [hd', hd, Equiv.trans_apply, hj, map_add, toMul_add, Units.val_mul]
  · obtain ⟨eqv⟩ := h.1 opp
    obtain ⟨⟨g,D,V,hY,hv,hd'⟩,hA⟩ := hb opp
    obtain ⟨j,hj⟩ := difference_equiv hA f g
    obtain ⟨l,R,S,hZ,hS,hD⟩ := diag.2.1 (X χ').2 D V hY hv
    refine transport eqv w τ (artin.2 _ τ _ (l.trans j) R S hZ hS ?_)
    intro i
    simp only [hD, hd, hd', Equiv.trans_apply, hj, map_sub, toMul_sub,
      div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]

end Langlands.Endoscopy.GenericIntertwining
