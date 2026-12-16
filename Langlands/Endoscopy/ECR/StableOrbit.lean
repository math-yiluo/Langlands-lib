import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.BaseChange.TwistedCharacter.Devissage

/-! # Stable steps for an involutive extension -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open BaseChange
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {θ : MulAut G} {ρ : Representation ℂ G V} (A : TwistedExtension θ ρ)

private def move (S : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.map A.op.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ρ (θ.symm g) x, S.apply_mem_toSubmodule _ hx,
      (A.intertwine _ _).trans (by rw [θ.apply_symm_apply]; rfl)⟩

private theorem move_twice (S : Subrepresentation ρ) : A.move (A.move S) = S := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change A.op (A.op x) ∈ S
    rwa [A.involutive]
  · intro x hx
    exact ⟨A.op x,⟨x,hx,rfl⟩,A.involutive x⟩

/-- The order involution of the ordinary subrepresentation lattice. -/
def action : Subrepresentation ρ ≃o Subrepresentation ρ where
  toFun := A.move
  invFun := A.move
  left_inv := A.move_twice
  right_inv := A.move_twice
  map_rel_iff' := by
    intro S T
    change A.move S ≤ A.move T ↔ S ≤ T
    have hm : Monotone A.move := fun _ _ h => Submodule.map_mono h
    exact ⟨fun h => by simpa only [move_twice] using hm h, fun h => hm h⟩

theorem action_twice (S : Subrepresentation ρ) : A.action (A.action S) = S := A.move_twice S

variable (S : Subrepresentation ρ)

/-- Involutive action on a stable subrepresentation. -/
def restrict (hS : A.action S = S) : TwistedExtension θ S.toRepresentation where
  op := (A.op.submoduleMap S.toSubmodule).trans
    (LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule hS))
  intertwine g x := Subtype.ext (A.intertwine g x)
  involutive x := Subtype.ext (A.involutive x)

/-- Involutive action on the ordinary quotient by a stable subrepresentation. -/
def quotient (hS : A.action S = S) : TwistedExtension θ S.quotient where
  op := Submodule.Quotient.equiv S.toSubmodule S.toSubmodule A.op
    (congrArg Subrepresentation.toSubmodule hS)
  intertwine g x := by
    obtain ⟨v,rfl⟩ := S.toSubmodule.mkQ_surjective x
    exact congrArg S.toSubmodule.mkQ (A.intertwine g v)
  involutive x := by
    obtain ⟨v,rfl⟩ := S.toSubmodule.mkQ_surjective x
    exact congrArg S.toSubmodule.mkQ (A.involutive v)

/-- Two ordinary irreducible subrepresentations in direct sum which the
operator interchanges. Their ordinary isomorphism classes may coincide. -/
structure Exchange where
  left : Subrepresentation ρ
  right : Subrepresentation ρ
  simpleLeft : left.toRepresentation.IsIrreducible
  simpleRight : right.toRepresentation.IsIrreducible
  compl : IsCompl left.toSubmodule right.toSubmodule
  forward : ∀ x ∈ left, A.op x ∈ right
  backward : ∀ x ∈ right, A.op x ∈ left

private def inside (U : Subrepresentation ρ) : Subrepresentation S.toRepresentation where
  toSubmodule := U.toSubmodule.comap S.toSubmodule.subtype
  apply_mem_toSubmodule g _ h := U.apply_mem_toSubmodule g h

private theorem inside_simple {U : Subrepresentation ρ} (h : U ≤ S) (hu : IsAtom U) :
    (inside S U).toRepresentation.IsIrreducible := by
  let e : (inside S U).toRepresentation.Equiv U.toRepresentation :=
    Representation.Equiv.mk (Submodule.comapSubtypeEquivOfLe
      (show U.toSubmodule ≤ S.toSubmodule from h)) (fun _ => rfl)
  exact (isIrreducible_iff_of_equiv e).mpr
    (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hu)

private theorem inside_compl (U W : Subrepresentation ρ) (hd : Disjoint U W) :
    IsCompl (inside (U ⊔ W) U).toSubmodule (inside (U ⊔ W) W).toSubmodule := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx,hy⟩
    have hz : x.val ∈ (⊥ : Subrepresentation ρ) :=
      (disjoint_iff_inf_le.mp hd) (show x.val ∈ U ⊓ W from ⟨hx,hy⟩)
    exact (show x = 0 from Subtype.ext (show x.val = 0 from hz))
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨v,hv,w,hw,hx⟩ := Submodule.mem_sup.mp x.property
    exact Submodule.mem_sup.mpr ⟨⟨v,Submodule.mem_sup_left hv⟩,hv,
      ⟨w,Submodule.mem_sup_right hw⟩,hw,Subtype.ext hx⟩

/-- An ordinary atom generates a stable step consisting of that atom alone
or a pair of exchanged irreducible summands. -/
theorem step_of_atom {U : Subrepresentation ρ} (hu : IsAtom U) :
    ∃ (S : Subrepresentation ρ) (hs : A.action S = S),
      S ≠ ⊥ ∧ (S.toRepresentation.IsIrreducible ∨ Nonempty (A.restrict S hs).Exchange) := by
  by_cases h : A.action U = U
  · exact ⟨U,h,hu.ne_bot,Or.inl
      (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom U hu)⟩
  have ha := (A.action.isAtom_iff U).mpr hu
  have hs : A.action (U ⊔ A.action U) = U ⊔ A.action U := by
    rw [map_sup, action_twice, sup_comm]
  refine ⟨_,hs,fun h0 => hu.ne_bot (le_bot_iff.mp (le_sup_left.trans h0.le)),Or.inr ⟨?_⟩⟩
  refine ⟨inside _ U,inside _ (A.action U),inside_simple _ le_sup_left hu,
    inside_simple _ le_sup_right ha,inside_compl _ _ (hu.disjoint_of_ne ha (Ne.symm h)),?_,?_⟩
  · intro x hx
    exact ⟨x.val,hx,rfl⟩
  · intro x hx
    have hy : A.op x.val ∈ A.action (A.action U) := ⟨x.val,hx,rfl⟩
    rwa [action_twice] at hy

end Langlands.Endoscopy.ECR.TwistedExtension
