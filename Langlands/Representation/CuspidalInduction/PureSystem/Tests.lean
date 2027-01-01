import Langlands.Representation.Induction.OpenAdjunction
import Langlands.Representation.CuspidalInduction.FlatCover

/-! Testing two prescribed classes in one smooth representation. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open Langlands.Induction
universe u uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A copy of a local simple object in the restriction of a smooth object. -/
def HasCopy (X : S κ G) {H : Subgroup G} (M : S κ H) : Prop :=
  ∃ A : Subrepresentation (X.representation.comp H.subtype), IsAtom A ∧
    Nonempty (M ≅ (Factors.restricted H X.isSmooth).subrepresentation A)

variable {H J : Subgroup G} [CompactSpace H] [CompactSpace J]

theorem copy_of_embedding (u : InvertibleProOrder κ H) (X : S κ G)
    (M : S κ H) (sm : M.IsIrreducible)
    (f : M.representation.IntertwiningMap (X.representation.comp H.subtype))
    (hi : Function.Injective f) : HasCopy X M := by
  let Y := Factors.restricted H X.isSmooth
  let i : M ⟶ Y := ofHom f
  let _ := Blocks.nontrivial sm
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  have hit := Blocks.copy i v
  have nz : hom i v ≠ 0 := fun e => hv (hi (e.trans (map_zero f).symm))
  obtain ⟨A,ha,le,_⟩ := intersect_atom u X.isSmooth (Blocks.full M Y) (Blocks.full M Y)
    ⟨_,hit,hit,nz⟩
  exact ⟨A,ha,(Blocks.atom_iff (X := Y) u sm A ha).mp le⟩

omit [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace H] in
private theorem unit_injective (o : IsOpen (H : Set G)) (M : S κ H) :
    Function.Injective (unitMap H o M.representation M.isSmooth) := by
  intro x y e
  exact (eval_unitFunction_one H o M.representation M.isSmooth x).symm.trans
    ((congrArg (fun f : CompactFunctions H M.representation => eval H M.representation f.1 1) e).trans
      (eval_unitFunction_one H o M.representation M.isSmooth y))

/-- The groups at the two points need not be nested, or distinct. -/
theorem simultaneous_copies (u : InvertibleProOrder κ H) (v : InvertibleProOrder κ J)
    (o : IsOpen (H : Set G)) (p : IsOpen (J : Set G))
    {M : S κ H} {N : S κ J} (sm : M.IsIrreducible) (sn : N.IsIrreducible) :
    ∃ X : S κ G, HasCopy X M ∧ HasCopy X N := by
  let A := compactInduced H M.representation
  let B := compactInduced J N.representation
  have s : IsSmooth (A.prod B) := by
    rintro ⟨x,y⟩
    obtain ⟨L,hL⟩ := compactInduced_smooth H M.representation x
    obtain ⟨R,hR⟩ := compactInduced_smooth J N.representation y
    exact ⟨L ⊓ R,fun g => Prod.ext (hL ⟨g.val,g.property.1⟩) (hR ⟨g.val,g.property.2⟩)⟩
  let X := SmoothRep.of (A.prod B) s
  let f := unitMap H o M.representation M.isSmooth
  let g := unitMap J p N.representation N.isSmooth
  refine ⟨X,copy_of_embedding u X M sm ?_ ?_,copy_of_embedding v X N sn ?_ ?_⟩
  · exact { toLinearMap := f.toLinearMap.prod 0
            isIntertwining' k := LinearMap.ext fun x =>
              Prod.ext (f.isIntertwining _ _ k x) (map_zero (B k.val)).symm }
  · exact fun _ _ e => unit_injective o M (congrArg Prod.fst e)
  · exact { toLinearMap := (0 : N →ₗ[κ] CompactFunctions H M.representation).prod g.toLinearMap
            isIntertwining' k := LinearMap.ext fun x =>
              Prod.ext (map_zero (A k.val)).symm (g.isIntertwining _ _ k x) }
  · exact fun _ _ e => unit_injective p N (congrArg Prod.snd e)

end CuspidalInduction.LocalCenter
