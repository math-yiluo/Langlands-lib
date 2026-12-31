import Langlands.Representation.CuspidalInduction.Subfactors
import Langlands.Representation.CuspidalInduction.RadicalShift
/-! Restrict a single type once, and reuse the same constituent at every
point of the flat. All comparisons hold inside the original V. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {K J L H : Subgroup G} [CompactSpace K] [CompactSpace J]
    [CompactSpace L] [CompactSpace H]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (smooth : IsSmooth π) (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J)
    (hL : InvertibleProOrder κ L) (hH : InvertibleProOrder κ H)

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [CompactSpace K] [CompactSpace J] in
theorem cont_sub (h : J ≤ K) : Continuous (Subgroup.inclusion h) :=
  continuous_subtype_val.subtype_mk _

abbrev down (h : H ≤ L) (X : S κ L) := (pull (Subgroup.inclusion h) (cont_sub h)).obj X

omit [CompactSpace L] in
include hH in
theorem constituent (h : H ≤ L) (X : S κ L) (hi : X.IsIrreducible) :
    ∃ N : S κ H, N.IsIrreducible ∧ ∃ f : N ⟶ down h X, Function.Injective (hom f) := by
  let Y := down h X
  let _ : IsSemisimpleModule (MonoidAlgebra κ H) Y.representation.asModule :=
    SmoothMaschke.isSemisimpleModule hH Y.representation Y.isSmooth
  let _ : Nontrivial Y := nontrivial (T := X) hi
  obtain ⟨v,hv⟩ := exists_ne (0 : Y)
  have hz : ¬ (⊤ : Subrepresentation Y.representation).toSubmodule ≤ ⊥ :=
    fun e => hv ((Submodule.mem_bot κ).mp (e (show v ∈ (⊤ : Submodule κ Y) from Submodule.mem_top)))
  obtain ⟨M,simple,_⟩ := atom_witness ⊤ _ hz
  exact ⟨Y.subrepresentation M,Components.simple_piece Y M simple,
    SmoothRep.subtype Y M,subtype_injective Y M⟩

variable {lk : L ≤ K} {hj : H ≤ J} (D : Parahoric.Pair (Subgroup.inclusion lk))
    (E : Parahoric.Pair (Subgroup.inclusion hj)) (p : D.IsProduct) (q : E.IsProduct)

omit [CompactSpace K] [CompactSpace J] [CompactSpace L] [CompactSpace H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem factors_le (le : J ≤ K) (U : Subgroup K) (W : Subgroup J)
    (sub : W.map J.subtype ≤ U.map K.subtype) : W.map (Subgroup.inclusion le) ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := sub (Subgroup.mem_map_of_mem J.subtype hx)
  have e : y = Subgroup.inclusion le x := Subtype.ext he
  exact e ▸ hy

include hL hH p q in
theorem touch (le : J ≤ K) (h : H ≤ L)
    (u : E.U.map J.subtype ≤ D.U.map K.subtype)
    (v : E.V.map J.subtype ≤ D.V.map K.subtype)
    (X : S κ L) (Y : S κ H) (sx : X.IsIrreducible) (sy : Y.IsIrreducible)
    (f : Y ⟶ down h X) (inj : Function.Injective (hom f))
    (M : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M)
    (sub : M.toSubmodule ≤ fiber smooth hK D X) :
    ∃ a ∈ M, a ∈ fiber smooth hJ E Y ∧ a ≠ 0 :=
  intersection hJ hH hK hL D E (Subgroup.inclusion le) (cont_sub le) (Subgroup.inclusion h)
    (cont_sub h) (fun _ => rfl) (factors_le le _ _ u) (factors_le le _ _ v)
    p q X Y sy f inj sx (Factors.restricted K smooth) M simple sub

end CuspidalInduction.Blocks
