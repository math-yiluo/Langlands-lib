import Langlands.Representation.Compact.SmoothMaschke
import Langlands.Representation.Parahoric.Coefficients.FiniteDimensional
import Langlands.Representation.SubrepresentationLattice

/-! Testing linear statements on images of simple smooth objects. -/
noncomputable section
namespace CuspidalInduction.Components
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
    (N : SmoothRep.{uk,u,v} κ G)

theorem simple_piece (S : Subrepresentation N.representation) (hs : IsAtom S) :
    (N.subrepresentation S).IsIrreducible := by
  let R := MonoidAlgebra κ G
  let e := _root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := N.representation)
  let F := hom (SmoothRep.subtype N S)
  let j : (N.subrepresentation S).representation.asModule →ₗ[R] e S :=
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _ F).codRestrict (e S)
      (fun v => v.property)
  have hj : Function.Bijective j := by
    constructor
    · exact fun x y he => Subtype.ext (congrArg Subtype.val he)
    · exact fun y => ⟨⟨y.val,y.property⟩,rfl⟩
  apply (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact (j.isSimpleModule_iff_of_bijective hj).mpr
    (isSimpleModule_iff_isAtom.mpr ((e.isAtom_iff S).mpr hs))

variable [IsTopologicalGroup G] [CompactSpace G] (units : InvertibleProOrder κ G)
include units

theorem span_atoms :
    sSup {S : Subrepresentation N.representation | IsAtom S} = ⊤ := by
  let R := MonoidAlgebra κ G
  let _ : IsSemisimpleModule R N.representation.asModule :=
    SmoothMaschke.isSemisimpleModule units N.representation N.isSmooth
  let e := _root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := N.representation)
  apply e.injective
  rw [e.map_top]
  apply top_unique
  rw [← IsSemisimpleModule.sSup_simples_eq_top]
  refine sSup_le fun S hS => ?_
  apply e.symm_apply_le.mp
  apply le_sSup
  exact (e.symm.isAtom_iff S).mpr (isSimpleModule_iff_isAtom.mp hS)

/-- The tested subspace need not be stable. Thus the principle also applies
to statements involving ordered products of subgroup averages. -/
theorem test (W : Submodule κ N)
    (h : ∀ (T : SmoothRep.{uk,u,v} κ G), T.IsIrreducible → ∀ f : T ⟶ N, ∀ x : T, hom f x ∈ W) :
    ∀ y : N, y ∈ W := by
  let S := {U : Subrepresentation N.representation | IsAtom U}
  have sub : (sSup S).toSubmodule ≤ W := by
    rw [Langlands.Subrepresentation.toSubmodule_sSup]
    exact iSup₂_le fun U hU x hx =>
      h _ (simple_piece N U hU) (SmoothRep.subtype N U) ⟨x,hx⟩
  rw [show sSup S = ⊤ from span_atoms N units] at sub
  exact fun _ => sub Submodule.mem_top

theorem test_map {V : Type w} [AddCommGroup V] [Module κ V]
    (f : N →ₗ[κ] V) (W : Submodule κ V)
    (h : ∀ (T : SmoothRep.{uk,u,v} κ G), T.IsIrreducible → ∀ i : T ⟶ N, ∀ x : T, f (hom i x) ∈ W)
    (y : N) : f y ∈ W :=
  test N units (W.comap f) h y

theorem ext {V : Type w} [AddCommGroup V] [Module κ V] {f g : N →ₗ[κ] V}
    (h : ∀ (T : SmoothRep.{uk,u,v} κ G), T.IsIrreducible → ∀ i : T ⟶ N, ∀ x : T, f (hom i x) = g (hom i x)) :
    f = g :=
  LinearMap.ext (fun y => test N units (LinearMap.eqLocus f g) h y)

end CuspidalInduction.Components
