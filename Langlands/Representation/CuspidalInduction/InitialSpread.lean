import Langlands.Representation.CuspidalInduction.ConstantType
/-! The initial system propagates from every top cell in every
apartment, with no uniform choice of a model of the trivial line. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CategoryTheory
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (smooth : IsSmooth π)

namespace AtPoint
variable {K L U Q : Subgroup G} [CompactSpace K] [CompactSpace L]
    (hK : InvertibleProOrder κ K) (D : AtPoint K L U Q)

theorem trivial_part (N : S κ L) (hi : N.IsIrreducible) (h : Blocks.Constant N) :
    D.part hK smooth N ≤ fixedVectors π K := by
  have c := Blocks.trivial_ind hK D.D (D.levi_units hK) D.product N hi h
  apply Blocks.least
  intro f v g
  change (Factors.restricted K smooth).representation g (hom f v) = hom f v
  rw [← (hom f).isIntertwining _ _ g,c g]

theorem choose_constant (M : Subrepresentation (π.comp K.subtype))
    (simple : IsAtom M) (fixed : M.toSubmodule ≤ fixedVectors π K) :
    ∃ N : S κ L, N.IsIrreducible ∧ Blocks.Constant N ∧ M.toSubmodule ≤ D.part hK smooth N := by
  let X := Factors.restricted K smooth
  let T := X.subrepresentation M
  let j := Subgroup.inclusion D.sub
  let N := (pull j D.D.cont).obj T
  have irr := Components.simple_piece X M simple
  have ct : Blocks.Constant T := fun g v => Subtype.ext (fixed v.property g)
  have cn : Blocks.Constant N := fun l v => ct (j l) v
  have c : Carries T.representation N.representation (LinearEquiv.refl κ T) :=
    ⟨fun g => ⟨1,fun v => (ct g v).trans (cn 1 v).symm⟩,
     fun l => ⟨j l,fun _ => rfl⟩⟩
  have si : N.IsIrreducible := c.irred irr
  exact ⟨N,si,cn,(Blocks.label hK (D.levi_units hK) D.D D.product N si X M simple).mpr ⟨Blocks.trivial_res hK D.D T ct⟩⟩

end AtPoint

variable {T : Type v} {K : T → Subgroup G} [∀ x, CompactSpace (K x)]
    (units : ∀ z, InvertibleProOrder κ (K z)) {P : T → Module.End κ V}

theorem FlatModel.initial (F : FlatModel K)
    (fibers : ∀ z, (P z).range = fixedVectors π (K z))
    {x : T} (hx : x ∈ F.pts)
    (M : Subrepresentation (π.comp (K x).subtype)) (simple : IsAtom M)
    (sub : M.toSubmodule ≤ (P x).range) :
    F.HasType units smooth P x M := by
  let _ := F.compact
  obtain ⟨N,si,h,f⟩ := (F.atPt x hx).choose_constant smooth (units x) M simple (sub.trans (fibers x).le)
  exact ⟨hx,N,si,f,fun y hy => ((F.atPt y hy).trivial_part smooth (units y) N si h).trans (fibers y).ge⟩

theorem FlatCover.initial [MulAction G T] (C : FlatCover K) (top : Set (Set T))
    (covered : ∀ c ∈ top, (C.offers c).Nonempty)
    (fibers : ∀ z, (P z).range = fixedVectors π (K z)) :
    C.Propagates units smooth P top := by
  intro c hc x hx M simple sub
  obtain ⟨F,hf⟩ := covered c hc
  exact ⟨F,hf,F.initial smooth units fibers (C.contains c F hf hx) M simple sub⟩

end CuspidalInduction
