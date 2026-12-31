import Langlands.Representation.CuspidalInduction.ProductStages
import Langlands.Representation.CuspidalInduction.Incidence
/-! Identifying a pure constituent with its exact flat type, and passing
to a smaller flat by induction in stages on the fixed Levi subgroup. -/
noncomputable section
namespace CuspidalInduction.AtPoint
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K L H U Q U' Q' : Subgroup G} [CompactSpace K] [CompactSpace L] [CompactSpace H]
    (hK : InvertibleProOrder κ K) (D : AtPoint K L U Q) (E : AtPoint K H U' Q')
    (smooth : IsSmooth π)

theorem identify (P : Factors π) (hk : P.K = K)
    (hu : P.U.H = U ⊓ K) (hq : P.Q.H = Q ⊓ K)
    (M : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M)
    (le : M.toSubmodule ≤ P.space) :
    ∃ N : S κ L, N.IsIrreducible ∧ M.toSubmodule ≤ D.part hK smooth N := by
  let X := Factors.restricted K smooth
  let Y := X.subrepresentation M
  have irr : Y.IsIrreducible := Components.simple_piece X M simple
  have e : P = Factors.inSubgroup K hK smooth D.D.U D.D.V :=
    Factors.same hk (hu.trans D.pos.symm) (hq.trans D.neg.symm)
  rw [e,Factors.space_eq K hK (D.levi_units hK) D.D smooth D.product] at le
  have active : Nontrivial ((res D.D hK).obj Y) := by
    by_contra hn
    have zero := not_nontrivial_iff_subsingleton.mp hn
    let _ := Blocks.nontrivial irr
    obtain ⟨x,nz⟩ := exists_ne (0 : Y)
    have hx : hom (SmoothRep.subtype X M) x ∈ Components.purePart D.D hK X := le x.property
    have h := (Components.projector D.D hK (D.levi_units hK) D.product).fixes hx
    have nat := Components.natural D.D hK (D.levi_units hK) D.product Y (SmoothRep.subtype X M) x
    change Components.E D.D hK (D.levi_units hK) X D.product (hom (SmoothRep.subtype X M) x) = _ at h
    rw [Components.kills D.D hK (D.levi_units hK) D.product Y zero,map_zero,h] at nat
    exact nz (Subtype.ext nat.symm)
  have si := res_irreducible D.D hK (D.levi_units hK) D.product Y irr
  exact ⟨(res D.D hK).obj Y,si,(Blocks.label hK (D.levi_units hK) D.D D.product _ si X M simple).mpr ⟨Iso.refl _⟩⟩

theorem specialize {h : L ≤ H} (A : Parahoric.Pair (Subgroup.inclusion h))
    (prod : A.IsProduct) (agree : D.D.Compatible (E.D.stages A)) (N : S κ L) :
    D.part hK smooth N = E.part hK smooth ((ind A (E.levi_units hK)).obj N) :=
  (Blocks.compatible hK (D.levi_units hK) D.D (E.D.stages A) D.product N (Factors.restricted K smooth) agree (product_stages E.D A E.product prod)).trans
    (Blocks.on_subflat hK (E.levi_units hK) E.D A (Factors.restricted K smooth) (D.levi_units hK) N)

theorem occurrence (N : S κ L) (sn : N.IsIrreducible)
    (M : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M)
    (le : M.toSubmodule ≤ D.part hK smooth N) :
    (∃ a ∈ M, a ∈ fixedVectors π (U ⊓ K) ∧ a ≠ 0) ∧
    (∃ a ∈ M, a ∈ fixedVectors π (Q ⊓ K) ∧ a ≠ 0) := by
  let X := Factors.restricted K smooth
  let Y := X.subrepresentation M
  have irr : Y.IsIrreducible := Components.simple_piece X M simple
  obtain ⟨e⟩ := (Blocks.label hK (D.levi_units hK) D.D D.product N sn X M simple).mp le
  let _ := Blocks.nontrivial sn
  have active : Nontrivial ((res D.D hK).obj Y) := (SmoothRep.equivOfIso e).symm.injective.nontrivial
  obtain ⟨⟨x,nx,hx⟩,y,ny,hy⟩ := (res_iff D.D hK D.product Y irr).mp active
  have lift (R : Subgroup K) (z : Y) (hz : z ∈ fixedVectors Y.representation R) :
      z.val ∈ fixedVectors π (R.map K.subtype) := by
    rintro ⟨_,g,hg,rfl⟩
    exact congrArg Subtype.val (hz ⟨g,hg⟩)
  rw [← D.pos,← D.neg]
  exact ⟨⟨x.val,x.property,lift _ _ hx,fun h => nx (Subtype.ext h)⟩,
    y.val,y.property,lift _ _ hy,fun h => ny (Subtype.ext h)⟩

end CuspidalInduction.AtPoint
