import Langlands.Representation.CuspidalInduction.ConstantType

/-! Simple classes along an affine flat and along its subflats. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} {K : T → Subgroup G} [∀ z, CompactSpace (K z)]
  (units : ∀ z, InvertibleProOrder κ (K z)) (F : FlatModel K)

/-- The family determined by one Levi object over all points of the flat. -/
abbrev inducedAt (x : T) (hx : x ∈ F.pts) (N : S κ F.L) : S κ (K x) :=
  (ind (F.atPt x hx).D (units x)).obj N

/-- The class at `x` comes from one simple label selected along the entire flat. -/
def HasFamily (keep : ∀ z, S κ (K z) → Prop) (x : T) (M : S κ (K x)) : Prop :=
  ∃ (hx : x ∈ F.pts) (N : S κ F.L), N.IsIrreducible ∧
    Nonempty (inducedAt units F x hx N ≅ M) ∧
    ∀ z (hz : z ∈ F.pts), keep z (inducedAt units F z hz N)

/-- Inclusion of flats, with the intermediate parahoric pair fixed on the smaller one. -/
structure Subflat (F B : FlatModel K) where
  sub : B.pts ⊆ F.pts
  inner : AtPoint B.L F.L F.U F.Q
  agree : ∀ z (hz : z ∈ B.pts),
    (F.atPt z (sub hz)).D.Compatible ((B.atPt z hz).D.stages inner.D)

theorem inducedAt_simple {x : T} (hx : x ∈ F.pts) {N : S κ F.L} (sn : N.IsIrreducible) :
    (inducedAt units F x hx N).IsIrreducible := by
  let _ := F.compact
  exact ind_irreducible _ (units x) ((F.atPt x hx).levi_units (units x))
    (F.atPt x hx).product N sn

theorem pure_iff_label {x : T} (hx : x ∈ F.pts) {M : S κ (K x)} (sm : M.IsIrreducible) :
    Components.active (F.atPt x hx).D (units x) M ↔
      ∃ N : S κ F.L, N.IsIrreducible ∧ Nonempty (inducedAt units F x hx N ≅ M) := by
  let _ := F.compact
  exact nontrivial_res_iff_ind _ (units x) ((F.atPt x hx).levi_units (units x))
    (F.atPt x hx).product M sm

/-- Compare the two families using the same inner induction at every point. -/
theorem subflat_label {B : FlatModel K} (I : Subflat F B) {x : T} (hx : x ∈ B.pts)
    {N : S κ F.L} (sn : N.IsIrreducible) :
    ∃ Y : S κ B.L, Y.IsIrreducible ∧ ∀ z (hz : z ∈ B.pts),
      Nonempty (inducedAt units F z (I.sub hz) N ≅ inducedAt units B z hz Y) := by
  let _ := F.compact
  let _ := B.compact
  have hB := (B.atPt x hx).levi_units (units x)
  have hF := (F.atPt x (I.sub hx)).levi_units (units x)
  refine ⟨(ind I.inner.D hB).obj N, ind_irreducible _ hB hF I.inner.product N sn, ?_⟩
  intro z hz
  let D := F.atPt z (I.sub hz)
  let E := B.atPt z hz
  exact ⟨(changeInd D.D (E.D.stages I.inner.D) (units z) hF D.product
    (product_stages E.D I.inner.D E.product I.inner.product) (I.agree z hz)).app N ≪≫
    ((stagesInd E.D I.inner.D (units z) hB hF).app N).symm⟩

theorem family_subflat {B : FlatModel K} (I : Subflat F B) {x : T} (hx : x ∈ B.pts)
    {keep : ∀ z, S κ (K z) → Prop}
    (iso : ∀ z, ∀ {N M : S κ (K z)}, (N ≅ M) → keep z N → keep z M)
    {M : S κ (K x)} (h : HasFamily units F keep x M) : HasFamily units B keep x M := by
  obtain ⟨_,N,sn,⟨e⟩,all⟩ := h
  obtain ⟨Y,sy,a⟩ := subflat_label units F I hx sn
  obtain ⟨i⟩ := a x hx
  refine ⟨hx,Y,sy,⟨i.symm ≪≫ e⟩,fun z hz => ?_⟩
  obtain ⟨j⟩ := a z hz
  exact iso z j (all z (I.sub hz))

theorem constant_family {x : T} (hx : x ∈ F.pts) {M : S κ (K x)}
    (sm : M.IsIrreducible) (ct : Blocks.Constant M) :
    HasFamily units F (fun _ N => N.IsIrreducible ∧ Blocks.Constant N) x M := by
  let _ := F.compact
  let D := F.atPt x hx
  let j := Subgroup.inclusion D.sub
  let N := (pull j D.D.cont).obj M
  have cn : Blocks.Constant N := fun l v => ct (j l) v
  have c : Carries M.representation N.representation (LinearEquiv.refl κ M) :=
    ⟨fun g => ⟨1,fun v => (ct g v).trans (cn 1 v).symm⟩,
      fun l => ⟨j l,fun _ => rfl⟩⟩
  have sn : N.IsIrreducible := c.irred sm
  refine ⟨hx,N,sn,(Blocks.recovery (units x) (D.levi_units (units x)) D.D D.product N sn M sm).mpr
    ⟨Blocks.trivial_res (units x) D.D M ct⟩, fun z hz => ⟨inducedAt_simple units F hz sn,?_⟩⟩
  exact Blocks.trivial_ind (units z) _ ((F.atPt z hz).levi_units (units z))
    (F.atPt z hz).product N sn cn

end CuspidalInduction.LocalCenter
