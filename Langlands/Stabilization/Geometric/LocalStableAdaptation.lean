import Langlands.Stabilization.Geometric.LocalSourceSlices

/-! # Adapting the translated bases to stable distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TranslatedUnipotent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {J : Type} [Fintype J]

/-- Keep the specified vectors of a finite basis and extend them first
with vectors of `S`, until their span contains `S`. -/
theorem extend_along {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis J ℂ V) (s : Set J) (S : Set V) :
    ∃ a : Module.Basis J ℂ V, EqOn a b s ∧
      S ⊆ Submodule.span ℂ (a '' (s ∪ a ⁻¹' S)) := by
  classical
  have hb : LinearIndepOn ℂ id (b '' s) :=
    b.linearIndependent.linearIndepOn_id.mono (image_subset_range _ _)
  obtain ⟨u, hu, hbu, hs, hi⟩ :=
    exists_linearIndepOn_id_extension hb (subset_union_left (t := S))
  let c := Module.Basis.extend hi
  let e := b.indexEquiv c
  let g : s → hi.extend (subset_univ _) :=
    fun j => ⟨b j.val, hi.subset_extend _ (hbu (mem_image_of_mem _ j.property))⟩
  have hg : Function.Injective g := by
    intro i j hij
    exact Subtype.ext (b.injective (congrArg Subtype.val hij))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : s => e j.val) g
    (e.injective.comp Subtype.val_injective) hg
  let a := c.reindex (e.trans σ).symm
  have he : EqOn a b s := by
    intro j hj
    rw [show a j = c (σ (e j)) from c.reindex_apply _ _, hσ ⟨j, hj⟩]
    exact Module.Basis.extend_apply_self hi (g ⟨j, hj⟩)
  refine ⟨a, he, (subset_union_right.trans hs).trans (Submodule.span_mono ?_)⟩
  intro x hx
  rcases hu hx with ⟨j, hj, rfl⟩ | h
  · exact ⟨j, Or.inl hj, he hj⟩
  · let i : hi.extend (subset_univ _) := ⟨x, hi.subset_extend _ hx⟩
    have ha : a ((e.trans σ).symm i) = x := by
      simp only [a, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      exact Module.Basis.extend_apply_self hi i
    exact ⟨_, Or.inr (show a _ ∈ S from ha.symm ▸ h), ha⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Z : Type}
  (T : TranslatedUnipotent X Z J) (R : StableSource X)

/-- Change the complementary vectors at each centre, retaining all
parabolic labels and their values. -/
def adapt : TranslatedUnipotent X Z J where
  lift := T.lift
  centre := T.centre
  fibre := T.fibre
  basis z := (extend_along (T.basis z) T.par
    {x | x.val ∈ stableDual X.tests (sourceRows X R)}).choose
  par := T.par

theorem adapt_par (z : Z) : EqOn ((T.adapt R).basis z) (T.basis z) T.par :=
  (extend_along (T.basis z) T.par
    {x | x.val ∈ stableDual X.tests (sourceRows X R)}).choose_spec.1

theorem adapt_span (z : Z) (x : (T.centre z).distributions)
    (hx : x.val ∈ stableDual X.tests (sourceRows X R)) :
    x ∈ Submodule.span ℂ ((T.adapt R).basis z ''
      (T.par ∪ {j | ((T.adapt R).basis z j).val ∈ stableDual X.tests (sourceRows X R)})) :=
  (extend_along (T.basis z) T.par
    {x | x.val ∈ stableDual X.tests (sourceRows X R)}).choose_spec.2 hx

section Tests

variable {H : Type*} [AddCommGroup H] [Module ℂ H] (q : H →ₗ[ℂ] X.tests.Q)

theorem adapt_zeroSpace : (T.adapt R).zeroSpace q = T.zeroSpace q := by
  ext f
  rw [mem_zeroSpace, mem_zeroSpace]
  refine forall_congr' fun z => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [T.adapt_par R z hj]

theorem adapt_doubleZeroSpace : (T.adapt R).doubleZeroSpace q = T.doubleZeroSpace q := by
  ext f
  rw [mem_doubleZeroSpace, mem_doubleZeroSpace]
  rfl

theorem adapt_unsZeroSpace :
    (T.adapt R).unsZeroSpace q R = T.unsZeroSpace q R := by
  rw [unsZeroSpace, unsZeroSpace, adapt_zeroSpace]

variable (G : SourceCentre X)

theorem adapt_zeroTests : G.zeroTests (T.adapt R) = G.zeroTests T :=
  iInf_congr fun _ => T.adapt_zeroSpace R _

theorem adapt_doubleZeroTests : G.doubleZeroTests (T.adapt R) = G.doubleZeroTests T :=
  iInf_congr fun _ => T.adapt_doubleZeroSpace R _

theorem adapt_unsZeroTests : G.unsZeroTests (T.adapt R) R = G.unsZeroTests T R :=
  iInf_congr fun _ => T.adapt_unsZeroSpace R _

end Tests

/-- The same proper Levis, lower bases and induction formulas apply after
the ambient change of basis. -/
def InductionTable.adapt [CharZero F] {T : TranslatedUnipotent X Z J}
    {laws : DescentLaws.{0}} {P : Type*} (I : T.InductionTable laws P)
    (R : StableSource X) : (T.adapt R).InductionTable laws P where
  M := I.M
  levi := I.levi
  proper := I.proper
  K := I.K
  lower := I.lower
  lifts := I.lifts
  covers := by
    intro j hj
    obtain ⟨p, k, hk, h⟩ := I.covers j hj
    exact ⟨p, k, hk, fun z => by rw [T.adapt_par R z hj, h z]⟩
  induces := by
    intro p z k
    have he : (fun j => ((T.adapt R).basis z j).val) '' (T.adapt R).par =
        (fun j => (T.basis z j).val) '' T.par :=
      Set.EqOn.image_eq (s := T.par) (fun _ hj => congrArg Subtype.val (T.adapt_par R z hj))
    rw [he]
    exact I.induces p z k

end Langlands.Stabilization.Geometric.TranslatedUnipotent
