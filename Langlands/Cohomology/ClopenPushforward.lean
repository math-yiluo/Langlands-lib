import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Geometry.FormalGroup.DeligneLatticeBaseChange
import Langlands.Cohomology.DerivedComparison
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono

/-! # Ordinary cohomology under pushforward from an open and closed subspace -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.TopologicalDerivedSections

variable {X Y : TopCat.{0}} {R : Type} [CommRing R] (f : X ⟶ Y)

/-- Direct image carries injective module sheaves to injective module sheaves. -/
instance modulePushforward_preservesInjectiveObjects :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

instance modulePushforward_additive : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (hf : IsOpenEmbedding f) (hclosed : IsClosed (Set.range f))

include hf hclosed in
/-- Pushforward from an open and closed subspace preserves epimorphisms. -/
theorem modulePushforward_preservesEpimorphisms_of_clopen :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesEpimorphisms where
  preserves {F F'} φ hφ := by
    have hl := (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{0} R) φ).2 hφ
    apply (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{0} R) _).1
    constructor
    intro U s
    rw [Opens.mem_grothendieckTopology]
    intro y hy
    by_cases h : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := h
      have hx : x ∈ (Opens.map f).obj U := hy
      obtain ⟨W, i, ⟨t, ht⟩, hxW⟩ := (Opens.mem_grothendieckTopology _).1
        (hl.imageSieve_mem (U := (Opens.map f).obj U) s) x hx
      let V := hf.functor.obj W
      let j : V ⟶ U := homOfLE (fun _ ⟨z, hz, hzy⟩ => hzy ▸ i.le hz)
      let k : (Opens.map f).obj V ⟶ W := homOfLE (fun z ⟨w, hw, hzw⟩ => hf.injective hzw ▸ hw)
      refine ⟨V, j, ⟨F.obj.map k.op t, ?_⟩, ⟨x, hxW, rfl⟩⟩
      change φ.hom.app _ (F.obj.map k.op t) = F'.obj.map ((Opens.map f).map j).op s
      refine (NatTrans.naturality_apply φ.hom k.op t).trans ?_
      refine (congrArg (F'.obj.map k.op) ht).trans ?_
      exact (F'.obj.map_comp_apply i.op k.op s).symm
    · let V : Opens Y := U ⊓ ⟨(Set.range f)ᶜ, hclosed.isOpen_compl⟩
      let j : V ⟶ U := homOfLE inf_le_left
      have he : (Opens.map f).obj V = ⊥ := by
        ext x
        exact ⟨fun hx => (hx.2 ⟨x, rfl⟩).elim, False.elim⟩
      have hz : IsZero (F'.obj.obj (op ((Opens.map f).obj V))) :=
        (IsZero.iff_id_eq_zero _).2 ((F'.isTerminalOfEqEmpty he).hom_ext _ _)
      have hs : Subsingleton (F'.obj.obj (op ((Opens.map f).obj V))) :=
        ModuleCat.subsingleton_of_isZero hz
      exact ⟨V, j, ⟨0, hs.elim _ _⟩, hy, h⟩

/-- Ordinary cohomology on the ambient space of a sheaf pushed forward from an
open and closed subspace agrees with its ordinary cohomology on that subspace. -/
def clopenPushforwardCohomologyIso (i : ℕ) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙ ordinaryCohomology Y R i ≅
      ordinaryCohomology X R i := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  letI : P.PreservesEpimorphisms := modulePushforward_preservesEpimorphisms_of_clopen f hf hclosed
  letI : P.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels P
  exact (DerivedComparison.rightDerivedCompIso (Langlands.Sheaf.CompactSupport.globalSections
    (X := X) (R := R)) (𝟭 (ModuleCat.{0} R)) P
    (Langlands.Sheaf.CompactSupport.globalSections (X := Y) (R := R))
    (Iso.refl _) i).symm

end Langlands.Cohomology.TopologicalDerivedSections
