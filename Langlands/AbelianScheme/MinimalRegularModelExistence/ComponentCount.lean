import WeilConjectures.Mathlib.Topology.KrullDimension
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.NoetherianSpace

/-! # Counting components that contain more than one point -/

open Set TopologicalSpace Topology

namespace Langlands.AbelianScheme

private abbrev NontrivialComponents (X : Type*) [TopologicalSpace X] :=
  {D : Set X // D ∈ irreducibleComponents X ∧ D.Nontrivial}

/-- The natural cardinality of the set of irreducible components containing two distinct points.
This set is finite for a Noetherian space. -/
noncomputable def nontrivialComponentCount (X : Type*) [TopologicalSpace X] : ℕ :=
  Nat.card (NontrivialComponents X)

private theorem finiteNontrivialComponents (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (NontrivialComponents X) :=
  (NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1).to_subtype

private theorem componentCount_lt_of_constant_component
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [NoetherianSpace Y] [QuasiSober Y]
    {f : X → Y} (hf : Continuous f) (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    {E : Set X} (hE : E ∈ irreducibleComponents X) (hEnt : E.Nontrivial)
    (hconst : (f '' E).Subsingleton) :
    nontrivialComponentCount Y < nontrivialComponentCount X := by
  classical
  have : Finite (NontrivialComponents X) := finiteNontrivialComponents X
  have : Finite (NontrivialComponents Y) := finiteNontrivialComponents Y
  have liftComponent (D : NontrivialComponents Y) :
      ∃ A : NontrivialComponents X, f '' (A : Set X) = D := by
    obtain ⟨η, hη⟩ :=
      QuasiSober.sober D.property.1.1 (isClosed_of_mem_irreducibleComponents _ D.property.1)
    obtain ⟨x, hx⟩ := hsurj η
    let A := irreducibleComponent x
    have hηA : η ∈ f '' A := ⟨x, mem_irreducibleComponent, hx⟩
    have hsubset : (D : Set Y) ⊆ f '' A :=
      (hη.mem_closed_set_iff (hclosed _ isClosed_irreducibleComponent)).mp hηA
    have himage : f '' A = (D : Set Y) :=
      (D.property.1.2 (isIrreducible_irreducibleComponent.image f hf.continuousOn) hsubset).antisymm
        hsubset
    have hAnt : A.Nontrivial := by
      by_contra h
      exact (not_nontrivial_iff.mpr ((not_nontrivial_iff.mp h).image f))
        (himage.symm ▸ D.property.2)
    exact ⟨⟨A, irreducibleComponent_mem_irreducibleComponents x, hAnt⟩, himage⟩
  choose g hg using liftComponent
  have hginj : Function.Injective g := fun D D' heq ↦
    Subtype.ext ((hg D).symm.trans (heq ▸ hg D'))
  have hmiss : (⟨E, hE, hEnt⟩ : NontrivialComponents X) ∉ Set.range g := by
    rintro ⟨D, hD⟩
    have h : f '' E = (D : Set Y) := by simpa only [hD] using hg D
    exact (not_nontrivial_iff.mpr hconst) (h.symm ▸ D.property.2)
  let : Fintype (NontrivialComponents X) := Fintype.ofFinite _
  let : Fintype (NontrivialComponents Y) := Fintype.ofFinite _
  change Nat.card (NontrivialComponents Y) < Nat.card (NontrivialComponents X)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_of_notMem g hginj hmiss

/-- A continuous closed surjection between Noetherian quasi-sober spaces strictly decreases
`nontrivialComponentCount` if the source is T₀ of Krull dimension at most one and two distinct
points related by specialization have the same image. -/
theorem nontrivialComponentCount_lt_of_specializes
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [NoetherianSpace Y] [QuasiSober X] [T0Space X] [QuasiSober Y]
    {f : X → Y} (hf : Continuous f) (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    (hdim : topologicalKrullDim X ≤ 1) {a b : X} (hab : a ⤳ b) (hne : a ≠ b)
    (heq : f a = f b) :
    nontrivialComponentCount Y < nontrivialComponentCount X := by
  let := specializationOrder X
  have hab' : b < a := lt_of_le_of_ne hab hne.symm
  have hminmax := Order.krullDim_le_one_iff.mp
    ((topologicalKrullDim_eq_krullDim_specializationOrder (X := X)).symm ▸ hdim)
  have hmax : IsMax a := (hminmax a).resolve_left (not_isMin_of_lt hab')
  have hmin : IsMin b := (hminmax b).resolve_right (not_isMax_of_lt hab')
  let E := irreducibleComponent a
  have hE := irreducibleComponent_mem_irreducibleComponents a
  obtain ⟨η, hη⟩ :=
    QuasiSober.sober hE.1 (isClosed_of_mem_irreducibleComponents _ hE)
  have haη : η = a := hmax.eq_of_ge (hη.specializes mem_irreducibleComponent)
  subst η
  have hb : b ∈ E := hη.specializes_iff_mem.mp hab
  have hEnt : E.Nontrivial := ⟨a, mem_irreducibleComponent, b, hb, hne⟩
  have hbclosed : IsClosed ({b} : Set X) := by
    refine closure_eq_iff_isClosed.mp (Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure)
    exact Set.mem_singleton_iff.mpr (hmin.eq_of_le (specializes_iff_mem_closure.mpr hx))
  have hfbclosed : IsClosed ({f b} : Set Y) := by
    simpa only [Set.image_singleton] using hclosed _ hbclosed
  have hconst : f '' E ⊆ {f b} := by
    rintro _ ⟨z, hz, rfl⟩
    have h := (hη.specializes hz).map hf
    rw [heq] at h
    exact hfbclosed.closure_eq ▸ specializes_iff_mem_closure.mp h
  exact componentCount_lt_of_constant_component hf hclosed hsurj hE hEnt
    (Set.subsingleton_singleton.anti hconst)

end Langlands.AbelianScheme
