import Langlands.Representation.Exponents.Central
import Langlands.Representation.SubrepresentationLattice
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RepresentationTheory.Irreducible

/-!
# Independence of scalar central-character spaces and transfer along intertwiners

For a representation of a group over a field, the spaces on which the centre acts by
pairwise distinct characters are independent. Consequently, if a subrepresentation is
the sum of its intersections with such spaces, a vector of prescribed central character
in its image under an intertwiner is the image of a vector of the same central character
in the subrepresentation. With irreducible spaces this gives the containment and
kernel statements used for Jacquet modules of principal series.
-/

namespace Langlands

universe uk uG uV uW

variable {k : Type uk} [Field k] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module k V] {W : Type uW} [AddCommGroup W] [Module k W]

/-- The image of a subrepresentation under an intertwiner. -/
def Subrepresentation.mapIntertwining {ρ : Representation k G V} {π : Representation k G W}
    (f : ρ.IntertwiningMap π) (S : Subrepresentation ρ) : Subrepresentation π where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨ρ g v, S.apply_mem_toSubmodule g hv,
      Representation.IntertwiningMap.isIntertwining ρ π f g v⟩

theorem Subrepresentation.mem_mapIntertwining {ρ : Representation k G V}
    {π : Representation k G W} (f : ρ.IntertwiningMap π) (S : Subrepresentation ρ) (w : W) :
    w ∈ Subrepresentation.mapIntertwining f S ↔ ∃ v ∈ S, f v = w :=
  Iff.rfl

/-- Scalar central-character spaces of pairwise distinct characters are independent. -/
theorem iSupIndep_centralCharacterSpace_one (ρ : Representation k G V) {ι : Type*}
    (χ : ι → Subgroup.center G →* kˣ) (hχ : Function.Injective χ) :
    iSupIndep (fun i => (centralCharacterSpace ρ (χ i) 1).toSubmodule) := by
  let f : Subgroup.center G → Module.End k V := fun z => ρ (z : G)
  have hcomm (z z' : Subgroup.center G) : Commute (f z) (f z') := by
    change ρ (z : G) * ρ (z' : G) = ρ (z' : G) * ρ (z : G)
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z'.property (z : G)]
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  let c : ι → Subgroup.center G → k := fun i z => (χ i z : k)
  have hc : Function.Injective c := by
    intro i j hij
    apply hχ
    ext z
    exact congrFun hij z
  refine (h.comp hc).mono ?_
  intro i v hv
  change v ∈ ⨅ z : Subgroup.center G, Module.End.genEigenspace (ρ (z : G)) (χ i z : k) 1 at hv
  simp only [Function.comp_apply, Submodule.mem_iInf] at hv ⊢
  intro z
  exact (Module.End.genEigenspace (ρ (z : G)) (χ i z : k)).monotone le_top (hv z)

/-- If a subrepresentation is the sum of its intersections with the scalar central-character
spaces of pairwise distinct characters, then a vector of the image whose central character is
one of them is the image of a vector of the subrepresentation with the same character. -/
theorem exists_mem_inf_centralCharacterSpace_of_map {ρ : Representation k G V}
    {π : Representation k G W} {ι : Type*} (χ : ι → Subgroup.center G →* kˣ)
    (hχ : Function.Injective χ) (S : Subrepresentation ρ)
    (hS : S = ⨆ i, S ⊓ centralCharacterSpace ρ (χ i) 1) (f : ρ.IntertwiningMap π) (i₀ : ι)
    {v : V} (hv : v ∈ S) (hfv : f v ∈ centralCharacterSpace π (χ i₀) 1) :
    ∃ a ∈ S ⊓ centralCharacterSpace ρ (χ i₀) 1, f a = f v := by
  classical
  let C (i : ι) := centralCharacterSpace ρ (χ i) 1
  let C' (i : ι) := centralCharacterSpace π (χ i) 1
  have hv' : v ∈ ⨆ i, (S ⊓ C i).toSubmodule := by
    rw [← Langlands.Subrepresentation.toSubmodule_iSup]
    change v ∈ (⨆ i, S ⊓ C i)
    rw [← hS]
    exact hv
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).mp hv'
  refine ⟨a i₀, ha i₀, ?_⟩
  have hfa : f v = ∑ i ∈ a.support, f (a i) := by
    rw [← hsum, Finsupp.sum, map_sum]
  have hrest : f v - f (a i₀) = ∑ i ∈ a.support.erase i₀, f (a i) := by
    by_cases hi : i₀ ∈ a.support
    · rw [hfa, Finset.sum_erase_eq_sub hi]
    · have h0 : a i₀ = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, map_zero, sub_zero, hfa, Finset.erase_eq_of_notMem hi]
  have hmem : f v - f (a i₀) ∈ ⨆ (j) (_ : j ≠ i₀), (C' j).toSubmodule := by
    rw [hrest]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hai : a i ∈ C i := (ha i).2
    have hfai : f (a i) ∈ (C' i).toSubmodule := map_mem_centralCharacterSpace f (χ i) 1 hai
    exact (le_iSup₂ (f := fun (j : ι) (_ : j ≠ i₀) => (C' j).toSubmodule) i hne) hfai
  have hmem' : f v - f (a i₀) ∈ (C' i₀).toSubmodule :=
    Submodule.sub_mem _ hfv (map_mem_centralCharacterSpace f (χ i₀) 1 (ha i₀).2)
  have hdisj := (iSupIndep_def.mp (iSupIndep_centralCharacterSpace_one π χ hχ)) i₀
  have hz : f v - f (a i₀) = 0 := (Submodule.disjoint_def.mp hdisj) _ hmem' hmem
  exact (sub_eq_zero.mp hz).symm

/-- A subrepresentation contained in one whose representation is irreducible is zero or all
of it. -/
theorem eq_bot_or_eq_of_le_of_isIrreducible {ρ : Representation k G V}
    {C T : Subrepresentation ρ} (hC : C.toRepresentation.IsIrreducible) (hT : T ≤ C) :
    T = ⊥ ∨ T = C := by
  let T' : Subrepresentation C.toRepresentation :=
    { toSubmodule := T.toSubmodule.comap C.toSubmodule.subtype
      apply_mem_toSubmodule := fun g x hx => T.apply_mem_toSubmodule g hx }
  rcases hC.eq_bot_or_eq_top T' with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hv' : (⟨v, hT hv⟩ : C.toSubmodule) ∈ T' := hv
      rw [h] at hv'
      have h0 : (⟨v, hT hv⟩ : C.toSubmodule) = 0 := hv'
      have hv0 : v = 0 := congrArg Subtype.val h0
      rw [hv0]
      exact Submodule.zero_mem _
    · have h0 : v = 0 := hv
      rw [h0]
      exact Submodule.zero_mem _
  · right
    apply le_antisymm hT
    intro v hv
    have hv' : (⟨v, hv⟩ : C.toSubmodule) ∈ T' := by
      rw [h]
      exact trivial
    exact hv'

/-- Transfer along an intertwiner into an irreducible central-character space. Suppose a
subrepresentation `S` is split by the scalar central-character spaces of pairwise distinct
characters, the space `C` of `χ i₀` is irreducible, and some vector of `S` has nonzero image
of central character `χ i₀`. Then `C` lies in `S` and meets the kernel trivially. -/
theorem le_and_ker_inf_eq_bot_of_map {ρ : Representation k G V}
    {π : Representation k G W} {ι : Type*} (χ : ι → Subgroup.center G →* kˣ)
    (hχ : Function.Injective χ) (S : Subrepresentation ρ)
    (hS : S = ⨆ i, S ⊓ centralCharacterSpace ρ (χ i) 1) (i₀ : ι)
    (hC : (centralCharacterSpace ρ (χ i₀) 1).toRepresentation.IsIrreducible)
    (f : ρ.IntertwiningMap π) {v : V} (hv : v ∈ S)
    (hfv : f v ∈ centralCharacterSpace π (χ i₀) 1) (hne : f v ≠ 0) :
    centralCharacterSpace ρ (χ i₀) 1 ≤ S ∧ f.ker ⊓ centralCharacterSpace ρ (χ i₀) 1 = ⊥ := by
  obtain ⟨a, ha, hfa⟩ := exists_mem_inf_centralCharacterSpace_of_map χ hχ S hS f i₀ hv hfv
  have ha0 : f a ≠ 0 := hfa ▸ hne
  constructor
  · rcases eq_bot_or_eq_of_le_of_isIrreducible hC
      (inf_le_right : S ⊓ centralCharacterSpace ρ (χ i₀) 1 ≤ _) with h | h
    · exfalso
      rw [h] at ha
      have h0 : a = 0 := ha
      exact ha0 (by rw [h0, map_zero])
    · rw [← h]
      exact inf_le_left
  · rcases eq_bot_or_eq_of_le_of_isIrreducible hC
      (inf_le_right : f.ker ⊓ centralCharacterSpace ρ (χ i₀) 1 ≤ _) with h | h
    · exact h
    · exfalso
      have hmem : a ∈ f.ker ⊓ centralCharacterSpace ρ (χ i₀) 1 := by
        rw [h]
        exact ha.2
      exact ha0 hmem.1

end Langlands
