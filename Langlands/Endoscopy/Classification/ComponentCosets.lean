import Langlands.Endoscopy.Classification.ArthurCosets

/-! # Finite families of cosets detecting distributions on a component -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open HarmonicAnalysis HarmonicAnalysis.HomogeneousFunctions.Renard
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe g e
variable (H : LocalGroup.{g})

def side (a : H.X) : ZMod 2 := if a ∈ H.identity then 0 else 1

abbrev SideTest (d : ZMod 2) := {f : SchwartzBruhat H.X // ∀ x, H.side x ≠ d → f x = 0}

variable {H} {d : ZMod 2} {K : OpenSubgroup H.X} {a : H.X}

theorem coset_side (hc : IsCompact (K : Set H.X)) (hk : K ≤ H.identity) (ha : H.side a = d) :
    ∀ x, H.side x ≠ d → cosetTest K hc a x = 0 := by
  intro x hx
  apply cosetTest_apply_of_notMem
  rintro ⟨k,rfl⟩
  have iff : a * (k : H.X) ∈ H.identity ↔ a ∈ H.identity := by
    exact H.identity.mul_mem_cancel_right (hk k.property)
  apply hx
  simpa only [side, iff] using ha

variable {E : Type e} [AddCommGroup E] [Module ℂ E]
    (L : SchwartzBruhat H.X →ₗ[ℂ] E) (d : ZMod 2) (K : OpenSubgroup H.X) (hc : IsCompact (K : Set H.X))

/-- A basis of observed values of tests on a single component. -/
structure CosetBasis where
  inside : K ≤ H.identity
  n : ℕ
  point : Fin n → H.X
  mem : ∀ j, H.side (point j) = d
  independent : LinearIndependent ℂ (fun j => L (cosetTest K hc (point j)))
  spans : ∀ f : H.SideTest d, L f.val ∈
    Submodule.span ℂ (Set.range fun j => L (cosetTest K hc (point j)))

namespace CosetBasis
variable {L d K hc} (C : CosetBasis (H := H) L d K hc)

def test (j : Fin C.n) : H.SideTest d := ⟨_,coset_side hc C.inside (C.mem j)⟩

theorem detects (A : E →ₗ[ℂ] ℂ) :
    (∀ f : H.SideTest d, A (L f.val) = 0) ↔ ∀ j, A (L (C.test j).val) = 0 := by
  refine ⟨fun h j => h (C.test j),fun h f => ?_⟩
  have le : Submodule.span ℂ (Set.range fun j => L (cosetTest K hc (C.point j))) ≤
      LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  exact le (C.spans f)

variable [FiniteDimensional ℂ E]

theorem bound : C.n ≤ Module.finrank ℂ E := by
  simpa only [Fintype.card_fin] using C.independent.fintype_card_le_finrank

private theorem select {ι : Type*} (v : ι → E) :
    ∃ (n : ℕ) (a : Fin n → ι), LinearIndependent ℂ (v ∘ a) ∧
      Submodule.span ℂ (Set.range (v ∘ a)) = Submodule.span ℂ (Set.range v) := by
  obtain ⟨κ,i,_,hs,hi⟩ := exists_linearIndependent' ℂ v
  let := hi.finite
  let := Fintype.ofFinite κ
  let b := (Fintype.equivFin κ).symm
  refine ⟨_, i ∘ b, hi.comp b b.injective,?_⟩
  change Submodule.span ℂ (Set.range ((v ∘ i) ∘ b)) = _
  rwa [b.surjective.range_comp]

variable (L d K hc)

omit [FiniteDimensional ℂ E] in
private theorem invariant_mem (f : H.SideTest d)
    (hf : ∀ k : K, Hecke.TestFunction.rightTranslate (k : H.X) f.val = f.val) :
    L f.val ∈ Submodule.span ℂ (Set.range fun a : {a // H.side a = d} =>
      L (cosetTest K hc a.val)) := by
  obtain ⟨n,a,c,_,_,hs,he⟩ := Hecke.RenardTestDecomposition.rightInvariantExpansion H.X K hc f.val hf
  have mem (j : Fin n) : H.side (a j) = d := by
    have hn : a j ∈ Function.support (f.val : H.X → ℂ) := by
      rw [hs]
      exact Set.mem_iUnion.mpr ⟨j,1,by simp⟩
    exact Classical.byContradiction fun h => hn (f.property _ h)
  let : LocallyCompactSpace H.identity.toSubgroup := H.identity.isClosed.locallyCompactSpace
  rw [expansion_eq H.identity.isClosed hc he,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a j,mem j⟩,rfl⟩)

/-- The entire image is already spanned by indicator values at each sufficiently
small level. This includes the zero-dimensional case. -/
theorem exists_level (U : OpenSubgroup H.X) :
    ∃ V : OpenSubgroup H.X, V ≤ U ∧ IsCompact (V : Set H.X) ∧
      ∀ K : OpenSubgroup H.X, K ≤ V → ∀ hc : IsCompact (K : Set H.X),
        Nonempty (CosetBasis (H := H) L d K hc) := by
  let v : H.SideTest d → E := fun f => L f.val
  obtain ⟨n,b,_,hb⟩ := select v
  let S : Finset (SchwartzBruhat H.X) := Finset.univ.image fun j => (b j).val
  obtain ⟨V,hv,hc,hi⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance H.X S (U ⊓ H.identity)
  refine ⟨V,le_trans hv inf_le_left,hc,?_⟩
  intro K hk hK
  let w := fun a : {a // H.side a = d} => L (cosetTest K hK a.val)
  obtain ⟨m,a,ha,hs⟩ := select w
  refine ⟨⟨hk.trans (hv.trans inf_le_right),m,fun j => (a j).val,fun j => (a j).property,ha,?_⟩⟩
  intro f
  change v f ∈ Submodule.span ℂ (Set.range (w ∘ a))
  rw [hs]
  have le : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w) := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : (b j).val ∈ S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact invariant_mem L d K hK (b j) fun k =>
      Hecke.TestFunction.ext ((hi _ hj).2 ⟨k,hk k.property⟩)
  exact le (Submodule.subset_span (Set.mem_range_self f))

/-- A single compact open level suffices simultaneously on both components. -/
theorem common (U : OpenSubgroup H.X) :
    ∃ (V : OpenSubgroup H.X) (hv : IsCompact (V : Set H.X)), V ≤ U ∧
      Nonempty (∀ d : ZMod 2, CosetBasis (H := H) L d V hv) := by
  obtain ⟨V,hu,_,h₀⟩ := exists_level L 0 U
  obtain ⟨J,hj,hc,h₁⟩ := exists_level L 1 V
  refine ⟨J,hc,hj.trans hu,⟨fun d => Classical.choice ?_⟩⟩
  have cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases d with rfl | rfl
  · exact h₀ J hj hc
  exact h₁ J le_rfl hc


end CosetBasis
end Langlands.Endoscopy.Classification.LocalGroup
