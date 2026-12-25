import Langlands.Stabilization.Local.Weighted.Expansions.OrbitalBasis
import Langlands.Endoscopy.Weighted.OrbitValuesProof
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Independence and spanning of normalized orbital distributions

The normalized orbital integrals at representatives of distinct relevant
orbits in one semisimple fibre form a basis of the local geometric dual
(Mœglin–Waldspurger, vol. 1, II.3.2, printed p. 281). Spanning comes from
`OrbitalSpace.geometricAt_le_span`. Independence comes from the supports:
each lies in the closure of its orbit and contains the representative, and
distinct orbits have distinct closures. -/

open MulAction Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.HarmonicAnalysis.Distribution

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v s w

namespace OrbitCoordinates

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {P : OrbitalSpace A p} {ι : Type w} {x : ι → P.X}

/-- The support of the pullback of a functional is stable under the action,
since translating a test multiplies its image by the unit `ω(g⁻¹)`. -/
private lemma translated_support (τ : Dist A) {z : P.X}
    (hz : z ∈ support (τ.comp P.test)) (g : P.G) :
    g • z ∈ support (τ.comp P.test) := by
  let Z := (fun y : P.X => g • y) ⁻¹' support (τ.comp P.test)
  have hc : IsClosed Z := (isClosed_support _).preimage (continuous_const_smul g)
  suffices h : τ.comp P.test ∈ supportedOn Z from support_subset_of_mem_supportedOn hc h hz
  intro f hf
  have hfg : (τ.comp P.test) (Hecke.TestFunction.pullback (Homeomorph.smul g⁻¹) f) = 0 := by
    apply mem_supportedOn_support
    intro y hy
    apply hf
    change g • (g⁻¹ • y) ∈ support (τ.comp P.test)
    rwa [smul_inv_smul]
  rw [LinearMap.comp_apply, P.transforms, map_smul, smul_eq_mul] at hfg
  exact (mul_eq_zero.mp hfg).resolve_left (Units.ne_zero _)

/-- Two orbits with the same closure coincide: each orbit is
relatively open in its closure, where the other orbit is dense. -/
private lemma orbit_eq_of_closure [T2Space Y] (P : OrbitalSpace A p) {y z : P.X}
    (h : closure (orbit P.G y) = closure (orbit P.G z)) :
    orbit P.G y = orbit P.G z := by
  obtain ⟨U,C,hu,hc,he⟩ := P.orbit_isLocallyClosed y
  have hy := mem_orbit_self (M := P.G) y
  have hyu : y ∈ U := ((Set.ext_iff.mp he y).mp hy).1
  have hyz : y ∈ closure (orbit P.G z) := h ▸ subset_closure hy
  obtain ⟨w,hw,hz⟩ := mem_closure_iff.mp hyz U hu hyu
  have hs : closure (orbit P.G z) ⊆ C := by
    rw [← h]
    exact closure_minimal (he ▸ Set.inter_subset_right) hc
  have hwy : w ∈ orbit P.G y := he ▸ ⟨hw,hs (subset_closure hz)⟩
  exact (orbit_eq_iff.mpr hwy).symm.trans (orbit_eq_iff.mpr hz)

/-- Functionals supported on the closures of distinct orbits, each seeing its
base point, are linearly independent. -/
private lemma independent [T2Space Y] (hd : Function.Injective (fun i => orbit P.G (x i)))
    (τ : ι → Dist A) (ht : ∀ i, (τ i).comp P.test ∈ supportedOn (closure (orbit P.G (x i))) ∧
      x i ∈ support ((τ i).comp P.test)) : LinearIndependent ℂ τ := by
  classical
  rw [linearIndependent_iff']
  intro s b hb k hk
  by_contra hbk
  let t := s.filter fun j => b j ≠ 0
  let C := fun i => closure (orbit P.G (x i))
  obtain ⟨i,hi,hmax⟩ := Finset.exists_maximalFor C t ⟨k,Finset.mem_filter.mpr ⟨hk,hbk⟩⟩
  let Z := ⋃ j ∈ t.erase i, C j
  have hc : IsClosed Z := (t.erase i).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hx : x i ∉ Z := by
    intro hm
    obtain ⟨j,hj,hij⟩ := Set.mem_iUnion₂.mp hm
    have hle : C i ≤ C j := by
      apply closure_minimal _ isClosed_closure
      rintro _ ⟨g,rfl⟩
      exact smul_closure_orbit_subset g (x j) ⟨x i,hij,rfl⟩
    obtain ⟨hne,hjt⟩ := Finset.mem_erase.mp hj
    exact hne (hd (orbit_eq_of_closure P (le_antisymm (hmax hjt hle) hle)))
  have hnot : (τ i).comp P.test ∉ supportedOn Z :=
    fun h => hx (support_subset_of_mem_supportedOn hc h (ht i).2)
  rw [mem_supportedOn_iff] at hnot
  push Not at hnot
  obtain ⟨f,hf,hif⟩ := hnot
  have hsum := DFunLike.congr_fun hb (P.test f)
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_filter.mp hi).1] at hsum
  · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 hif) hsum
  · intro j hj hne
    by_cases hz : b j = 0
    · rw [hz,zero_smul,LinearMap.zero_apply]
    rw [LinearMap.smul_apply]
    have hjt : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hj,hz⟩⟩
    have he : τ j (P.test f) = 0 :=
      (ht j).1 f fun z hz => hf z (Set.mem_iUnion₂.mpr ⟨j,hjt,hz⟩)
    rw [he, smul_zero]

end OrbitCoordinates
open OrbitCoordinates

/-- The normalized orbital integrals at the chosen representatives give the
unique basis of the local geometric dual at `c` with these values. -/
theorem orbitalBasis : OrbitalBasisStatement.{u,v,s,w} := by
  intro A Y _ _ _ _ p P c ι x L hπ hd hcov hω hL
  choose τ hτ using fun i => ((L i).existsUnique_represents (hL i)).exists
  have ht := fun i => (L i).support_represents (hω i) (hL i) (hτ i)
  let D := geometricAt A (classFilter p c)
  have hD (i) : τ i ∈ D := by
    have hs := P.fiberSupport (Set.finite_singleton c) (τ i)
    rw [iSup_singleton] at hs
    apply hs.mpr
    refine supportedOn_mono (closure_minimal ?_ (isClosed_singleton.preimage P.cont)) (ht i).1
    rintro _ ⟨g,rfl⟩
    exact (P.invariant g (x i)).trans (hπ i)
  have hc : P.CoversFiber c (Set.range τ) := by
    intro y hy hpos
    obtain ⟨i,hi⟩ := hcov y hy hpos
    refine ⟨τ i, ⟨i,rfl⟩, ?_, ?_⟩
    · rw [orbit_eq_iff.mpr hi]
      exact (ht i).1
    · obtain ⟨g,rfl⟩ := hi
      exact translated_support _ (ht i).2 g
  let v : ι → D := fun i => ⟨τ i, hD i⟩
  have hi : LinearIndependent ℂ v := LinearIndependent.of_comp D.subtype (independent hd τ ht)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    apply (Submodule.map_le_map_iff_of_injective D.injective_subtype _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    exact P.geometricAt_le_span hc
  refine ⟨Module.Basis.mk hi hspan, ?_, ?_⟩
  · intro i
    rw [Module.Basis.mk_apply]
    exact hτ i
  · intro B hB
    apply DFunLike.ext
    intro i
    rw [Module.Basis.mk_apply]
    exact Subtype.ext (((L i).existsUnique_represents (hL i)).unique (hB i) (hτ i))

end Langlands.Stabilization.Local.Weighted.Expansions
