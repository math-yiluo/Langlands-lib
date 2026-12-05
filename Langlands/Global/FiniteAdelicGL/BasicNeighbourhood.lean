import Langlands.Global.FiniteAdelicGL.RestrictedProduct

/-!
# Basic neighbourhoods in the finite adelic general linear group

Every open neighbourhood `W` of a point `g` of `GL_n(𝔸_{K,f})` contains a basic
neighbourhood: there are a finite set `S` of finite places and open neighbourhoods `U_v` of
the components `g_v` for `v ∈ S` such that every `y` with `y_v ∈ U_v` for `v ∈ S` and
`y_v ∈ GL_n(𝒪_v)` for `v ∉ S` lies in `W`, and `g_v ∈ GL_n(𝒪_v)` for `v ∉ S`
(`FiniteAdelicGL.exists_basic_nhds`). The proof reads
`W` in the restricted product `restrictedProductEquiv` and uses Mathlib's description of the
neighbourhoods of the restricted product near a point integral outside a cofinite set. See the
paired Markdown.
-/

noncomputable section

universe u

namespace Langlands.Global.FiniteAdelicGL

open scoped RestrictedProduct Topology
open Filter

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- **Basic neighbourhoods.** Every open neighbourhood of `g` contains the set of `y` with
`y_v ∈ U_v` at finitely many places `v ∈ S`, for open neighbourhoods `U_v` of `g_v`, and `y_v`
integral at the other places. -/
theorem exists_basic_nhds (W : Set (FiniteAdelicGL K n)) (hW : IsOpen W) (g : FiniteAdelicGL K n)
    (hg : g ∈ W) :
    ∃ (S : Finset (FinitePlace K)) (U : ∀ v : FinitePlace K, Set (FiniteLocalGL K n v)),
      (∀ v ∈ S, IsOpen (U v) ∧ localProjection K n v g ∈ U v) ∧
      (∀ v ∉ S, localProjection K n v g ∈ localIntegral K n v) ∧
      ∀ y : FiniteAdelicGL K n, (∀ v ∈ S, localProjection K n v y ∈ U v) →
        (∀ v ∉ S, localProjection K n v y ∈ localIntegral K n v) → y ∈ W := by
  classical
  let R : FinitePlace K → Type u := fun v => FiniteLocalGL K n v
  let A : ∀ v, Set (R v) := fun v => (localIntegral K n v : Set (FiniteLocalGL K n v))
  have hAopen : ∀ v, IsOpen (A v) := fun v => (localIntegral K n v).isOpen
  let e := restrictedProductEquiv K n
  let x : Πʳ v, [R v, A v] := e g
  let W' : Set (Πʳ v, [R v, A v]) := e.symm ⁻¹' W
  have hW' : W' ∈ 𝓝 x := by
    refine (hW.preimage e.symm.continuous).mem_nhds ?_
    change e.symm (e g) ∈ W
    rw [e.symm_apply_apply]
    exact hg
  let Sset : Set (FinitePlace K) := {v | x v ∈ A v}
  have hS : cofinite ≤ 𝓟 Sset := Filter.le_principal_iff.mpr x.2
  have hfin : Ssetᶜ.Finite := Filter.mem_cofinite.mp (hS (Filter.mem_principal_self Sset))
  let x' : Πʳ v, [R v, A v]_[𝓟 Sset] := ⟨x.1, Filter.eventually_principal.mpr fun v hv => hv⟩
  have hx' : RestrictedProduct.inclusion R A hS x' = x := rfl
  have h1 : RestrictedProduct.inclusion R A hS ⁻¹' W' ∈ 𝓝 x' := by
    have h := RestrictedProduct.nhds_eq_map_inclusion hAopen hS x'
    rw [hx'] at h
    rw [h] at hW'
    exact hW'
  rw [(RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A) (S := Sset)).isInducing.nhds_eq_comap
    x'] at h1
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp h1
  rw [nhds_pi] at ht
  obtain ⟨I, hI, t', ht', hIt⟩ := Filter.mem_pi.mp ht
  let U : ∀ v : FinitePlace K, Set (FiniteLocalGL K n v) := fun v =>
    if v ∈ Sset then interior (t' v) ∩ A v else interior (t' v)
  refine ⟨hI.toFinset ∪ hfin.toFinset, U, ?_, ?_, ?_⟩
  · intro v _
    have hint : localProjection K n v g ∈ interior (t' v) := mem_interior_iff_mem_nhds.mpr (ht' v)
    by_cases hv : v ∈ Sset
    · simp only [U, hv, ↓reduceIte]
      exact ⟨isOpen_interior.inter (hAopen v), hint, hv⟩
    · simp only [U, hv, ↓reduceIte]
      exact ⟨isOpen_interior, hint⟩
  · intro v hv
    have hv' : v ∉ hfin.toFinset := fun h => hv (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset, Set.mem_compl_iff, not_not] at hv'
    exact hv'
  · intro y hyS hyI
    have hmem : ∀ v ∈ Sset, e y v ∈ A v := by
      intro v hv
      change localProjection K n v y ∈ A v
      by_cases hvS : v ∈ hI.toFinset ∪ hfin.toFinset
      · have h := hyS v hvS
        simp only [U, hv, ↓reduceIte] at h
        exact h.2
      · exact hyI v hvS
    let y' : Πʳ v, [R v, A v]_[𝓟 Sset] :=
      ⟨(e y).1, Filter.eventually_principal.mpr hmem⟩
    have hy' : y' ∈ ((↑) : Πʳ v, [R v, A v]_[𝓟 Sset] → Π v, R v) ⁻¹' t := by
      apply hIt
      intro v hv
      have hvS : v ∈ hI.toFinset ∪ hfin.toFinset :=
        Finset.mem_union_left _ (hI.mem_toFinset.mpr hv)
      have h := hyS v hvS
      have h2 : localProjection K n v y ∈ interior (t' v) := by
        by_cases hvs : v ∈ Sset
        · simp only [U, hvs, ↓reduceIte] at h
          exact h.1
        · simp only [U, hvs, ↓reduceIte] at h
          exact h
      exact interior_subset h2
    have h3 := hts hy'
    change e.symm (RestrictedProduct.inclusion R A hS y') ∈ W at h3
    have h4 : RestrictedProduct.inclusion R A hS y' = e y := rfl
    rw [h4, e.symm_apply_apply] at h3
    exact h3

end Langlands.Global.FiniteAdelicGL
