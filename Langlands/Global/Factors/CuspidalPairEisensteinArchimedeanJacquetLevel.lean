import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetCompact
import Langlands.Global.FiniteAdelicGL.CompactProductLevels
import Langlands.Global.FiniteAdelicGL.CompactProduct
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells
import Langlands.Global.RankinSelberg.UnfoldingWeylCompact

/-! # Finite levels for the open-cell cutoff

Open subgroups of `GL_n(𝔸_f)` that contain `GL_n(𝒪_v)` outside a finite set `S` contain an
explicit level given by local conditions at the places of `S`, and there is a level `J` of
`GL_(r+t+2)(𝔸_f)`, full outside `S`, such that the Levi parts of the parabolic elements of
`w J w⁻¹` lie in two prescribed such subgroups. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open scoped Classical Topology

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField FiniteAdelicGL AdelicBlockParabolic

variable {F : Type u} [Field F] [NumberField F]

/-- An open subgroup of `GL_n(𝔸_f)` containing `GL_n(𝒪_v)` at every finite place `v ∉ S`
contains every integral matrix whose components at the places of `S` lie in suitable open
local subgroups. -/
theorem exists_local_le_of_spherical (n : ℕ) (U : OpenSubgroup (FiniteAdelicGL F n))
    (S : Finset (FinitePlace F))
    (hU : ∀ v ∉ S, ∀ k ∈ localIntegral F n v, localInclusion F n v k ∈ U) :
    ∃ L : ∀ v : FinitePlace F, OpenSubgroup (localIntegral F n v),
      ∀ g (hg : g ∈ standardIntegral F n),
        (∀ v ∈ S, (⟨localProjection F n v g,
          (mem_standardIntegral_iff_local F n g).mp hg v⟩ : localIntegral F n v) ∈ L v) →
        g ∈ U := by
  obtain ⟨S', L, hL, hLU⟩ := exists_productLevel_le F n U
  refine ⟨L, ?_⟩
  -- induction on the places of `S' \ S` where the local condition is not imposed
  have key : ∀ s : Finset (FinitePlace F), Disjoint s S → ∀ g (hg : g ∈ standardIntegral F n),
      (∀ v, v ∉ s → (⟨localProjection F n v g,
        (mem_standardIntegral_iff_local F n g).mp hg v⟩ : localIntegral F n v) ∈ L v) →
      g ∈ U := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ g hg h
      have hx := hLU (standardIntegralProductEquiv F n ⟨g, hg⟩) fun v => by
        have := h v (Finset.notMem_empty v)
        convert this using 1
        exact Subtype.ext rfl
      rwa [ContinuousMulEquiv.symm_apply_apply] at hx
    | insert a s ha ih =>
      intro hdisj g hg h
      have haS : a ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
      have hdisj' : Disjoint s S :=
        Finset.disjoint_of_subset_left (Finset.subset_insert a s) hdisj
      let ga := localProjection F n a g
      have hga : ga ∈ localIntegral F n a := (mem_standardIntegral_iff_local F n g).mp hg a
      let h' := localInclusion F n a ga⁻¹ * g
      have hh' : h' ∈ standardIntegral F n :=
        (standardIntegral F n).mul_mem ((localInclusion_mem_standardIntegral F n a _).mpr
          ((localIntegral F n a).inv_mem hga)) hg
      have hproj : ∀ v, localProjection F n v h' =
          if v = a then 1 else localProjection F n v g := by
        intro v
        simp only [h', map_mul]
        split_ifs with hv
        · subst hv
          rw [localProjection_localInclusion]
          exact inv_mul_cancel _
        · rw [localProjection_localInclusion_of_ne F n a v hv, one_mul]
      have hU' : h' ∈ U := by
        refine ih hdisj' h' hh' fun v hv => ?_
        by_cases hva : v = a
        · subst hva
          have : (⟨localProjection F n v h', (mem_standardIntegral_iff_local F n h').mp hh' v⟩ :
              localIntegral F n v) = 1 := by
            apply Subtype.ext
            change localProjection F n v h' = 1
            simp only [hproj, ite_true]
          rw [this]
          exact (L v).one_mem
        · have hv' : v ∉ insert a s := by simp [hva, hv]
          have := h v hv'
          convert this using 2
          rw [hproj, ite_eq_right_iff.mpr (fun h => absurd h hva)]
      have hg' : g = localInclusion F n a ga * h' := by
        simp only [h', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      rw [hg']
      exact U.mul_mem (hU a haS ga hga) hU'
  intro g hg h
  refine key (S' \ S) Finset.sdiff_disjoint g hg fun v hv => ?_
  by_cases hvS : v ∈ S
  · exact h v hvS
  · have hvS' : v ∉ S' := fun h' => hv (Finset.mem_sdiff.mpr ⟨h', hvS⟩)
    rw [hL v hvS']
    exact Subgroup.mem_top _

variable {r t : ℕ}

variable (F r t) in
/-- The finite component of Shahidi's block Weyl representative `w`. -/
def cutoffWeyl : FiniteAdelicGL F (r + t + 2) := AdelicGL.finite F (r + t + 2) (openCellWeyl F r t)

theorem openCellWeyl_mem_standardCompact :
    openCellWeyl F r t ∈ PrimitiveAdelicHeight.standardCompact F (r + t + 2) := by
  rw [openCellWeyl_eq_permutation]
  exact RankinSelbergGlobal.permutation_mem_standardCompact F (r + t + 2) _

theorem cutoffWeyl_mem : cutoffWeyl F r t ∈ standardIntegral F (r + t + 2) :=
  ((PrimitiveAdelicHeight.mem_standardCompact_iff F (r + t + 2) _).mp
    openCellWeyl_mem_standardCompact).2

/-- The image in `GL_n(F_v)` of an open subgroup of `GL_n(𝒪_v)`. -/
def localImage {n : ℕ} {v : FinitePlace F} (L : OpenSubgroup (localIntegral F n v)) :
    Subgroup (FiniteLocalGL F n v) :=
  L.toSubgroup.map (localIntegral F n v).toSubgroup.subtype

theorem isOpen_localImage {n : ℕ} {v : FinitePlace F} (L : OpenSubgroup (localIntegral F n v)) :
    IsOpen (localImage L : Set (FiniteLocalGL F n v)) := by
  change IsOpen (Subtype.val '' (L : Set (localIntegral F n v)))
  exact (localIntegral F n v).isOpen.isOpenMap_subtype_val _ L.isOpen

/-- A level of `GL_(r+t+2)(𝔸_f)`, full outside `S`, whose `w`-conjugates meet the parabolic in
elements with Levi blocks in two prescribed subgroups that contain `GL(𝒪_v)` outside `S`. -/
theorem exists_cutoffLevel (S : Finset (FinitePlace F))
    (U₁ : OpenSubgroup (FiniteAdelicGL F (r + 1))) (U₂ : OpenSubgroup (FiniteAdelicGL F (t + 1)))
    (hU₁ : ∀ v ∉ S, ∀ k ∈ localIntegral F (r + 1) v, localInclusion F (r + 1) v k ∈ U₁)
    (hU₂ : ∀ v ∉ S, ∀ k ∈ localIntegral F (t + 1) v, localInclusion F (t + 1) v k ∈ U₂) :
    ∃ J : OpenSubgroup (FiniteAdelicGL F (r + t + 2)),
      (J : Subgroup (FiniteAdelicGL F (r + t + 2))) ≤ (standardIntegral F (r + t + 2)).toSubgroup ∧
      (∀ v ∉ S, ∀ k ∈ localIntegral F (r + t + 2) v, localInclusion F (r + t + 2) v k ∈ J) ∧
      ∀ c : Finite F (blockShape r t),
        (cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t ∈ J →
          (blockShape r t).leviProjection (FiniteAdeles F) c (0 : Fin 2) ∈ U₁ ∧
            (blockShape r t).leviProjection (FiniteAdeles F) c (1 : Fin 2) ∈ U₂ := by
  obtain ⟨L₁, hL₁⟩ := exists_local_le_of_spherical (r + 1) U₁ S hU₁
  obtain ⟨L₂, hL₂⟩ := exists_local_le_of_spherical (t + 1) U₂ S hU₂
  -- the local open set of parabolic elements with Levi blocks in the local subgroups
  have hloc : ∀ v : FinitePlace F, ∃ Λ : OpenSubgroup (localIntegral F (r + t + 2) v),
      ∀ g ∈ Λ, ∀ hP : localProjection F (r + t + 2) v (cutoffWeyl F r t) * g.val *
          (localProjection F (r + t + 2) v (cutoffWeyl F r t))⁻¹ ∈ (blockShape r t).parabolic (FiniteCompletion F v),
        (blockShape r t).leviProjection (FiniteCompletion F v) ⟨_, hP⟩ (0 : Fin 2) ∈ localImage (L₁ v) ∧
          (blockShape r t).leviProjection (FiniteCompletion F v) ⟨_, hP⟩ (1 : Fin 2) ∈ localImage (L₂ v) := by
    intro v
    let W := localProjection F (r + t + 2) v (cutoffWeyl F r t)
    let f₁ : (blockShape r t).parabolic (FiniteCompletion F v) → FiniteLocalGL F (r + 1) v :=
      fun p => (blockShape r t).leviProjection (FiniteCompletion F v) p (0 : Fin 2)
    let f₂ : (blockShape r t).parabolic (FiniteCompletion F v) → FiniteLocalGL F (t + 1) v :=
      fun p => (blockShape r t).leviProjection (FiniteCompletion F v) p (1 : Fin 2)
    have hf₁ : Continuous f₁ := (continuous_apply (0 : Fin 2)).comp
      ((blockShape r t).leviProjectionContinuous (FiniteCompletion F v)).continuous
    have hf₂ : Continuous f₂ := (continuous_apply (1 : Fin 2)).comp
      ((blockShape r t).leviProjectionContinuous (FiniteCompletion F v)).continuous
    let A : Set ((blockShape r t).parabolic (FiniteCompletion F v)) :=
      f₁ ⁻¹' (localImage (L₁ v) : Set (FiniteLocalGL F (r + 1) v)) ∩
        f₂ ⁻¹' (localImage (L₂ v) : Set (FiniteLocalGL F (t + 1) v))
    have hA : IsOpen A :=
      ((isOpen_localImage (L₁ v)).preimage hf₁).inter ((isOpen_localImage (L₂ v)).preimage hf₂)
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp hA
    have h1A : (1 : (blockShape r t).parabolic (FiniteCompletion F v)) ∈ A := by
      refine ⟨?_, ?_⟩
      · change (blockShape r t).leviProjection (FiniteCompletion F v) 1 (0 : Fin 2) ∈ localImage (L₁ v)
        rw [map_one]
        exact (localImage (L₁ v)).one_mem
      · change (blockShape r t).leviProjection (FiniteCompletion F v) 1 (1 : Fin 2) ∈ localImage (L₂ v)
        rw [map_one]
        exact (localImage (L₂ v)).one_mem
    have h1O : (1 : FiniteLocalGL F (r + t + 2) v) ∈ O := by
      have : (1 : (blockShape r t).parabolic (FiniteCompletion F v)) ∈ Subtype.val ⁻¹' O := hOA ▸ h1A
      exact this
    let V : Set (localIntegral F (r + t + 2) v) := {g | W * g.val * W⁻¹ ∈ O}
    have hV : V ∈ 𝓝 (1 : localIntegral F (r + t + 2) v) := by
      apply (hO.preimage _).mem_nhds
      · change W * 1 * W⁻¹ ∈ O
        rw [mul_one, mul_inv_cancel]
        exact h1O
      · exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    obtain ⟨Λ, hΛ⟩ := localIntegral_openSubgroup_basis F (r + t + 2) v hV
    refine ⟨Λ, fun g hg hP => ?_⟩
    have hgO : W * g.val * W⁻¹ ∈ O := hΛ hg
    have hmem : (⟨_, hP⟩ : (blockShape r t).parabolic (FiniteCompletion F v)) ∈ A := by
      rw [← hOA]
      exact hgO
    exact hmem
  choose Λ hΛ using hloc
  -- the global level
  let J₀ : Subgroup (FiniteAdelicGL F (r + t + 2)) :=
    { carrier := {g | g ∈ standardIntegral F (r + t + 2) ∧
        ∀ v ∈ S, localProjection F (r + t + 2) v g ∈ localImage (Λ v)}
      mul_mem' := fun ha hb => ⟨(standardIntegral F _).mul_mem ha.1 hb.1, fun v hv => by
        rw [map_mul]
        exact (localImage (Λ v)).mul_mem (ha.2 v hv) (hb.2 v hv)⟩
      one_mem' := ⟨(standardIntegral F _).one_mem, fun v _ => by
        rw [map_one]
        exact (localImage (Λ v)).one_mem⟩
      inv_mem' := fun ha => ⟨(standardIntegral F _).inv_mem ha.1, fun v hv => by
        rw [map_inv]
        exact (localImage (Λ v)).inv_mem (ha.2 v hv)⟩ }
  have hJ₀ : IsOpen (J₀ : Set (FiniteAdelicGL F (r + t + 2))) := by
    have h : (J₀ : Set (FiniteAdelicGL F (r + t + 2))) =
        (standardIntegral F (r + t + 2) : Set (FiniteAdelicGL F (r + t + 2))) ∩
          ⋂ v ∈ S, (localProjection F (r + t + 2) v) ⁻¹' (localImage (Λ v) : Set _) := by
      ext g
      simp [J₀]
    rw [h]
    exact (standardIntegral F _).isOpen.inter (isOpen_biInter_finset fun v _ =>
      (isOpen_localImage (Λ v)).preimage (localProjection F (r + t + 2) v).continuous)
  refine ⟨⟨J₀, hJ₀⟩, fun g hg => hg.1, fun v hv k hk => ⟨(localInclusion_mem_standardIntegral F _ v k).mpr hk,
    fun u hu => ?_⟩, fun c hc => ?_⟩
  · have huv : u ≠ v := fun h => hv (h ▸ hu)
    rw [localProjection_localInclusion_of_ne F _ v u huv]
    exact (localImage (Λ u)).one_mem
  · obtain ⟨hcI, hcS⟩ := hc
    have hcint : c.val ∈ standardIntegral F (r + t + 2) := by
      have hc' : c.val = cutoffWeyl F r t * ((cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t) *
          (cutoffWeyl F r t)⁻¹ := by group
      rw [hc']
      exact (standardIntegral F _).mul_mem ((standardIntegral F _).mul_mem cutoffWeyl_mem hcI)
        ((standardIntegral F _).inv_mem cutoffWeyl_mem)
    have hblock : ∀ v ∈ S,
        (blockShape r t).leviProjection (FiniteCompletion F v) (FiniteAdelicGL.localParabolicProjection F (blockShape r t) v c) (0 : Fin 2) ∈
            localImage (L₁ v) ∧
          (blockShape r t).leviProjection (FiniteCompletion F v) (FiniteAdelicGL.localParabolicProjection F (blockShape r t) v c) (1 : Fin 2) ∈
            localImage (L₂ v) := by
      intro v hv
      obtain ⟨g', hg', hg'v⟩ := hcS v hv
      have hWc : localProjection F (r + t + 2) v (cutoffWeyl F r t) * g'.val *
          (localProjection F (r + t + 2) v (cutoffWeyl F r t))⁻¹ =
            localProjection F (r + t + 2) v c.val := by
        rw [show g'.val = localProjection F (r + t + 2) v
            ((cutoffWeyl F r t)⁻¹ * c.val * cutoffWeyl F r t) from hg'v]
        simp only [map_mul, map_inv]
        group
      have hP : localProjection F (r + t + 2) v (cutoffWeyl F r t) * g'.val *
          (localProjection F (r + t + 2) v (cutoffWeyl F r t))⁻¹ ∈ (blockShape r t).parabolic (FiniteCompletion F v) := by
        rw [hWc]
        exact (FiniteAdelicGL.localParabolicProjection F (blockShape r t) v c).property
      have h := hΛ v g' hg' hP
      have he : (⟨_, hP⟩ : (blockShape r t).parabolic (FiniteCompletion F v)) =
          FiniteAdelicGL.localParabolicProjection F (blockShape r t) v c := Subtype.ext hWc
      rw [he] at h
      exact h
    constructor
    · have hint := leviProjection_mem_standardIntegral (blockShape r t) F c hcint (0 : Fin 2)
      refine hL₁ _ hint fun v hv => ?_
      obtain ⟨x, hx, hxv⟩ := (hblock v hv).1
      have : (⟨localProjection F (r + 1) v ((blockShape r t).leviProjection (FiniteAdeles F) c (0 : Fin 2)),
          (mem_standardIntegral_iff_local F (r + 1) _).mp hint v⟩ : localIntegral F (r + 1) v) = x := by
        apply Subtype.ext
        change localProjection F (r + 1) v ((blockShape r t).leviProjection (FiniteAdeles F) c (0 : Fin 2)) = x.val
        rw [show x.val = _ from hxv]
        exact FiniteAdelicGL.localProjection_leviProjection F (blockShape r t) v c (0 : Fin 2)
      rw [this]
      exact hx
    · have hint := leviProjection_mem_standardIntegral (blockShape r t) F c hcint (1 : Fin 2)
      refine hL₂ _ hint fun v hv => ?_
      obtain ⟨x, hx, hxv⟩ := (hblock v hv).2
      have : (⟨localProjection F (t + 1) v ((blockShape r t).leviProjection (FiniteAdeles F) c (1 : Fin 2)),
          (mem_standardIntegral_iff_local F (t + 1) _).mp hint v⟩ : localIntegral F (t + 1) v) = x := by
        apply Subtype.ext
        change localProjection F (t + 1) v ((blockShape r t).leviProjection (FiniteAdeles F) c (1 : Fin 2)) = x.val
        rw [show x.val = _ from hxv]
        exact FiniteAdelicGL.localProjection_leviProjection F (blockShape r t) v c (1 : Fin 2)
      rw [this]
      exact hx

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
