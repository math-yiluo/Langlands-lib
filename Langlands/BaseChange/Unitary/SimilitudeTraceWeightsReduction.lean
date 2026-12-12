import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation
import Langlands.BaseChange.Unitary.SimilitudeRegularLevel
import Langlands.BaseChange.TwistedCharacter.Filtration
import Langlands.LocalFactor.BrauerKernel.Trace
import Langlands.Representation.Filtration.SelectedWeights
import Langlands.Representation.Filtration.ZeroFactorDeletionProof
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Classification.SupercuspidalInfiniteDimensional
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors

/-! # Reduction of the elementary trace weights to the Jacquet filtration -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Shimura (CompactOpenLevel)

universe u

namespace Langlands.ObjectRepFiltration

open CategoryTheory

variable {G : Type*} [Group G] {R : Rep.{u} ℂ G} {n : ℕ}
  (s : ObjectRepFiltration R n) (A : Module.End ℂ R)
  (hA : ∀ (i : Fin (n + 1)) (v : R), v ∈ s.subrepresentation i →
    A v ∈ s.subrepresentation i)

/-- One step of trace additivity along a filtration preserved by an operator. -/
theorem trace_stepEndomorphism_succ [FiniteDimensional ℂ R] (i : Fin n) :
    LinearMap.trace ℂ _ (s.stepEndomorphism A hA i.succ) =
      LinearMap.trace ℂ _ (s.stepEndomorphism A hA i.castSucc) +
        LinearMap.trace ℂ _ (s.gradedEndomorphism A hA i) := by
  let U := (s.subrepresentation i.succ).toSubmodule
  let L := (s.subrepresentation i.castSucc).toSubmodule
  have hLU : L ≤ U := s.monotone_subrepresentation (Fin.castSucc_le_succ i)
  let W : Submodule ℂ U := L.comap U.subtype
  have he : W ≤ W.comap (s.stepEndomorphism A hA i.succ) := fun v hv => hA i.castSucc v hv
  rw [LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ W _ he]
  have h1 : LinearMap.trace ℂ W ((s.stepEndomorphism A hA i.succ).restrict he) =
      LinearMap.trace ℂ L (s.stepEndomorphism A hA i.castSucc) := by
    let φ : W ≃ₗ[ℂ] L := Submodule.comapSubtypeEquivOfLe hLU
    rw [← LinearMap.trace_conj' _ φ]
    congr 1
  have h2 : LinearMap.trace ℂ _ (s.gradedEndomorphism A hA i) =
      LinearMap.trace ℂ (U ⧸ W) (W.mapQ W (s.stepEndomorphism A hA i.succ) he) := rfl
  rw [h1, h2]

/-- Trace additivity along a filtration preserved by an operator: the trace is the sum of
the traces on the graded pieces. -/
theorem trace_eq_sum_gradedEndomorphism [FiniteDimensional ℂ R] :
    LinearMap.trace ℂ R A = ∑ i, LinearMap.trace ℂ _ (s.gradedEndomorphism A hA i) := by
  let stepTrace (i : Fin (n + 1)) := LinearMap.trace ℂ _ (s.stepEndomorphism A hA i)
  have hZero : stepTrace 0 = 0 := by
    have hOp : s.stepEndomorphism A hA 0 = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      have hBot : s.subrepresentation 0 ≤ ⊥ := le_of_eq s.subrepresentation_zero
      have hv : (v : R) = 0 := (Submodule.mem_bot ℂ).mp (hBot v.property)
      change A (v : R) = 0
      rw [hv, map_zero]
    change LinearMap.trace ℂ _ (s.stepEndomorphism A hA 0) = 0
    rw [hOp, map_zero]
  have hTop : stepTrace (Fin.last n) = LinearMap.trace ℂ R A := by
    let e : (s.subrepresentation (Fin.last n)).toSubmodule ≃ₗ[ℂ] R :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, by rw [s.subrepresentation_last]; trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change LinearMap.trace ℂ _ (s.stepEndomorphism A hA (Fin.last n)) = _
    rw [← LinearMap.trace_conj' _ e]
    congr 1
  have hSum (j : ℕ) (hj : j ≤ n) :
      stepTrace ⟨j, Nat.lt_succ_of_le hj⟩ =
        ∑ i : Fin j, LinearMap.trace ℂ _
          (s.gradedEndomorphism A hA ⟨i, lt_of_lt_of_le i.isLt hj⟩) := by
    induction j with
    | zero =>
      have hIndex : (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      rw [hIndex, Finset.univ_eq_empty, Finset.sum_empty]
      exact hZero
    | succ j ih =>
      have hjn : j < n := hj
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih hjn.le]
      exact s.trace_stepEndomorphism_succ A hA ⟨j, hjn⟩
  exact hTop.symm.trans (hSum n le_rfl)

omit A hA in
/-- A representation filtered with finite-dimensional graded pieces is finite-dimensional. -/
theorem finiteDimensional_of_graded
    (h : ∀ i, FiniteDimensional ℂ (s.gradedRepresentation i)) : FiniteDimensional ℂ R := by
  have hStep (j : ℕ) (hj : j ≤ n) :
      FiniteDimensional ℂ (s.subrepresentation ⟨j, Nat.lt_succ_of_le hj⟩).toSubmodule := by
    induction j with
    | zero =>
      have hIndex : (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      rw [hIndex, s.subrepresentation_zero]
      change FiniteDimensional ℂ (⊥ : Submodule ℂ R)
      infer_instance
    | succ j ih =>
      have hjn : j < n := hj
      let i : Fin n := ⟨j, hjn⟩
      have := ih hjn.le
      let U := (s.subrepresentation i.succ).toSubmodule
      let L := (s.subrepresentation i.castSucc).toSubmodule
      have hLU : L ≤ U := s.monotone_subrepresentation (Fin.castSucc_le_succ i)
      let W : Submodule ℂ U := L.comap U.subtype
      have hL : FiniteDimensional ℂ L := this
      have hW : FiniteDimensional ℂ W :=
        LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hLU).symm
      have hQ : FiniteDimensional ℂ (U ⧸ W) := h i
      exact @Module.Finite.of_submodule_quotient _ _ _ _ _ W hW hQ
  have hTop := hStep n le_rfl
  have hIndex : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hIndex, s.subrepresentation_last] at hTop
  exact LinearEquiv.finiteDimensional (LinearEquiv.ofTop ⊤ rfl)

omit A hA in
/-- Group elements preserve every step of a filtration. -/
theorem apply_mem_subrepresentation (g : G) (i : Fin (n + 1)) (v : R)
    (hv : v ∈ s.subrepresentation i) : R.ρ g v ∈ s.subrepresentation i :=
  (s.subrepresentation i).apply_mem_toSubmodule g hv

omit A hA in
/-- On a graded piece equivalent to a character, a group element has trace its value. -/
theorem trace_gradedEndomorphism_of_equiv (i : Fin n) (ψ : G →* ℂˣ)
    (e : (s.gradedRepresentation i).ρ.Equiv (Langlands.characterRepresentation ψ)) (g : G) :
    LinearMap.trace ℂ _ (s.gradedEndomorphism (R.ρ g) (fun j v hv =>
      s.apply_mem_subrepresentation g j v hv) i) = (ψ g : ℂ) := by
  have hg : s.gradedEndomorphism (R.ρ g) (fun j v hv =>
      s.apply_mem_subrepresentation g j v hv) i = (s.gradedRepresentation i).ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := s.gradedProjection_surjective i x
    rw [gradedEndomorphism_projection]
    exact (LinearMap.congr_fun ((s.gradedProjection i).hom.isIntertwining' g) v).symm
  rw [hg, ← LinearMap.trace_conj' _ e.toLinearEquiv]
  have hconj : e.toLinearEquiv.conj ((s.gradedRepresentation i).ρ g) =
      (ψ g : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    rw [LinearEquiv.conj_apply_apply]
    have h := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm z)
    change e.toLinearEquiv _ = _ at h
    rw [h]
    change (Langlands.characterRepresentation ψ g) (e.toLinearEquiv (e.toLinearEquiv.symm z)) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Langlands.characterRepresentation, Langlands.twist]
  rw [hconj, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul,
    mul_one]

omit A hA in
/-- A filtration with character graded pieces gives a finite-dimensional representation, and
the trace of a group element is the sum of the character values. -/
theorem trace_eq_sum_character (ψ : Fin n → G →* ℂˣ)
    (e : ∀ i, (s.gradedRepresentation i).ρ.Equiv (Langlands.characterRepresentation (ψ i)))
    (g : G) :
    FiniteDimensional ℂ R ∧ LinearMap.trace ℂ R (R.ρ g) = ∑ i, (ψ i g : ℂ) := by
  have hfin : FiniteDimensional ℂ R := s.finiteDimensional_of_graded fun i =>
    LinearEquiv.finiteDimensional (e i).toLinearEquiv.symm
  refine ⟨hfin, ?_⟩
  rw [s.trace_eq_sum_gradedEndomorphism (R.ρ g) (fun j v hv =>
    s.apply_mem_subrepresentation g j v hv)]
  exact Finset.sum_congr rfl fun i _ => s.trace_gradedEndomorphism_of_equiv i (ψ i) (e i) g

omit A hA in
/-- If a group element acts trivially on every graded piece, then it acts unipotently. -/
theorem pow_sub_one_eq_zero_of_graded (g : G)
    (hg : ∀ i (x : s.gradedRepresentation i), (s.gradedRepresentation i).ρ g x = x) :
    (R.ρ g - 1) ^ n = 0 := by
  have hStep (j : ℕ) (hj : j ≤ n) (v : R)
      (hv : v ∈ s.subrepresentation ⟨j, Nat.lt_succ_of_le hj⟩) :
      ((R.ρ g - 1) ^ j) v = 0 := by
    induction j generalizing v with
    | zero =>
      have hIndex : (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      rw [hIndex, s.subrepresentation_zero] at hv
      have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp hv
      rw [hv0, map_zero]
    | succ j ih =>
      have hjn : j < n := hj
      let i : Fin n := ⟨j, hjn⟩
      let w : (s.subrepresentation i.succ).toSubmodule := ⟨v, hv⟩
      have hmem : R.ρ g v - v ∈ s.subrepresentation i.succ :=
        (s.subrepresentation i.succ).toSubmodule.sub_mem
          (s.apply_mem_subrepresentation g i.succ v hv) hv
      let w' : (s.subrepresentation i.succ).toSubmodule := ⟨R.ρ g v - v, hmem⟩
      have hw : (s.gradedProjection i).hom w' = 0 := by
        have h1 : w' = (s.subrepresentation i.succ).toRepresentation g w - w := rfl
        have h2 : (s.gradedProjection i).hom
            ((s.subrepresentation i.succ).toRepresentation g w) =
              (s.gradedRepresentation i).ρ g ((s.gradedProjection i).hom w) :=
          LinearMap.congr_fun ((s.gradedProjection i).hom.isIntertwining' g) w
        rw [h1, map_sub, h2, hg, sub_self]
      have hlow : R.ρ g v - v ∈ s.subrepresentation i.castSucc :=
        (s.gradedProjection_eq_zero_iff i w').mp hw
      rw [pow_succ, Module.End.mul_apply]
      exact ih hjn.le (R.ρ g v - v) hlow
  apply LinearMap.ext
  intro v
  have hv : v ∈ s.subrepresentation ⟨n, Nat.lt_succ_of_le le_rfl⟩ := by
    have hIndex : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hIndex, s.subrepresentation_last]
    trivial
  exact hStep n le_rfl v hv

end Langlands.ObjectRepFiltration

namespace Langlands

/-- Over the complex numbers, a unipotent endomorphism of finite order is the identity. -/
theorem eq_one_of_pow_eq_one_of_isNilpotent_sub_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (N : ℕ) (hN : N ≠ 0) (hpow : f ^ N = 1)
    (hnil : IsNilpotent (f - 1)) : f = 1 := by
  have hss : f.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ N - 1)
      (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hN)).squarefree
      (by simp [hpow])
  have hss' : (f - algebraMap ℂ (Module.End ℂ V) 1).IsSemisimple :=
    Module.End.isSemisimple_sub_algebraMap_iff.mpr hss
  have h := Module.End.eq_zero_of_isNilpotent_isSemisimple (by simpa using hnil) hss'
  rw [map_one, sub_eq_zero] at h
  exact h

/-- On a finite-dimensional smooth representation, every element of a compact subgroup acts
with finite order. -/
theorem exists_pow_eq_one_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (C : Subgroup H) (hC : IsCompact (C : Set H))
    {k : H} (hk : k ∈ C) : ∃ N : ℕ, N ≠ 0 ∧ ρ k ^ N = 1 := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_trivial_of_finiteDimensional ρ hρ
  let D : Subgroup C := U.toSubgroup.comap C.subtype
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hDo : IsOpen (D : Set C) := U.isOpen.preimage continuous_subtype_val
  have : Finite (C ⧸ D) := Subgroup.quotient_finite_of_isOpen D hDo
  have : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨D.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  have hmem : (⟨k, hk⟩ : C) ^ D.normalCore.index ∈ D :=
    D.normalCore_le (D.normalCore.pow_index_mem _)
  rw [← map_pow]
  exact hU _ hmem

end Langlands

namespace Langlands.BaseChange.Unitary.PrincipalSeries

variable {G : Type u} [Group G] [TopologicalSpace G] (B : BorelData G)

/-- For a commutative torus, the elementary support of a Borel datum is the saturation used
by the general elementary trace formula. -/
theorem elementarySupport_eq_baseChange
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) (σ : MulAut G)
    (t : B.borel.M) :
    elementarySupport B σ t = BaseChange.elementarySupport B.level B.borel.M t σ := by
  ext x
  constructor
  · rintro ⟨k, m, rfl⟩
    refine ⟨k, k.property, m.val, ⟨m.property, m.val.property⟩, ?_⟩
    rw [mul_assoc (k.val⁻¹) (t : G), hcomm _ t.property _ m.val.property, ← mul_assoc]
  · rintro ⟨k, hk, m, ⟨hmK, hmM⟩, rfl⟩
    refine ⟨⟨k, hk⟩, ⟨⟨m, hmM⟩, hmK⟩, ?_⟩
    change k⁻¹ * (t : G) * m * σ k = k⁻¹ * m * t * σ k
    rw [mul_assoc (k⁻¹) (t : G), hcomm _ t.property _ hmM, ← mul_assoc]

variable [T2Space G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- With the Haar measure of volume one on the level, Labesse's elementary test of a Borel
datum is the elementary test of the general trace formula. -/
theorem elementaryTest_eq_baseChange
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) {t : B.borel.M}
    (h : IsElementarySupport B 1 t)
    (hopen : IsOpen (BaseChange.elementarySupport B.level B.borel.M t 1)) :
    elementaryTest B h = BaseChange.elementaryTest B.level B.borel.M t 1 B.levelHaar
      B.borel.closed_M continuous_id hopen := by
  ext x
  rw [elementaryTest_apply]
  change _ = ((B.levelHaar (B.level.subgroup : Set G)).toReal : ℂ)⁻¹ *
    (BaseChange.elementarySupport B.level B.borel.M t 1).indicator (fun _ => (1 : ℂ)) x
  rw [levelHaar_level, ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul,
    elementarySupport_eq_baseChange B hcomm]

end Langlands.BaseChange.Unitary.PrincipalSeries

namespace Langlands

section CharacterFactors

open CategoryTheory

variable {G : Type*} [Group G]

/-- An intertwiner commutes with the group actions, applied to a vector. -/
theorem intertwiningMap_apply_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (g : G) (v : V) : f (ρ g v) = σ g (f v) :=
  LinearMap.congr_fun (f.isIntertwining' g) v

/-- The preimage of a subrepresentation under an intertwiner. -/
def subrepresentationComap {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (S : Subrepresentation σ) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.comap f.toLinearMap
  apply_mem_toSubmodule g v hv := by
    change f (ρ g v) ∈ S.toSubmodule
    rw [intertwiningMap_apply_apply]
    exact S.apply_mem_toSubmodule g hv

/-- The image of a subrepresentation under an intertwiner. -/
def subrepresentationMap {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ) : Subrepresentation σ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g w hw := by
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨ρ g v, S.apply_mem_toSubmodule g hv, intertwiningMap_apply_apply f g v⟩

/-- A filtration with one-dimensional graded pieces given by the characters `ψ i`, the
indices running once through `S`. -/
def HasCharacterFactors {ι : Type*} (R : Rep.{u} ℂ G) (ψ : ι → G →* ℂˣ) (S : Set ι) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ S) (s : ObjectRepFiltration R m),
    ∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv
      (Langlands.characterRepresentation (ψ (e j).val)))

namespace HasCharacterFactors

variable {ι : Type*} {R : Rep.{u} ℂ G} {ψ : ι → G →* ℂˣ}

/-- Deleting zero graded pieces keeps the character labels of the remaining ones. -/
theorem of_filtration {m : ℕ} (s : ObjectRepFiltration R m) (lab : Fin m → ι)
    (hlab : Function.Injective lab)
    (hs : ∀ j, Nontrivial (s.gradedRepresentation j) →
      Nonempty ((s.gradedRepresentation j).ρ.Equiv
        (Langlands.characterRepresentation (ψ (lab j))))) :
    ∃ S ⊆ Set.range lab, HasCharacterFactors R ψ S := by
  obtain ⟨r, e, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem ℂ G R m s
    (fun j => Nontrivial (s.gradedRepresentation j))
    (fun j hj => not_nontrivial_iff_subsingleton.mp hj)
  let g : {j // Nontrivial (s.gradedRepresentation j)} → ι := fun j => lab j.val
  have hg : Function.Injective g := fun a b h => Subtype.ext (hlab h)
  refine ⟨Set.range g, ?_, r, e.trans (Equiv.ofInjective g hg), t, fun k => ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.val, rfl⟩
  · obtain ⟨E₁⟩ := ht k
    obtain ⟨E₂⟩ := hs (e k).val (e k).property
    exact ⟨E₁.trans E₂⟩

/-- Character factors pass to representations embedded in the filtered one. -/
theorem of_injective {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {S : Set ι} (h : HasCharacterFactors R ψ S) (f : ρ.IntertwiningMap R.ρ)
    (hf : Function.Injective f) : ∃ S' ⊆ S, HasCharacterFactors (Rep.of ρ) ψ S' := by
  obtain ⟨m, e, s, he⟩ := h
  let s' : ObjectRepFiltration (Rep.of ρ) m := ObjectRepFiltration.ofSubrepresentations
    (fun j => subrepresentationComap f (s.subrepresentation j))
    (fun a b hab v hv => s.monotone_subrepresentation hab hv)
    (by
      apply Subrepresentation.toSubmodule_injective
      ext v
      change f v ∈ (s.subrepresentation 0).toSubmodule ↔ v ∈ (⊥ : Submodule ℂ V)
      rw [s.subrepresentation_zero, Submodule.mem_bot]
      change f v ∈ (⊥ : Submodule ℂ R) ↔ _
      rw [Submodule.mem_bot]
      exact ⟨fun h => hf (h.trans (map_zero f).symm), fun h => h ▸ map_zero f⟩)
    (by
      apply Subrepresentation.toSubmodule_injective
      ext v
      change f v ∈ (s.subrepresentation (Fin.last m)).toSubmodule ↔ v ∈ (⊤ : Submodule ℂ V)
      rw [s.subrepresentation_last]
      exact ⟨fun _ => trivial, fun _ => trivial⟩)
  have hs' : ∀ j, Nontrivial (s'.gradedRepresentation j) →
      Nonempty ((s'.gradedRepresentation j).ρ.Equiv
        (Langlands.characterRepresentation (ψ ((fun j => (e j).val) j)))) := by
    intro j hj
    obtain ⟨E⟩ := he j
    have hup (v : (s'.subrepresentation j.succ).toSubmodule) :
        f v ∈ s.subrepresentation j.succ := v.property
    let φ : (s'.subrepresentation j.succ).toRepresentation.IntertwiningMap
        (Langlands.characterRepresentation (ψ (e j).val)) :=
      (E.toIntertwiningMap.comp (s.gradedProjection j).hom).comp
        { toLinearMap :=
            { toFun := fun v => ⟨f v, hup v⟩
              map_add' := fun a b => Subtype.ext (map_add f (a : V) (b : V))
              map_smul' := fun c a => Subtype.ext (map_smul f c (a : V)) }
          isIntertwining' := fun g => by
            apply LinearMap.ext
            intro v
            exact Subtype.ext (intertwiningMap_apply_apply f g v) }
    have hker : ∀ v : s'.subrepresentation j.succ,
        φ v = 0 ↔ (v : Rep.of ρ) ∈ s'.subrepresentation j.castSucc := by
      intro v
      change E ((s.gradedProjection j).hom ⟨f v, hup v⟩) = 0 ↔ _
      rw [map_eq_zero_iff E E.toLinearEquiv.injective,
        ObjectRepFiltration.gradedProjection_eq_zero_iff]
      rfl
    have hne : ∃ v, φ v ≠ 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : s'.gradedRepresentation j)
      obtain ⟨v, rfl⟩ := s'.gradedProjection_surjective j x
      refine ⟨v, fun hv => hx ?_⟩
      exact (ObjectRepFiltration.gradedProjection_eq_zero_iff s' j v).mpr ((hker v).mp hv)
    have hsurj : Function.Surjective φ := by
      obtain ⟨v, hv⟩ := hne
      intro z
      refine ⟨(z / φ v) • v, ?_⟩
      rw [map_smul]
      change z / φ v * φ v = z
      exact div_mul_cancel₀ z hv
    exact ⟨ObjectRepFiltration.gradedEquivOfSurjection s' j φ hsurj hker⟩
  obtain ⟨S', hS', hS'f⟩ := of_filtration s' (fun j => (e j).val)
    (fun a b hab => e.injective (Subtype.ext hab)) hs'
  refine ⟨S', fun w hw => ?_, hS'f⟩
  obtain ⟨j, rfl⟩ := hS' hw
  exact (e j).property

/-- Character factors pass to quotients of the filtered representation. -/
theorem of_surjective {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {S : Set ι} (h : HasCharacterFactors R ψ S) (p : R.ρ.IntertwiningMap ρ)
    (hp : Function.Surjective p) : ∃ S' ⊆ S, HasCharacterFactors (Rep.of ρ) ψ S' := by
  obtain ⟨m, e, s, he⟩ := h
  let s' : ObjectRepFiltration (Rep.of ρ) m := ObjectRepFiltration.ofSubrepresentations
    (fun j => subrepresentationMap p (s.subrepresentation j))
    (fun a b hab => Submodule.map_mono (s.monotone_subrepresentation hab))
    (by
      apply Subrepresentation.toSubmodule_injective
      change (s.subrepresentation 0).toSubmodule.map p.toLinearMap = ⊥
      rw [s.subrepresentation_zero]
      exact Submodule.map_bot _)
    (by
      apply Subrepresentation.toSubmodule_injective
      change (s.subrepresentation (Fin.last m)).toSubmodule.map p.toLinearMap = ⊤
      rw [s.subrepresentation_last]
      change (⊤ : Submodule ℂ R).map p.toLinearMap = ⊤
      rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr hp)
  have hs' : ∀ j, Nontrivial (s'.gradedRepresentation j) →
      Nonempty ((s'.gradedRepresentation j).ρ.Equiv
        (Langlands.characterRepresentation (ψ ((fun j => (e j).val) j)))) := by
    intro j hj
    obtain ⟨E⟩ := he j
    have hup (v : (s.subrepresentation j.succ).toSubmodule) :
        p v ∈ s'.subrepresentation j.succ := ⟨v, v.property, rfl⟩
    let φ : (s.subrepresentation j.succ).toRepresentation.IntertwiningMap
        (s'.gradedRepresentation j).ρ :=
      (s'.gradedProjection j).hom.comp
        { toLinearMap :=
            { toFun := fun v => ⟨p v, hup v⟩
              map_add' := fun a b => Subtype.ext (map_add p (a : R) (b : R))
              map_smul' := fun c a => Subtype.ext (map_smul p c (a : R)) }
          isIntertwining' := fun g => by
            apply LinearMap.ext
            intro v
            exact Subtype.ext (intertwiningMap_apply_apply p g v) }
    have hlow : ∀ v : s.subrepresentation j.succ,
        (v : R) ∈ s.subrepresentation j.castSucc → φ v = 0 := by
      intro v hv
      change (s'.gradedProjection j).hom ⟨p v, hup v⟩ = 0
      rw [ObjectRepFiltration.gradedProjection_eq_zero_iff]
      exact ⟨v, hv, rfl⟩
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨w, rfl⟩ := s'.gradedProjection_surjective j x
      obtain ⟨v, hv, hvw⟩ := w.property
      exact ⟨⟨v, hv⟩, congrArg (s'.gradedProjection j).hom (Subtype.ext hvw)⟩
    have hker : ∀ v : s.subrepresentation j.succ,
        φ v = 0 ↔ (v : R) ∈ s.subrepresentation j.castSucc := by
      intro v₀
      refine ⟨fun hv₀ => ?_, hlow v₀⟩
      let v : (s.subrepresentation j.succ).toSubmodule := ⟨v₀.1, v₀.2⟩
      have hv : φ v = 0 := hv₀
      change (v : R) ∈ s.subrepresentation j.castSucc
      by_contra hvl
      have hc : E ((s.gradedProjection j).hom v) ≠ 0 := by
        rw [map_ne_zero_iff E E.toLinearEquiv.injective]
        exact fun h0 => hvl ((ObjectRepFiltration.gradedProjection_eq_zero_iff s j v).mp h0)
      have hzero : ∀ u : (s.subrepresentation j.succ).toSubmodule, φ u = 0 := by
        intro u
        let a : ℂ := E ((s.gradedProjection j).hom u) / E ((s.gradedProjection j).hom v)
        have hu' : φ (u - a • v) = 0 := by
          apply hlow
          apply (ObjectRepFiltration.gradedProjection_eq_zero_iff s j _).mp
          apply E.toLinearEquiv.injective
          change E _ = E.toLinearEquiv 0
          rw [map_zero, map_sub, map_smul, map_sub, map_smul]
          change E ((s.gradedProjection j).hom u) - a * E ((s.gradedProjection j).hom v) = 0
          rw [div_mul_cancel₀ _ hc, sub_self]
        rw [map_sub, map_smul, hv, smul_zero, sub_zero] at hu'
        exact hu'
      obtain ⟨x, hx⟩ := exists_ne (0 : s'.gradedRepresentation j)
      obtain ⟨u, rfl⟩ := hsurj x
      exact hx (hzero u)
    exact ⟨(ObjectRepFiltration.gradedEquivOfSurjection s j φ hsurj hker).symm.trans E⟩
  obtain ⟨S', hS', hS'f⟩ := of_filtration s' (fun j => (e j).val)
    (fun a b hab => e.injective (Subtype.ext hab)) hs'
  refine ⟨S', fun w hw => ?_, hS'f⟩
  obtain ⟨j, rfl⟩ := hS' hw
  exact (e j).property

end HasCharacterFactors

end CharacterFactors

end Langlands

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open CategoryTheory

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

/-- Weyl-labelled Jacquet weights are character factors of the Jacquet module. -/
theorem hasWeylWeights_iff (χ : B.UnramifiedCharacter) (V : SmoothRep.{0, u, u} ℂ G)
    (labels : Set B.W) :
    B.HasWeylWeights χ V labels ↔
      HasCharacterFactors (B.jacquet V) (fun w => B.borel.halfModulus * χ.weylCharacter w)
        labels := Iff.rfl

/-- Weyl-labelled Jacquet weights pass to subquotients, with fewer labels. This uses the
exactness of the Jacquet functor. -/
theorem hasWeylWeights_of_isSubquotient
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    {χ : B.UnramifiedCharacter} {A V : SmoothRep.{0, u, u} ℂ G} {S : Set B.W}
    (hA : B.HasWeylWeights χ A S) (hV : V.IsSubquotient A) :
    ∃ S' ⊆ S, B.HasWeylWeights χ V S' := by
  obtain ⟨S₁, T₁, ⟨e⟩⟩ := hV
  let jmap := fun {X Y : SmoothRep.{0, u, u} ℂ G}
      (f : X.representation.IntertwiningMap Y.representation) =>
    Jacquet.Localization.map B.borel.U B.trivialRadical.theta B.borel.M B.borel.normalizes
      B.trivialRadical.invariant f
  obtain ⟨S₂, hS₂, h₂⟩ := HasCharacterFactors.of_injective ((B.hasWeylWeights_iff χ A S).mp hA)
    (jmap (SmoothRep.hom (SmoothRep.subtype A S₁)))
    (Jacquet.Localization.map_injective_of_smooth B.borel.U hU B.trivialRadical.theta
      B.trivialRadical.locallyConstant B.borel.M B.borel.normalizes B.trivialRadical.invariant
      _ (SmoothRep.subtype_injective A S₁) A.isSmooth)
  obtain ⟨S₃, hS₃, h₃⟩ := HasCharacterFactors.of_surjective h₂
    (jmap (SmoothRep.hom (SmoothRep.mkQ (SmoothRep.subrepresentation A S₁) T₁)))
    (Jacquet.Localization.map_surjective B.borel.U B.trivialRadical.theta B.borel.M
      B.borel.normalizes B.trivialRadical.invariant _
      (SmoothRep.mkQ_surjective (SmoothRep.subrepresentation A S₁) T₁))
  obtain ⟨S₄, hS₄, h₄⟩ := HasCharacterFactors.of_surjective h₃
    (jmap (SmoothRep.equivOfIso e).symm.toIntertwiningMap)
    (Jacquet.Localization.map_surjective B.borel.U B.trivialRadical.theta B.borel.M
      B.borel.normalizes B.trivialRadical.invariant _
      (SmoothRep.equivOfIso e).symm.toLinearEquiv.surjective)
  exact ⟨S₄, hS₄.trans (hS₃.trans hS₂), (B.hasWeylWeights_iff χ V S₄).mpr h₄⟩



end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

/-- If the Jacquet module has Weyl-labelled weights and the Weyl group preserves the compact
part of the torus, then the compact part of the torus acts trivially on the Jacquet module. -/
theorem jacquet_apply_eq_one_of_hasWeylWeights
    (hnorm : ∀ (w : B.W) (k : B.borel.M), (k : G) ∈ B.level.subgroup →
      ((Group.RelativeWeyl.torusAction B.borel.M w k : B.borel.M) : G) ∈ B.level.subgroup)
    {χ : B.UnramifiedCharacter} {V : SmoothRep.{0, u, u} ℂ G} {S : Set B.W}
    (h : B.HasWeylWeights χ V S) (k : B.borel.M) (hk : (k : G) ∈ B.level.subgroup) :
    (B.jacquet V).ρ k = 1 := by
  obtain ⟨m, e, s, he⟩ := h
  have hfin : FiniteDimensional ℂ (B.jacquet V) := s.finiteDimensional_of_graded fun i =>
    LinearEquiv.finiteDimensional (he i).some.toLinearEquiv.symm
  have hψ (w : B.W) : (B.borel.halfModulus * χ.weylCharacter w) k = 1 := by
    rw [MonoidHom.mul_apply,
      ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen B.level.openSubgroup
        B.level.isCompact hk, one_mul]
    exact χ.trivial_on_level (hnorm w⁻¹ k hk)
  have hgr : ∀ i (x : s.gradedRepresentation i), (s.gradedRepresentation i).ρ k x = x := by
    intro i x
    obtain ⟨E⟩ := he i
    apply E.toLinearEquiv.injective
    have h1 := LinearMap.congr_fun (E.isIntertwining' k) x
    change E.toLinearEquiv _ = _ at h1
    rw [h1]
    change ((B.borel.halfModulus * χ.weylCharacter (e i).val) k : ℂ) • (1 : Module.End ℂ ℂ)
      (E x) = E x
    rw [hψ, Units.val_one, one_smul, Module.End.one_apply]
  have hnil := s.pow_sub_one_eq_zero_of_graded k hgr
  obtain ⟨N, hN, hpow⟩ := exists_pow_eq_one_of_isCompact (B.jacquet V).ρ
    (Jacquet.Localization.isSmooth_action V.representation B.borel.U B.trivialRadical.theta
      B.borel.M B.borel.normalizes B.trivialRadical.invariant V.isSmooth)
    B.torusLevel.subgroup B.torusLevel.isCompact (show k ∈ B.torusLevel.subgroup from hk)
  exact eq_one_of_pow_eq_one_of_isNilpotent_sub_one _ N hN hpow ⟨m, hnil⟩

/-- The trace of a torus element on a Jacquet module with Weyl-labelled weights is the sum of
the labelled characters. -/
theorem trace_jacquet_eq_sum {χ : B.UnramifiedCharacter} {V : SmoothRep.{0, u, u} ℂ G}
    {S : Finset B.W} (h : B.HasWeylWeights χ V S) (t : B.borel.M) :
    LinearMap.trace ℂ (B.jacquet V) ((B.jacquet V).ρ t) =
      ∑ w ∈ S, ((B.borel.halfModulus * χ.weylCharacter w) t : ℂ) := by
  obtain ⟨m, e, s, he⟩ := h
  rw [(s.trace_eq_sum_character _ (fun i => (he i).some) t).2]
  calc ∑ i, ((B.borel.halfModulus * χ.weylCharacter (e i).val) t : ℂ)
      = ∑ w : (S : Set B.W), ((B.borel.halfModulus * χ.weylCharacter w.val) t : ℂ) :=
        Equiv.sum_comp e
          (fun w : (S : Set B.W) => ((B.borel.halfModulus * χ.weylCharacter w.val) t : ℂ))
    _ = _ := Finset.sum_coe_sort S (fun w => ((B.borel.halfModulus * χ.weylCharacter w) t : ℂ))

/-- On a Jacquet module with Weyl-labelled weights, the trace of a central torus element on
the vectors fixed by the compact part of the torus is the sum of the labelled characters. -/
theorem trace_elementaryJacquetAction_eq_sum
    (hnorm : ∀ (w : B.W) (k : B.borel.M), (k : G) ∈ B.level.subgroup →
      ((Group.RelativeWeyl.torusAction B.borel.M w k : B.borel.M) : G) ∈ B.level.subgroup)
    {χ : B.UnramifiedCharacter} {V : SmoothRep.{0, u, u} ℂ G} {S : Finset B.W}
    (h : B.HasWeylWeights χ V S) (t : Subgroup.center B.borel.M) :
    LinearMap.trace ℂ _ (Jacquet.elementaryJacquetAction V.representation B.borel.U B.borel.M
        B.borel.normalizes B.level.subgroup t) =
      ∑ w ∈ S, ((B.borel.halfModulus * χ.weylCharacter w) t.val : ℂ) := by
  let E := Jacquet.Localization.trivialEquiv V.representation B.borel.U B.borel.M
    B.borel.normalizes
  let L := Jacquet.Localization.action V.representation B.borel.U 1 B.borel.M
    B.borel.normalizes (Jacquet.Localization.isInvariant_one B.borel.U B.borel.M
      B.borel.normalizes)
  have hconj (m : B.borel.M) :
      Jacquet.action V.representation B.borel.U B.borel.M B.borel.normalizes m =
        E.toLinearEquiv.conj (L m) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := E.toLinearEquiv.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (E.isIntertwining' m) y).symm
  have htop : fixedVectors (Jacquet.action V.representation B.borel.U B.borel.M
      B.borel.normalizes) (B.level.subgroup.comap B.borel.M.subtype) = ⊤ := by
    rw [eq_top_iff]
    intro x _ k
    change Jacquet.action V.representation B.borel.U B.borel.M B.borel.normalizes k.val x = x
    have h1 : L k.val = 1 := B.jacquet_apply_eq_one_of_hasWeylWeights hnorm h k.val k.property
    rw [hconj]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, h1, Module.End.one_apply,
      LinearEquiv.coe_coe]
    exact E.toLinearEquiv.apply_symm_apply x
  rw [← B.trace_jacquet_eq_sum h t.val]
  change _ = LinearMap.trace ℂ _ (L t.val)
  rw [← LinearMap.trace_conj' (L t.val) E.toLinearEquiv, ← hconj,
    ← LinearMap.trace_conj' _ (LinearEquiv.ofTop _ htop)]
  congr 1

section Assembly

variable [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

local instance levelHaar_isHaarMeasure : B.levelHaar.IsHaarMeasure := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Weyl elements preserve the compact part of the torus, since the valuation coordinates are
Weyl-equivariant and their kernel is the compact part. -/
theorem torusAction_mem_level {T : TorusCoordinates B} (R : RootData T) (w : B.W)
    (k : B.borel.M) (hk : (k : G) ∈ B.level.subgroup) :
    ((Group.RelativeWeyl.torusAction B.borel.M w k : B.borel.M) : G) ∈ B.level.subgroup := by
  have h1 : k ∈ T.valuation.ker := by
    rw [T.ker_valuation]
    exact hk
  have h2 : Group.RelativeWeyl.torusAction B.borel.M w k ∈ T.valuation.ker := by
    rw [MonoidHom.mem_ker, R.valuation_equivariant, MonoidHom.mem_ker.mp h1, map_one]
  rw [T.ker_valuation] at h2
  exact h2

/-- Labesse's elementary trace weights for a Borel datum, assembled from: the Jacquet module
of the principal series, the exactness of the Jacquet functor, admissibility of subquotients,
factorized levels at regular torus points, the general elementary trace formula, and the
identity between the elementary trace density, the half modulus and the elementary factor.
The compact part of the torus acts trivially on the Jacquet modules, by the Weyl-equivariance of
the valuation coordinates. -/
theorem elementaryTraceWeights_of {T : TorusCoordinates B} (R : RootData T)
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)
    (hJac : B.JacquetStatement)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hadm : ∀ (χ : B.UnramifiedCharacter) (V : SmoothRep.{0, u, u} ℂ G),
      V.IsSubquotient (B.principalSeries χ) → V.IsAdmissible)
    (hlevel : ∀ t : B.borel.M, IsRegularTorusPoint R t →
      ∃ (J : CompactOpenLevel G) (Nbar : Subgroup G),
        Jacquet.IsElementaryTraceLevel B.level J B.borel.U B.borel.M Nbar t 1)
    (htrace : ∀ (V : SmoothRep.{0, u, u} ℂ G) (hV : V.IsAdmissible) (J : CompactOpenLevel G)
      (Nbar : Subgroup G) (t : Subgroup.center B.borel.M),
      Jacquet.ElementaryTraceStatement B.levelHaar V.representation hV B.level J B.borel.U
        B.borel.M Nbar B.borel.closed_U B.borel.closed_M B.borel.normalizes t)
    (hdens : ∀ t : B.borel.M, IsRegularTorusPoint R t →
      Jacquet.elementaryTraceDensity B.borel.U B.borel.M B.borel.closed_U B.borel.normalizes t *
        (B.borel.halfModulus t : ℂ) = elementaryFactor R t) :
    ElementaryTraceWeights R := by
  intro χ V hV
  have hVadm := hadm χ V hV
  obtain ⟨S, -, hS⟩ := B.hasWeylWeights_of_isSubquotient hU (hJac χ) hV
  have hSfin : S.Finite := by
    obtain ⟨m, e, -, -⟩ := hS
    have : Finite S := Finite.of_equiv _ e
    exact Set.toFinite S
  have hS' : B.HasWeylWeights χ V (hSfin.toFinset : Set B.W) := by
    rwa [Set.Finite.coe_toFinset]
  refine ⟨hVadm, hSfin.toFinset, hS', fun t ht => ?_⟩
  obtain ⟨J, Nbar, hlev⟩ := hlevel t ht
  have hopen := hlev.isOpen_elementarySupport
  have hsupp : IsElementarySupport B 1 t := by
    rw [IsElementarySupport, elementarySupport_eq_baseChange B hcomm]
    exact ⟨hopen, BaseChange.isCompact_elementarySupport _ _ _ _ B.borel.closed_M
      continuous_id⟩
  refine ⟨hsupp, ?_⟩
  rw [elementaryTest_eq_baseChange B hcomm hsupp hopen]
  let tc : Subgroup.center B.borel.M := ⟨t, Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (hcomm _ g.property _ t.property)⟩
  rw [(htrace V hVadm J Nbar tc hlev hopen).2,
    B.trace_elementaryJacquetAction_eq_sum (B.torusAction_mem_level R) hS' tc, ← hdens t ht, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * ((B.borel.halfModulus t * χ.weylCharacter w t : ℂˣ) : ℂ) = _
  rw [Units.val_mul]
  ring

end Assembly

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
