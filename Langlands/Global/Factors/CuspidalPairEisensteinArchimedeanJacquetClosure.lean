import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetSection

/-! # Finite combinations of sections, common stabilizers and spherical places

Sections of the cuspidal pair, and sections spherical outside a finite set of places, are closed
under finite linear combinations. Finitely many vectors of a realization have an open common
stabilizer in `GL_n(𝔸_f)`, and every open subgroup of `GL_n(𝔸_f)` contains `GL_n(𝒪_v)` for all
but finitely many finite places `v`; so every vector is spherical outside a finite set. See the
paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical Topology

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL
  AdelicBlockDeterminantCharacter PrimitiveAdelicHeight

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Closure

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

theorem isSection_zero : IsSection T T' (fun _ => 0) := by
  refine ⟨fun b => (ArchimedeanGL.smoothFunctions F (r + t + 2)).zero_mem, ⟨⊤, fun _ _ => rfl⟩,
    ?_, fun _ _ => rfl, fun k => ?_⟩
  · refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact (⊥ : Submodule ℂ (AdelicGL F (r + t + 2) → ℂ)).zero_mem
  · convert Submodule.zero_mem _ using 1
    funext m
    simp

theorem IsSection.add {φ ψ : AdelicGL F (r + t + 2) → ℂ} (hφ : IsSection T T' φ)
    (hψ : IsSection T T' ψ) : IsSection T T' (fun g => φ g + ψ g) := by
  obtain ⟨h1, ⟨J₁, h2⟩, h3, h4, h5⟩ := hφ
  obtain ⟨h1', ⟨J₂, h2'⟩, h3', h4', h5'⟩ := hψ
  refine ⟨fun b => (ArchimedeanGL.smoothFunctions F (r + t + 2)).add_mem (h1 b) (h1' b),
    ⟨J₁ ⊓ J₂, fun j g => ?_⟩, ?_, fun n g => ?_, fun k => ?_⟩
  · have hj : j.val ∈ J₁ ∧ j.val ∈ J₂ := j.property
    have e1 : φ (g * AdelicGL.ofFinite F (r + t + 2) j.val) = φ g := h2 ⟨j.val, hj.1⟩ g
    have e2 : ψ (g * AdelicGL.ofFinite F (r + t + 2) j.val) = ψ g := h2' ⟨j.val, hj.2⟩ g
    show φ (g * _) + ψ (g * _) = φ g + ψ g
    rw [e1, e2]
  · have := h3
    have := h3'
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
      fun k : standardCompact F (r + t + 2) => fun g => φ (g * k.val)) ⊔
        Submodule.span ℂ (Set.range
          fun k : standardCompact F (r + t + 2) => fun g => ψ (g * k.val)))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  · show φ (n.val * g) + ψ (n.val * g) = φ g + ψ g
    rw [h4 n g, h4' n g]
  · convert add_mem (h5 k) (h5' k) using 1
    funext m
    simp only [Pi.add_apply]
    ring

theorem IsSection.const_mul {φ : AdelicGL F (r + t + 2) → ℂ} (hφ : IsSection T T' φ) (c : ℂ) :
    IsSection T T' (fun g => c * φ g) := by
  obtain ⟨h1, ⟨J₁, h2⟩, h3, h4, h5⟩ := hφ
  refine ⟨fun b => (ArchimedeanGL.smoothFunctions F (r + t + 2)).smul_mem c (h1 b),
    ⟨J₁, fun j g => ?_⟩, ?_, fun n g => ?_, fun k => ?_⟩
  · show c * φ (g * _) = c * φ g
    rw [h2 j g]
  · have := h3
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
      fun k : standardCompact F (r + t + 2) => fun g => φ (g * k.val)))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
  · show c * φ (n.val * g) = c * φ g
    rw [h4 n g]
  · convert Submodule.smul_mem _ c (h5 k) using 1
    funext m
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Sections of the cuspidal pair are closed under finite linear combinations. -/
theorem isSection_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → AdelicGL F (r + t + 2) → ℂ) (h : ∀ i ∈ s, IsSection T T' (φ i)) :
    IsSection T T' (fun g => ∑ i ∈ s, c i * φ i g) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSection_zero
  | insert i s hi ih =>
    have e : (fun g => ∑ j ∈ insert i s, c j * φ j g) =
        fun g => c i * φ i g + ∑ j ∈ s, c j * φ j g := funext fun g => Finset.sum_insert hi
    rw [e]
    exact IsSection.add (IsSection.const_mul (h i (Finset.mem_insert_self i s)) (c i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {S : Finset (FinitePlace F)}

theorem isSphericalSectionOutside_zero : IsSphericalSectionOutside T T' S (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun k => ?_⟩
  convert Submodule.zero_mem _ using 1
  funext m
  simp

theorem IsSphericalSectionOutside.add {φ ψ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSphericalSectionOutside T T' S φ) (hψ : IsSphericalSectionOutside T T' S ψ) :
    IsSphericalSectionOutside T T' S (fun g => φ g + ψ g) := by
  obtain ⟨h1, h2⟩ := hφ
  obtain ⟨h1', h2'⟩ := hψ
  refine ⟨fun v hv k hk g => ?_, fun k => ?_⟩
  · show φ (g * _) + ψ (g * _) = φ g + ψ g
    rw [h1 v hv k hk g, h1' v hv k hk g]
  · convert add_mem (h2 k) (h2' k) using 1
    funext m
    simp only [Pi.add_apply]
    ring

theorem IsSphericalSectionOutside.const_mul {φ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSphericalSectionOutside T T' S φ) (c : ℂ) :
    IsSphericalSectionOutside T T' S (fun g => c * φ g) := by
  obtain ⟨h1, h2⟩ := hφ
  refine ⟨fun v hv k hk g => ?_, fun k => ?_⟩
  · show c * φ (g * _) = c * φ g
    rw [h1 v hv k hk g]
  · convert Submodule.smul_mem _ c (h2 k) using 1
    funext m
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Sections spherical outside `S` are closed under finite linear combinations. -/
theorem isSphericalSectionOutside_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → AdelicGL F (r + t + 2) → ℂ) (h : ∀ i ∈ s, IsSphericalSectionOutside T T' S (φ i)) :
    IsSphericalSectionOutside T T' S (fun g => ∑ i ∈ s, c i * φ i g) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSphericalSectionOutside_zero
  | insert i s hi ih =>
    have e : (fun g => ∑ j ∈ insert i s, c j * φ j g) =
        fun g => c i * φ i g + ∑ j ∈ s, c j * φ j g := funext fun g => Finset.sum_insert hi
    rw [e]
    exact IsSphericalSectionOutside.add
      (IsSphericalSectionOutside.const_mul (h i (Finset.mem_insert_self i s)) (c i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Closure

section Stabilizer

variable {n : ℕ}

/-- The common stabilizer of finitely many vectors of a realization under the finite adelic
action, as a subgroup. -/
def stabilizerSubgroup (S : OperatorRealization F n) {ι : Type*} (ξ : ι → S.Space) :
    Subgroup (FiniteAdelicGL F n) where
  carrier := {g | ∀ i, S.finiteRepresentation g (ξ i) = ξ i}
  one_mem' := fun i => LinearMap.congr_fun (map_one S.finiteRepresentation) (ξ i)
  mul_mem' := fun {a b} ha hb i =>
    (LinearMap.congr_fun (map_mul S.finiteRepresentation a b) (ξ i)).trans
      ((congrArg (S.finiteRepresentation a) (hb i)).trans (ha i))
  inv_mem' := fun {a} ha i =>
    (congrArg (S.finiteRepresentation a⁻¹) (ha i).symm).trans
      (Representation.inv_self_apply S.finiteRepresentation a (ξ i))

theorem isOpen_stabilizerSubgroup (S : OperatorRealization F n) {ι : Type*} [Finite ι]
    (ξ : ι → S.Space) : IsOpen (stabilizerSubgroup S ξ : Set (FiniteAdelicGL F n)) := by
  choose U hU using fun i => S.finiteRepresentation_isSmooth (ξ i)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((isOpen_iInter_of_finite fun i => (U i).isOpen).mem_nhds
      (Set.mem_iInter.mpr fun i => (U i).one_mem)) ?_)
  intro g hg i
  have := hU i ⟨g, Set.mem_iInter.mp hg i⟩
  exact this

/-- The open common stabilizer of finitely many vectors of a realization. -/
def commonStabilizer (S : OperatorRealization F n) {ι : Type*} [Finite ι] (ξ : ι → S.Space) :
    OpenSubgroup (FiniteAdelicGL F n) :=
  ⟨stabilizerSubgroup S ξ, isOpen_stabilizerSubgroup S ξ⟩

theorem mem_commonStabilizer (S : OperatorRealization F n) {ι : Type*} [Finite ι]
    (ξ : ι → S.Space) (g : FiniteAdelicGL F n) :
    g ∈ commonStabilizer S ξ ↔ ∀ i, S.finiteRepresentation g (ξ i) = ξ i :=
  Iff.rfl

/-- Every open subgroup of `GL_n(𝔸_f)` contains `GL_n(𝒪_v)` at all finite places outside a
finite set. -/
theorem exists_localInclusion_mem (U : OpenSubgroup (FiniteAdelicGL F n)) :
    ∃ S : Finset (FinitePlace F), ∀ v ∉ S, ∀ k ∈ localIntegral F n v,
      localInclusion F n v k ∈ U := by
  obtain ⟨S, L, hL, hLU⟩ := exists_productLevel_le F n U
  refine ⟨S, fun v hv k hk => ?_⟩
  have hg := (localInclusion_mem_standardIntegral F n v k).mpr hk
  have hx := hLU (standardIntegralProductEquiv F n ⟨_, hg⟩) fun w => by
    by_cases hw : w = v
    · subst hw
      rw [hL _ hv]
      exact Subgroup.mem_top _
    · have e : standardIntegralProductEquiv F n ⟨_, hg⟩ w = 1 :=
        Subtype.ext (localProjection_localInclusion_of_ne F n v w hw k)
      rw [e]
      exact (L w).one_mem
  rwa [ContinuousMulEquiv.symm_apply_apply] at hx

end Stabilizer

section Spherical

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

/-- Every vector of a cuspidal realization is spherical outside a finite set of places. -/
theorem exists_isSphericalOutside (T : CuspidalOperatorRealization F r) (x : T.Space) :
    ∃ S : Finset (FinitePlace F), RankinSelbergGlobal.IsSphericalOutside F T S x := by
  obtain ⟨S, hS⟩ := exists_localInclusion_mem (commonStabilizer T.realization fun _ : Unit => x)
  exact ⟨S, fun v hv k hk => (mem_commonStabilizer _ _ _).mp (hS v hv k hk) ()⟩

theorem IsSphericalOutside.mono {T : CuspidalOperatorRealization F r}
    {S S' : Finset (FinitePlace F)} (hSS' : S ⊆ S') {x : T.Space}
    (hx : RankinSelbergGlobal.IsSphericalOutside F T S x) :
    RankinSelbergGlobal.IsSphericalOutside F T S' x :=
  fun v hv => hx v fun h => hv (hSS' h)

/-- Some vector of a cuspidal realization has a nonzero archimedean Whittaker coefficient
(with finite argument `1`). -/
theorem exists_coefficient_ne_zero (T : CuspidalOperatorRealization F r)
    (ψ : AddChar (Adeles F) ℂ) (hψ : RankinSelbergGlobal.IsStandardAdditiveCharacter F ψ) :
    ∃ x : T.Space, RankinSelbergGlobal.ArchimedeanWhittakerEvaluation.coefficient T ψ hψ 1 x ≠ 0 := by
  obtain ⟨x, hx⟩ :=
    RankinSelbergGlobal.ArchimedeanWhittakerEvaluation.exists_cuspWhittaker_one_ne_zero T ψ hψ
  refine ⟨x, fun h => hx ?_⟩
  have h1 : (RankinSelbergGlobal.ArchimedeanWhittakerEvaluation.coefficient T ψ hψ 1 x).val 1 =
      0 := by
    rw [h]
    rfl
  rw [RankinSelbergGlobal.ArchimedeanWhittakerEvaluation.coefficient_apply, map_one,
    RankinSelbergGlobal.ArchimedeanWhittakerEvaluation.adelicPoint_one] at h1
  exact h1

end Spherical

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
