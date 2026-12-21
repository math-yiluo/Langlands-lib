import Langlands.Stabilization.Geometric.AdmissibleUnipotentIndependence
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.TraceFormula.Ordinary.ArchHecke
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Hecke functions on the central height domain -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj ContDiff

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GeometricTests

/-- Topology of a single component of the height domain. -/
@[instance_reducible] def partTopology (Z : GlobalCentralTorus G) (S : Finset (Place F))
    (j : G.Indices S) : TopologicalSpace (Z.domain S j) :=
  letI : ∀ v : S, TopologicalSpace ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).pointTopology
  letI : TopologicalSpace (G.ComponentPoints S j) := inferInstanceAs (TopologicalSpace (∀ v : S,
    ((G.localGroup v.val).component (j v)).points))
  inferInstanceAs (TopologicalSpace ↥(Z.domain S j))

attribute [local instance] partTopology domainTopology

/-- An archimedean coordinate, allowing a change of origin on the component. -/
def ArchEntry {j : G.Indices S} (c : Z.domain S j → ℂ) : Prop :=
  ∃ (w : InfinitePlace F) (hw : Sum.inl w ∈ S),
    let v : S := ⟨Sum.inl w, hw⟩
    let A := (G.localGroup v.val).component (j v)
    ∃ (a : A.points) (n : ℕ) (ρ : MatrixRepresentation A.G (Fin n)) (r s : Fin n),
      ∀ x : Z.domain S j, c x = NumberField.InfinitePlace.Completion.extensionEmbedding w
        ((ρ.rationalMatrix (a * x.val v) : Matrix (Fin n) (Fin n) (AtPlace F v.val)) r s)

/-- Locally on the height domain, a function is smooth in finitely many
archimedean coordinates and locally constant in the finite directions. -/
def SmoothOnDomain (Z : GlobalCentralTorus G) (S : Finset (Place F))
    (f : Z.Domain S → ℂ) : Prop :=
  ∀ (j : G.Indices S) (x : Z.domain S j), ∃ (I : Type) (_ : Fintype I)
      (c : I → Z.domain S j → ℂ) (φ : (I → ℂ) → ℂ),
    (∀ i, ArchEntry (c i)) ∧ ContDiff ℝ ∞ φ ∧
    ∀ᶠ y in 𝓝 x, f ⟨j, y⟩ = φ (fun i => c i y)

/-- Archimedean subgroups have trivial projection at every finite place. -/
def AtInfinity {j : G.Indices S} (K : Subgroup (Z.domain S j)) : Prop :=
  ∀ k : K, ∀ v : FinitePlace F, ∀ hv : Sum.inr v ∈ S, k.val.val ⟨Sum.inr v, hv⟩ = 1

/-- A choice of maximal compact at infinity on each component. -/
structure ArchCompact (Z : GlobalCentralTorus G) (S : Finset (Place F)) where
  group : ∀ j : G.Indices S, Subgroup (Z.domain S j)
  infinity : ∀ j, AtInfinity (group j)
  compact : ∀ j, IsCompact (group j : Set (Z.domain S j))
  maximal : ∀ j, ∀ H : Subgroup (Z.domain S j), AtInfinity H →
    IsCompact (H : Set (Z.domain S j)) → group j ≤ H → H ≤ group j

/-- Finite compact type on both sides, using a single finite-dimensional
space of functions of the compact variables on each component. -/
def ArchCompact.FiniteType (K : ArchCompact Z S) (f : Z.Domain S → ℂ) : Prop :=
  ∀ j, ∃ E : Submodule ℂ (K.group j × K.group j → ℂ), E.FG ∧
    ∀ x : Z.domain S j, (fun p : K.group j × K.group j =>
      f ⟨j, p.1.val * x * p.2.val⟩) ∈ E

/-- The compact type condition is exactly a finite-dimensional bound on
the translates on each component. -/
theorem ArchCompact.finiteType_iff (K : ArchCompact Z S) (f : Z.Domain S → ℂ) :
    K.FiniteType f ↔ ∀ j, ∃ W : Submodule ℂ (Z.domain S j → ℂ), W.FG ∧
      ∀ p : K.group j × K.group j, (fun x => f ⟨j, p.1.val * x * p.2.val⟩) ∈ W := by
  let B (j : G.Indices S) (x : Z.domain S j) (p : K.group j × K.group j) :=
    f ⟨j, p.1.val * x * p.2.val⟩
  constructor
  · intro h j
    obtain ⟨E, hE, he⟩ := h j
    exact Langlands.TraceFormula.Ordinary.Arch.finiteRows (B j) E hE he
  · intro h j
    obtain ⟨W, hW, hw⟩ := h j
    exact Langlands.TraceFormula.Ordinary.Arch.finiteRows (flip (B j)) W hW hw

/-- Topological support is covered by central translates of one compact set. -/
def CompactSupportMod (Z : GlobalCentralTorus G) (S : Finset (Place F))
    (f : Z.Domain S → ℂ) : Prop :=
  ∃ C : Set (Z.Domain S), IsCompact C ∧ ∀ x ∈ closure (Function.support f),
    ∃ y ∈ C, ∃ t : Z.Points S, forgetHeight Z S x = ⟨y.1, Z.embedAt S y.1 t * y.2.val⟩

private theorem smooth_zero : SmoothOnDomain Z S 0 := by
  intro j x
  exact ⟨Empty, inferInstance, Empty.elim, fun _ => 0, fun i => i.elim,
    contDiff_const, Eventually.of_forall (fun _ => rfl)⟩

private theorem smooth_add {f g : Z.Domain S → ℂ}
    (hf : SmoothOnDomain Z S f) (hg : SmoothOnDomain Z S g) : SmoothOnDomain Z S (f + g) := by
  intro j x
  obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := hf j x
  obtain ⟨J, hJ, d, ψ, hd, hψ, hg⟩ := hg j x
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d,
    fun z => φ (fun i => z (.inl i)) + ψ (fun i => z (.inr i)), ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hc i
    · exact hd i
  · have h₁ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : I => z (.inl i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inl i)
    have h₂ : ContDiff ℝ ∞ (fun z : I ⊕ J → ℂ => fun i : J => z (.inr i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : I ⊕ J => ℂ) (.inr i)
    exact (hφ.comp h₁).add (hψ.comp h₂)
  · filter_upwards [hf, hg] with y hy hz using congrArg₂ (· + ·) hy hz

private theorem smooth_smul (a : ℂ) {f : Z.Domain S → ℂ}
    (hf : SmoothOnDomain Z S f) : SmoothOnDomain Z S (a • f) := by
  intro j x
  obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := hf j x
  refine ⟨I, hI, c, fun z => a * φ z, hc, contDiff_const.mul hφ, ?_⟩
  filter_upwards [hf] with y hy using congrArg (a * ·) hy

variable (ζ : Z.Character) (S : Finset (Place F))
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (hZ : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (K : ArchCompact Z S)

/-- The Hecke algebra as a space of tests on the height domain. -/
def hecke : GeometricTests ζ S where
  arch := harch
  center_mem := hZ
  space := {
    carrier := {f | (∀ j (x : Z.domain S j) z,
      f ⟨j, (⟨Z.embedAt S j z, hZ j z⟩ : Z.domain S j) * x⟩ =
        ((ζ.onPlaces S z : ℂ)⁻¹) * f ⟨j, x⟩) ∧
      SmoothOnDomain Z S f ∧ CompactSupportMod Z S f ∧ K.FiniteType f}
    zero_mem' := by
      refine ⟨by simp, smooth_zero, ⟨∅, isCompact_empty, ?_⟩, ?_⟩
      · rw [Function.support_zero, closure_empty]
        exact fun _ h => h.elim
      exact fun j => ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
    add_mem' := by
      rintro f g ⟨ef, sf, ⟨C, hC, cf⟩, kf⟩ ⟨eg, sg, ⟨D, hD, cg⟩, kg⟩
      refine ⟨?_, smooth_add sf sg, ⟨C ∪ D, hC.union hD, ?_⟩, ?_⟩
      · intro j x z
        rw [Pi.add_apply, ef, eg, Pi.add_apply, mul_add]
      · intro x hx
        have h := closure_mono (Function.support_add f g) hx
        rw [closure_union] at h
        rcases h with h | h
        · obtain ⟨y, hy, e⟩ := cf x h
          exact ⟨y, Or.inl hy, e⟩
        · obtain ⟨y, hy, e⟩ := cg x h
          exact ⟨y, Or.inr hy, e⟩
      · intro j
        obtain ⟨E, hE, he⟩ := kf j
        obtain ⟨D, hD, hd⟩ := kg j
        exact ⟨E ⊔ D, hE.sup hD, fun x => Submodule.add_mem_sup (he x) (hd x)⟩
    smul_mem' := by
      rintro a f ⟨ef, sf, ⟨C, hC, cf⟩, kf⟩
      refine ⟨?_, smooth_smul a sf, ⟨C, hC, fun x hx => cf x
        (closure_mono (Function.support_const_smul_subset a f) hx)⟩, ?_⟩
      · intro j x z
        rw [Pi.smul_apply, ef, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
      · intro j
        obtain ⟨E, hE, he⟩ := kf j
        exact ⟨E, hE, fun x => E.smul_mem a (he x)⟩ }
  equivariant f := f.property.1

/-- The compact bound is valid in the ambient disjoint union. -/
theorem hecke_compactModTorus : (hecke ζ S harch hZ K).CompactModTorus := by
  intro f
  obtain ⟨C, hC, hf⟩ := f.property.2.2.1
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf x hx

/-- Cutting at a finite place preserves the Hecke space for any componentwise
clopen condition invariant under the local central torus. -/
theorem hecke_finiteCut (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (U : Set (G.localGroup (.inr v)).toMultipleGroup.points)
    (hu : ∀ i : (G.localGroup (.inr v)).Index,
      letI := ((G.localGroup (.inr v)).component i).pointTopology
      IsClopen {x : ((G.localGroup (.inr v)).component i).points | ⟨i, x⟩ ∈ U})
    (hz : ∀ (i : (G.localGroup (.inr v)).Index)
      (x : ((G.localGroup (.inr v)).component i).points) (t : Z.LocalPoints (.inr v)),
      (⟨i, rationalPoints.map ((Z.localTorus (.inr v)).embed i) t * x⟩ ∈ U ↔ ⟨i, x⟩ ∈ U))
    (f : (hecke ζ S harch hZ K).space) :
    let w : S := ⟨Sum.inr v, hv⟩
    {x : Z.Domain S | (⟨x.1 w, x.2.val w⟩ : (G.localGroup (.inr v)).toMultipleGroup.points) ∈ U}.indicator
      f.val ∈ (hecke ζ S harch hZ K).space := by
  let w : S := ⟨Sum.inr v, hv⟩
  let A := {x : Z.Domain S | (⟨x.1 w, x.2.val w⟩ :
    (G.localGroup (.inr v)).toMultipleGroup.points) ∈ U}
  obtain ⟨ef, sf, ⟨C, hC, cf⟩, kf⟩ := f.property
  have sub : Function.support (A.indicator f.val) ⊆ Function.support f.val := by
    intro x hx he
    apply hx
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, he]
    · exact Set.indicator_of_notMem h _
  refine ⟨?_, ?_, ⟨C, hC, fun x hx => cf x (closure_mono sub hx)⟩, ?_⟩
  · intro j x z
    have e : (⟨j, (⟨Z.embedAt S j z, hZ j z⟩ : Z.domain S j) * x⟩ : Z.Domain S) ∈ A ↔
        (⟨j, x⟩ : Z.Domain S) ∈ A := hz (j w) (x.val w) (z w)
    by_cases h : (⟨j, x⟩ : Z.Domain S) ∈ A
    · rw [Set.indicator_of_mem (e.mpr h), Set.indicator_of_mem h, ef]
    · rw [Set.indicator_of_notMem (mt e.mp h), Set.indicator_of_notMem h, mul_zero]
  · intro j x
    have hA : IsClopen {y : Z.domain S j | (⟨j, y⟩ : Z.Domain S) ∈ A} := by
      let : ∀ v : S, TopologicalSpace ((G.localGroup v.val).component (j v)).points :=
        fun v => ((G.localGroup v.val).component (j v)).pointTopology
      let : TopologicalSpace ((G.localGroup (.inr v)).component (j w)).points :=
        ((G.localGroup (.inr v)).component (j w)).pointTopology
      have hc : Continuous (fun x : Z.domain S j => x.val w) :=
        (continuous_apply w).comp continuous_subtype_val
      exact (hu (j w)).preimage hc
    by_cases h : (⟨j, x⟩ : Z.Domain S) ∈ A
    · obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := sf j x
      refine ⟨I, hI, c, φ, hc, hφ, ?_⟩
      filter_upwards [hA.isOpen.mem_nhds h, hf] with y hy he
      exact (Set.indicator_of_mem (show (⟨j, y⟩ : Z.Domain S) ∈ A from hy) f.val).trans he
    · refine ⟨Empty, inferInstance, Empty.elim, fun _ => 0, fun i => i.elim,
        contDiff_const, ?_⟩
      filter_upwards [hA.compl.isOpen.mem_nhds h] with y hy
      exact Set.indicator_of_notMem (show (⟨j, y⟩ : Z.Domain S) ∉ A from hy) f.val
  · intro j
    obtain ⟨E, hE, he⟩ := kf j
    refine ⟨E, hE, ?_⟩
    intro x
    have e (p : K.group j × K.group j) :
        (⟨j, p.1.val * x * p.2.val⟩ : Z.Domain S) ∈ A ↔ (⟨j, x⟩ : Z.Domain S) ∈ A := by
      change (⟨j w, p.1.val.val w * x.val w * p.2.val.val w⟩ :
        (G.localGroup (.inr v)).toMultipleGroup.points) ∈ U ↔ _
      rw [show p.1.val.val w = 1 from K.infinity j p.1 v hv,
        show p.2.val.val w = 1 from K.infinity j p.2 v hv, one_mul, mul_one]
      rfl
    by_cases h : (⟨j, x⟩ : Z.Domain S) ∈ A
    · refine Eq.mpr (congrArg (· ∈ E) (funext fun p =>
        Set.indicator_of_mem ((e p).mpr h) f.val)) (he x)
    · refine Eq.mpr (congrArg (· ∈ E) (funext fun p =>
        Set.indicator_of_notMem (mt (e p).mp h) f.val)) E.zero_mem

variable (Q : GlobalCentre G)

private def shift (j : G.Indices S) (z : Q.boundedOutside S) : Z.domain S j :=
  ⟨Q.atIndices S j z.val, Q.atIndices_mem_domain Z j z.2⟩

private theorem shift_comm (j : G.Indices S) (z : Q.boundedOutside S) (x : Z.domain S j) :
    shift S Q j z * x = x * shift S Q j z := by
  apply Subtype.ext
  funext v
  exact ((Q.localCentre v.val).commute_onPoints (j v) (Q.rationalAt v.val z.val)
    (x.val v)).eq

private theorem shift_continuous (j : G.Indices S) (z : Q.boundedOutside S) :
    Continuous (fun x : Z.domain S j => shift S Q j z * x) := by
  let : ∀ v : S, TopologicalSpace ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).pointTopology
  let : ∀ v : S, IsTopologicalGroup ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).isTopologicalGroup_points
  have : IsTopologicalGroup (Z.domain S j) := inferInstanceAs
    (IsTopologicalGroup ↥(Z.domain S j))
  exact continuous_const.mul continuous_id

/-- The rational central translations bounded outside `S` act continuously
on the disjoint union with its height-domain topology. -/
theorem continuous_translateDomain (z : Q.boundedOutside S) :
    Continuous (Q.translateDomain Z S z) :=
  continuous_sigma fun j => continuous_sigmaMk.comp (shift_continuous (Z := Z) S Q j z)

private theorem smooth_translate (z : Q.boundedOutside S) {f : Z.Domain S → ℂ}
    (hf : SmoothOnDomain Z S f) : SmoothOnDomain Z S (Q.translateFun Z S z f) := by
  intro j x
  let b : Z.domain S j := shift S Q j z
  obtain ⟨I, hI, c, φ, hc, hφ, hf⟩ := hf j (b * x)
  refine ⟨I, hI, fun i y => c i (b * y), φ, ?_, hφ, ?_⟩
  · intro i
    obtain ⟨w, hw, a, n, ρ, r, s, hentry⟩ := hc i
    let v : S := ⟨Sum.inl w, hw⟩
    refine ⟨w, hw, a * b.val v, n, ρ, r, s, ?_⟩
    intro y
    change c i (b * y) = _
    rw [mul_assoc a (b.val v)]
    exact hentry (b * y)
  · exact (shift_continuous (Z := Z) S Q j z).continuousAt.eventually hf

private theorem compact_translate (z : Q.boundedOutside S) {f : Z.Domain S → ℂ}
    (hf : CompactSupportMod Z S f) : CompactSupportMod Z S (Q.translateFun Z S z f) := by
  obtain ⟨C, hC, hc⟩ := hf
  refine ⟨Q.translateDomain Z S z⁻¹ '' C, hC.image (continuous_translateDomain S Q z⁻¹), ?_⟩
  intro x hx
  have sub : Q.translateDomain Z S z '' Function.support (Q.translateFun Z S z f) ⊆
      Function.support f := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have h : Q.translateDomain Z S z x ∈ closure (Function.support f) :=
    closure_mono sub (image_closure_subset_closure_image (continuous_translateDomain S Q z)
      ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, t, he⟩ := hc _ h
  refine ⟨_, ⟨y, hy, rfl⟩, t, ?_⟩
  change Q.translatePoint S z.val (forgetHeight Z S x) = _ at he
  have h' := congrArg (Q.translatePoint S z.val⁻¹) he
  rw [← Q.translatePoint_mul, inv_mul_cancel, Q.translatePoint_one] at h'
  rw [h']
  refine Sigma.ext rfl (heq_of_eq ?_)
  change Q.atIndices S y.1 z.val⁻¹ * (Z.embedAt S y.1 t * y.2.val) =
    Z.embedAt S y.1 t * (Q.atIndices S y.1 z.val⁻¹ * y.2.val)
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  funext v
  exact ((Q.localCentre v.val).commute_onPoints (y.1 v) (Q.rationalAt v.val z.val⁻¹)
    (Z.embedAt S y.1 t v)).eq

/-- Rational central translations bounded outside the set of places preserve
the Hecke space, including both compact type bounds. -/
theorem hecke_translationInvariant : Q.TranslationInvariant Z S (hecke ζ S harch hZ K).space := by
  rintro z f ⟨ef, sf, cf, kf⟩
  refine ⟨?_, smooth_translate S Q z sf, compact_translate S Q z cf, ?_⟩
  · intro j x t
    let a : Z.domain S j := ⟨Z.embedAt S j t, hZ j t⟩
    change f ⟨j, shift S Q j z * (a * x)⟩ = _ * f ⟨j, shift S Q j z * x⟩
    rw [← mul_assoc, shift_comm, mul_assoc]
    exact ef j _ t
  · intro j
    obtain ⟨E, hE, he⟩ := kf j
    refine ⟨E, hE, ?_⟩
    intro x
    convert he (shift S Q j z * x) using 1
    funext p
    change f ⟨j, shift S Q j z * (p.1.val * x * p.2.val)⟩ = _
    rw [← mul_assoc, ← mul_assoc, shift_comm, mul_assoc p.1.val (shift S Q j z) x]

end GeometricTests

end Langlands.Stabilization.Geometric
