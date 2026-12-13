import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning
import Langlands.Representation.Jacquet.Coinvariants

/-! # Whittaker coefficients of images of coinvariant relations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic

universe u v

section Relations

variable {G X V : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V]

/-- Every coinvariant relation of a subgroup `N` is a combination of the relations
`ρ n y - y` for finitely many elements `n` of `N`. -/
theorem exists_finset_of_mem_relations (ρ : Representation ℂ G V) (N : Subgroup G) {x : V}
    (hx : x ∈ Jacquet.relations ρ N) :
    ∃ F : Finset G, (∀ n ∈ F, n ∈ N) ∧
      x ∈ Submodule.span ℂ {w | ∃ n ∈ F, ∃ y, w = ρ n y - y} := by
  classical
  rw [Jacquet.relations_eq_span] at hx
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose f hf using fun w : T => hT w.2
  refine ⟨Finset.univ.image (fun w : T => ((f w).1 : G)), ?_, ?_⟩
  · intro n hn
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hn
    exact (f w).1.2
  · refine Submodule.span_mono ?_ hxT
    intro w hw
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨w, hw⟩), (f ⟨w, hw⟩).2,
      (hf ⟨w, hw⟩).symm⟩

/-- A linear map `T` into functions on `X` that intertwines `ρ` with right translation through
`j` carries the span of the relations `ρ n y - y`, `n ∈ F`, into the span of the functions
`R(j n) (T y) - T y`, `n ∈ F`. -/
theorem map_mem_span_rightTranslation_sub (ρ : Representation ℂ G V) (j : G →* X)
    (T : V →ₗ[ℂ] (X → ℂ))
    (hT : ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ X (j g) (T x))
    (F : Set G) {x : V} (hx : x ∈ Submodule.span ℂ {w | ∃ n ∈ F, ∃ y, w = ρ n y - y}) :
    T x ∈ Submodule.span ℂ
      {φ | ∃ n ∈ F, ∃ y, φ = Whittaker.rightTranslation ℂ X (j n) (T y) - T y} := by
  have h1 : T x ∈ (Submodule.span ℂ {w | ∃ n ∈ F, ∃ y, w = ρ n y - y}).map T :=
    Submodule.mem_map_of_mem hx
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro φ ⟨w, ⟨n, hn, y, rfl⟩, rfl⟩
  exact ⟨n, hn, y, by rw [map_sub, hT]⟩

end Relations

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hc hl hlrat hψ hψK in
/-- Let `S` be a set of continuous functions left invariant under `s` whose Whittaker
coefficients vanish at a point `g`. Then the Whittaker coefficient of every function in the span
of `S` vanishes at `g`. -/
theorem borelWhittakerCoefficient_apply_eq_zero_of_mem_span {S : Set (E → ℂ)}
    (hS : S ⊆ continuousRationalInvariantFunctions s) {g : E}
    (hS0 : ∀ φ ∈ S, borelWhittakerCoefficient U ψ φ g = 0) {φ : E → ℂ}
    (hφ : φ ∈ Submodule.span ℂ S) :
    borelWhittakerCoefficient U ψ φ g = 0 := by
  have hle : Submodule.span ℂ S ≤ continuousRationalInvariantFunctions s :=
    Submodule.span_le.mpr hS
  induction hφ using Submodule.span_induction with
  | mem x hx => exact hS0 x hx
  | zero =>
    have h0 := congrFun (borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK
      (zero_mem (continuousRationalInvariantFunctions s)) 0) g
    rwa [zero_smul, zero_smul] at h0
  | add x y hx hy ihx ihy =>
    rw [borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (hle hx) (hle hy), Pi.add_apply,
      ihx, ihy, add_zero]
  | smul a x hx ihx =>
    rw [borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK (hle hx), Pi.smul_apply, ihx,
      smul_zero]

include hc hl hlrat hψ hψK in
/-- The Whittaker coefficient is subtractive on continuous functions left invariant under `s`. -/
theorem borelWhittakerCoefficient_sub {φ₁ φ₂ : E → ℂ}
    (h₁ : φ₁ ∈ continuousRationalInvariantFunctions s)
    (h₂ : φ₂ ∈ continuousRationalInvariantFunctions s) :
    borelWhittakerCoefficient U ψ (φ₁ - φ₂) =
      borelWhittakerCoefficient U ψ φ₁ - borelWhittakerCoefficient U ψ φ₂ := by
  have h := borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (sub_mem h₁ h₂) h₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [NumberField K] [CompactSpace (AdeleQuotient K)] in
/-- Right translation preserves continuity and left invariance under `s`. -/
theorem rightTranslation_mem_continuousRationalInvariantFunctions {φ : E → ℂ}
    (hφ : φ ∈ continuousRationalInvariantFunctions s) (e : E) :
    Whittaker.rightTranslation ℂ E e φ ∈ continuousRationalInvariantFunctions s := by
  refine ⟨hφ.1.comp (continuous_id.mul continuous_const), fun γ x => ?_⟩
  change φ (s γ * x * e) = φ (x * e)
  rw [mul_assoc, hφ.2]

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

include hc hl hlrat hψ hψK in
/-- **Whittaker coefficients kill images of coinvariant relations.** Let `T` be a linear map from
a representation `ρ` of `G` to continuous functions on `E` left invariant under `s`, intertwining
`ρ` with right translation through `j : G →* E`. For every relation `x` of a subgroup `N` there
is a finite set `F ⊆ N` such that the Whittaker coefficient of `T x` vanishes at every point `g`
at which right translation by `j n`, `n ∈ F`, does not change the Whittaker coefficient of
continuous functions left invariant under `s`. -/
theorem exists_finset_borelWhittakerCoefficient_eq_zero (ρ : Representation ℂ G V)
    (j : G →* E) (T : V →ₗ[ℂ] (E → ℂ))
    (hT : ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ E (j g) (T x))
    (hTs : ∀ x, T x ∈ continuousRationalInvariantFunctions s)
    (N : Subgroup G) {x : V} (hx : x ∈ Jacquet.relations ρ N) :
    ∃ F : Finset G, (∀ n ∈ F, n ∈ N) ∧ ∀ g : E,
      (∀ n ∈ F, ∀ φ ∈ continuousRationalInvariantFunctions s,
        borelWhittakerCoefficient U ψ (Whittaker.rightTranslation ℂ E (j n) φ) g =
          borelWhittakerCoefficient U ψ φ g) →
      borelWhittakerCoefficient U ψ (T x) g = 0 := by
  obtain ⟨F, hFN, hxF⟩ := exists_finset_of_mem_relations ρ N hx
  refine ⟨F, hFN, fun g hg => ?_⟩
  have hTx := map_mem_span_rightTranslation_sub ρ j T hT (F : Set G) hxF
  refine borelWhittakerCoefficient_apply_eq_zero_of_mem_span U l hc hl hlrat ψ hψ hψK ?_ ?_ hTx
  · rintro φ ⟨n, -, y, rfl⟩
    exact sub_mem (rightTranslation_mem_continuousRationalInvariantFunctions (hTs y) _) (hTs y)
  · rintro φ ⟨n, hn, y, rfl⟩
    have hR := rightTranslation_mem_continuousRationalInvariantFunctions (s := s) (hTs y) (j n)
    rw [borelWhittakerCoefficient_sub U l hc hl hlrat ψ hψ hψK hR (hTs y), Pi.sub_apply,
      hg n hn _ (hTs y), sub_self]

end Cover

end Langlands.KazhdanPatterson
