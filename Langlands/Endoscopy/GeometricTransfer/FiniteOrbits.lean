import Langlands.Endoscopy.GeometricTransfer.LocalParameters

/-! # Geometric distributions with finite rational orbit support -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Weighted Weighted.OrbitalGerm Langlands.GroupScheme HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances

universe u v w z

section
variable {G X Y : Type*} [Group G] (B : TwistedSpace G Y)

/-- The given set is contained in finitely many rational conjugacy classes. -/
def FiniteOrbits (O : Set Y) : Prop :=
  ∃ R : Set Y, R.Finite ∧ ∀ y ∈ O, ∃ r ∈ R, B.IsConjugate ⊤ r y

theorem FiniteOrbits.union {B : TwistedSpace G Y} {O N : Set Y}
    (hO : FiniteOrbits B O) (hN : FiniteOrbits B N) : FiniteOrbits B (O ∪ N) := by
  obtain ⟨R, hr, hc⟩ := hO
  obtain ⟨R', hr', hc'⟩ := hN
  refine ⟨R ∪ R', hr.union hr', ?_⟩
  rintro y (hy | hy)
  · obtain ⟨r, h, e⟩ := hc y hy
    exact ⟨r, Or.inl h, e⟩
  · obtain ⟨r, h, e⟩ := hc' y hy
    exact ⟨r, Or.inr h, e⟩

theorem finiteOrbits_preimage {T : Type*} {p : Y → T} {S : Set T} (hS : S.Finite)
    (h : ∀ c ∈ S, FiniteOrbits B (p ⁻¹' {c})) : FiniteOrbits B (p ⁻¹' S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨∅, finite_empty, fun _ hy => False.elim hy⟩
  | @insert c S _ _ ih =>
    rw [← singleton_union, preimage_union]
    exact (h c (mem_insert _ _)).union (ih fun d hd => h d (mem_insert_of_mem _ hd))

variable {A : Tests.{u,v}} (fn : A.Test →ₗ[ℂ] (X → ℂ)) (π : X → Y)

/-- Support read on a space of points downstairs. The raw test can have a central character. -/
def onSet (O : Set Y) : Submodule ℂ (Dist A) where
  carrier := {δ | ∀ f, (∀ x, π x ∈ O → fn f x = 0) → δ (A.classOf f) = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro a b ha hb f hf
    rw [LinearMap.add_apply, ha f hf, hb f hf, add_zero]
  smul_mem' := by
    intro c a ha f hf
    rw [LinearMap.smul_apply, ha f hf, smul_zero]

theorem onSet_mono {O N : Set Y} (h : O ⊆ N) : onSet fn π O ≤ onSet fn π N :=
  fun _ ha f hf => ha f fun x hx => hf x (h hx)

/-- Geometric distributions on the orbital quotient. -/
def geom : Submodule ℂ (Dist A) where
  carrier := {δ | ∃ O : Set Y, FiniteOrbits B O ∧ δ ∈ onSet fn π O}
  zero_mem' := ⟨∅, ⟨∅, finite_empty, fun _ hy => False.elim hy⟩, Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨O, hO, ha⟩ ⟨N, hN, hb⟩
    exact ⟨_, hO.union hN, Submodule.add_mem _
      (onSet_mono fn π subset_union_left ha) (onSet_mono fn π subset_union_right hb)⟩
  smul_mem' := by
    rintro c a ⟨O, hO, ha⟩
    exact ⟨O, hO, Submodule.smul_mem _ c ha⟩

variable {T : Type z} [TopologicalSpace T] (P : ClopenTests A X T)
    (p : Y → T)

theorem supported_eq_onSet (h : ∀ x, P.point x = p (π x)) (S : Set T) :
    P.supported S = onSet P.fn π (p ⁻¹' S) := by
  ext δ
  change (∀ f, (∀ x, P.point x ∈ S → P.fn f x = 0) → δ (A.classOf f) = 0) ↔
    ∀ f, (∀ x, π x ∈ p ⁻¹' S → P.fn f x = 0) → δ (A.classOf f) = 0
  simp only [h, mem_preimage]

theorem supported_le_geom (h : ∀ x, P.point x = p (π x)) {S : Set T}
    (hf : FiniteOrbits B (p ⁻¹' S)) : P.supported S ≤ geom B P.fn π := by
  rw [supported_eq_onSet π P p h]
  exact fun _ hδ => ⟨_, hf, hδ⟩

theorem geom_has_finite_support (h : ∀ x, P.point x = p (π x))
    (hinv : ∀ g y, p (B.conj g y) = p y) {δ : Dist A} (hδ : δ ∈ geom B P.fn π) :
    ∃ S : Set T, S.Finite ∧ δ ∈ P.supported S := by
  obtain ⟨O, ⟨R, hr, hc⟩, hO⟩ := hδ
  refine ⟨p '' R, hr.image p, ?_⟩
  rw [supported_eq_onSet π P p h]
  refine onSet_mono _ _ ?_ hO
  intro y hy
  obtain ⟨r, hR, g, _, rfl⟩ := hc y hy
  exact ⟨r, hR, (hinv g r).symm⟩

theorem geom_eq_iSup [ZeroDimensionalSpace T] [T2Space T]
    (h : ∀ x, P.point x = p (π x)) (hinv : ∀ g y, p (B.conj g y) = p y)
    (hf : ∀ c, FiniteOrbits B (p ⁻¹' {c})) :
    geom B P.fn π = ⨆ c, geometricAt A (classFilter P.index c) := by
  apply le_antisymm
  · intro δ hδ
    obtain ⟨S, hs, hS⟩ := geom_has_finite_support B π P p h hinv hδ
    rw [P.supported_eq_sum hs] at hS
    exact (iSup_le fun c => iSup_le fun _ => le_iSup
      (fun d => geometricAt A (classFilter P.index d)) c) hS
  apply iSup_le
  intro c
  have hc := supported_le_geom B π P p h (hf c)
  simpa only [P.supported_eq_sum (finite_singleton c), iSup_singleton] using hc

end

open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

def sourceGeom (A : SourceSpace F) : Submodule ℂ (Dist A.tests) :=
  geom (A := A.tests) (rationalTwist A.α)
    (schwartzBruhatSubmodule (rationalPoints A.G)).subtype id

def stableGeom (Y : StableSpace F) : Submodule ℂ (Dist Y.tests) :=
  geom (A := Y.tests) (rationalTwist Y.θ) (Y.E.testSpace Y.S.χ).subtype Y.E.project

variable {T : Type z} [TopologicalSpace T]

theorem sourceGeom_support (A : SourceSpace F) (P : OrbitParameter A.α T)
    {δ : Dist A.tests} (hδ : δ ∈ sourceGeom A) :
    ∃ S : Set T, S.Finite ∧ δ ∈ (sourceTests A.d P).supported S :=
  geom_has_finite_support (rationalTwist A.α) id (sourceTests A.d P) P.value
    (fun _ => rfl) P.invariant hδ

theorem stable_supported_le (Y : StableSpace F) (Q : StableParameter Y.E T)
    {S : Set T} (h : FiniteOrbits (rationalTwist Y.θ) (Q.value ⁻¹' S)) :
    (stableTests Y.s Q).supported S ≤ stableGeom Y :=
  supported_le_geom _ Y.E.project _ Q.value (fun _ => rfl) h

end Langlands.Endoscopy.GeometricTransfer
