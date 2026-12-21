import Langlands.Endoscopy.GeometricTransfer.FiniteOrbits
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Support over a semisimple set in a twisted group -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Weighted.OrbitalGerm Langlands.GroupScheme HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances

universe u z

section
variable {G X : Type*} [Group G] (B : TwistedSpace G X)

theorem conj_left (g v : G) (s : X) :
    B.conj g (B.left v s) = B.left (g⁻¹ * v * g) (B.conj g s) := by
  simp only [TwistedSpace.conj, B.commute, ← B.mul_left, mul_inv_cancel_right]

theorem centralizer_conj {s : X} {v : G} (hv : v ∈ B.centralizer s) (g : G) :
    g⁻¹ * v * g ∈ B.centralizer (B.conj g s) := by
  change B.conj (g⁻¹ * v * g) (B.conj g s) = B.conj g s
  change B.conj v s = s at hv
  rw [← B.conj_mul, ← mul_assoc, mul_inv_cancel_left, B.conj_mul, hv]

end

section
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Unipotence tested on the matrices of every finite-dimensional algebraic representation. -/
def unipotentPoint (x : rationalPoints G) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
    IsNilpotent ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1)

private theorem nilpotent_conjugate {R : Type*} [Ring R] (a : Rˣ) {b : R}
    (hb : IsNilpotent (b - 1)) : IsNilpotent ((a : R) * b * (↑a⁻¹ : R) - 1) := by
  obtain ⟨n, hn⟩ := hb
  have hp (k : ℕ) :
      ((a : R) * b * (↑a⁻¹ : R) - 1) ^ k = (a : R) * (b - 1) ^ k * (↑a⁻¹ : R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      have h : (a : R) * b * (↑a⁻¹ : R) - 1 = (a : R) * (b - 1) * (↑a⁻¹ : R) := by
        rw [mul_sub, mul_one, sub_mul, Units.mul_inv]
      rw [h]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  exact ⟨n, by rw [hp, hn, mul_zero, zero_mul]⟩

theorem unipotentPoint.conj {x : rationalPoints G} (hx : unipotentPoint x)
    (g : rationalPoints G) : unipotentPoint (g * x * g⁻¹) := by
  intro n ρ
  rw [map_mul, map_mul, map_inv]
  exact nilpotent_conjugate (ρ.rationalMatrix g) (hx n ρ)

variable (α : G ≅ G)

/-- Points having a commuting decomposition with semisimple part in `O`. -/
def overSemisimple (O : Set (rationalPoints G)) : Set (rationalPoints G) :=
  {x | ∃ s ∈ O, TwistedSemisimple α s ∧ ∃ v ∈ (rationalTwist α).centralizer s,
    unipotentPoint v ∧ (rationalTwist α).left v s = x}

theorem overSemisimple_empty : overSemisimple α ∅ = ∅ := by
  ext x
  simp [overSemisimple]

theorem overSemisimple_union (O N : Set (rationalPoints G)) :
    overSemisimple α (O ∪ N) = overSemisimple α O ∪ overSemisimple α N := by
  ext x
  constructor
  · rintro ⟨s, hs | hs, h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, Or.inl hs, h⟩
    · exact ⟨s, Or.inr hs, h⟩

/-- Rational representatives for the semisimple set and, at each representative,
for the conjugacy classes of unipotent elements of its centralizer. -/
structure OrbitRepresentatives (O : Set (rationalPoints G)) where
  reps : Set (rationalPoints G)
  finite : reps.Finite
  inside : reps ⊆ O
  semisimple : ∀ s ∈ O, TwistedSemisimple α s
  covers : ∀ s ∈ O, ∃ r ∈ reps, (rationalTwist α).IsConjugate ⊤ r s
  unipotents : rationalPoints G → Set (rationalPoints G)
  finite_unipotents : ∀ r ∈ reps, (unipotents r).Finite
  represents : ∀ r ∈ reps, ∀ u ∈ (rationalTwist α).centralizer r, unipotentPoint u →
    ∃ v ∈ unipotents r, ∃ g ∈ (rationalTwist α).centralizer r, g⁻¹ * v * g = u

variable {α}

theorem OrbitRepresentatives.finiteOrbits {O : Set (rationalPoints G)}
    (R : OrbitRepresentatives α O) : FiniteOrbits (rationalTwist α) (overSemisimple α O) := by
  let B := rationalTwist α
  let points (r : rationalPoints G) := (fun v => B.left v r) '' R.unipotents r
  refine ⟨⋃ r ∈ R.reps, points r, R.finite.biUnion
    (fun r hr => (R.finite_unipotents r hr).image _), ?_⟩
  rintro _ ⟨s, hs, _, u, hu, huni, rfl⟩
  obtain ⟨r, hr, x, _, rfl⟩ := R.covers s hs
  have hc : x * u * x⁻¹ ∈ B.centralizer r := by
    have h := centralizer_conj B hu x⁻¹
    rw [inv_inv, ← B.conj_mul, mul_inv_cancel] at h
    simpa only [TwistedSpace.conj, inv_one, B.one_left, B.right_one] using h
  obtain ⟨v, hv, g, hg, he⟩ := R.represents r hr _ hc (huni.conj x)
  refine ⟨B.left v r, mem_iUnion₂.mpr ⟨r, hr, v, hv, rfl⟩,
    g * x, Subgroup.mem_top _, ?_⟩
  change B.conj g r = r at hg
  rw [B.conj_mul, conj_left, hg, he, conj_left]
  simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  rfl

variable {T : Type z} (α) (p : rationalPoints G → T)

/-- Existence of a rational Jordan decomposition and constancy of the parameter
when the commuting unipotent component is removed. -/
structure JordanParameter : Prop where
  decomposes : ∀ x, x ∈ overSemisimple α univ
  constant : ∀ s, TwistedSemisimple α s → ∀ v ∈ (rationalTwist α).centralizer s,
    unipotentPoint v → p ((rationalTwist α).left v s) = p s

variable {α p}

theorem JordanParameter.preimage (h : JordanParameter α p)
    {O : Set (rationalPoints G)} {S : Set T}
    (ho : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ p s ∈ S)) :
    p ⁻¹' S = overSemisimple α O := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, _, hs, v, hv, hu, rfl⟩ := h.decomposes x
    exact ⟨s, (ho s hs).mpr ((h.constant s hs v hv hu) ▸ (show p _ ∈ S from hx)),
      hs, v, hv, hu, rfl⟩
  · rintro ⟨s, hO, hs, v, hv, hu, rfl⟩
    rw [mem_preimage, h.constant s hs v hv hu]
    exact (ho s hs).mp hO

theorem JordanParameter.finiteOrbits (h : JordanParameter α p)
    {O : Set (rationalPoints G)} {S : Set T} (R : OrbitRepresentatives α O)
    (ho : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ p s ∈ S)) :
    FiniteOrbits (rationalTwist α) (p ⁻¹' S) := by
  rw [h.preimage ho]
  exact R.finiteOrbits

end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : SourceSpace F) (Y : StableSpace F)
    {T : Type z} [TopologicalSpace T] {S : Set T}

/-- The geometric distributions supported over a semisimple set. -/
def sourceOver (O : Set (rationalPoints A.G)) : Submodule ℂ (Dist A.tests) :=
  sourceGeom A ⊓ onSet (A := A.tests) (schwartzBruhatSubmodule (rationalPoints A.G)).subtype
    id (overSemisimple A.α O)

/-- Support is prescribed downstairs before pulling back along the central projection. -/
def stableOver (O : Set (rationalPoints Y.H)) : Submodule ℂ (Dist Y.tests) :=
  stableGeom Y ⊓ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype
    Y.E.project (overSemisimple Y.θ O)

theorem sourceOver_eq (P : OrbitParameter A.α T) (h : JordanParameter A.α P.value)
    {O : Set (rationalPoints A.G)} (R : OrbitRepresentatives A.α O)
    (ho : ∀ s, TwistedSemisimple A.α s → (s ∈ O ↔ P.value s ∈ S)) :
    sourceOver A O = (sourceTests A.d P).supported S := by
  have he := supported_eq_onSet id (sourceTests A.d P) P.value (fun _ => rfl) S
  rw [h.preimage ho] at he
  have hl : (sourceTests A.d P).supported S ≤ sourceGeom A :=
    supported_le_geom _ id _ P.value (fun _ => rfl) (h.finiteOrbits R ho)
  exact (congrArg (sourceGeom A ⊓ ·) he.symm).trans (inf_eq_right.mpr hl)

theorem stableOver_eq (Q : StableParameter Y.E T) (h : JordanParameter Y.θ Q.value)
    {O : Set (rationalPoints Y.H)} (R : OrbitRepresentatives Y.θ O)
    (ho : ∀ s, TwistedSemisimple Y.θ s → (s ∈ O ↔ Q.value s ∈ S)) :
    stableOver Y O = (stableTests Y.s Q).supported S := by
  have he := supported_eq_onSet Y.E.project (stableTests Y.s Q) Q.value (fun _ => rfl) S
  rw [h.preimage ho] at he
  exact (congrArg (stableGeom Y ⊓ ·) he.symm).trans
    (inf_eq_right.mpr (stable_supported_le Y Q (h.finiteOrbits R ho)))

theorem stableOver_empty : stableOver Y ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro δ hδ
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective x
  exact hδ.2 f (fun _ hx => by rw [overSemisimple_empty] at hx; exact hx.elim)

end
end Langlands.Endoscopy.GeometricTransfer
