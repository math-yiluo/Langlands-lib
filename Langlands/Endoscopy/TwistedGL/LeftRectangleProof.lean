import Langlands.Endoscopy.TwistedGL.LeftRectangleStatement
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Endoscopy.TwistedGL.RowQuotientProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-! # The left rectangle of the twisted standard-module diagram

The upper arrow is the pinned transport of the reordering value. The lower arrow is the
pinned transport of the row quotient: composed with the transported row embedding it is the
pinned transport of the block-diagonal normalized value, and uniqueness of that value
together with injectivity of the transported embedding determines it. -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v z

/-- A map with a named target that is a normalized value is unique. -/
theorem IsNormalizedTo.unique {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n : ℕ} {B D : BlockShape n} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData D} {t : Fin D.length → ℂ}
    {A A' : InducedMap F.canonicalTopologicalData B π s τ t}
    (h : IsNormalizedTo.{u,v} F ψ ν σ A) (h' : IsNormalizedTo.{u,v} F ψ ν σ A') : A = A' := by
  obtain ⟨hD, hπ, hs, R, hR, rfl⟩ := h
  obtain ⟨hD', hπ', hs', R', hR', rfl⟩ := h'
  rw [hR.unique hR']

/-- Two maps whose composites with a fixed injection are normalized values with the same
named target are equal. -/
theorem IsNormalizedTo.unique_comp {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n : ℕ} {B C D : BlockShape n} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    {κ : Blocks.{u,max u v} F.canonicalTopologicalData C} {w : Fin C.length → ℂ}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData D} {t : Fin D.length → ℂ}
    {j : InducedMap F.canonicalTopologicalData C κ w τ t} (hj : Function.Injective j)
    {q q' : InducedMap F.canonicalTopologicalData B π s κ w}
    (h : IsNormalizedTo.{u,v} F ψ ν σ (Representation.IntertwiningMap.comp j q))
    (h' : IsNormalizedTo.{u,v} F ψ ν σ (Representation.IntertwiningMap.comp j q')) :
    q = q' := by
  have he := IsNormalizedTo.unique h h'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun he x
  change j (q x) = j (q' x) at hx
  exact hj hx

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type z} [Field K]
    [Algebra K F.Carrier] {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {n : ℕ} {B D E : BlockShape n} {π : Blocks.{u,v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} {ρ : Blocks.{u,v} F.canonicalTopologicalData E}
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} {w : Fin E.length → ℂ}

theorem PinnedPullback.transport_apply (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (A : InducedMap F.canonicalTopologicalData B π s τ t)
    (x : induced F.canonicalTopologicalData B.reverse (thetaBlocks F c hc hcont B π)
      (thetaParameter s)) :
    PinnedPullback.transport P Q A x = Q.equiv (A (P.equiv.symm x)) :=
  rfl

theorem PinnedPullback.transport_apply_equiv (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (A : InducedMap F.canonicalTopologicalData B π s τ t)
    (f : induced F.canonicalTopologicalData B π s) :
    PinnedPullback.transport P Q A (P.equiv f) = Q.equiv (A f) := by
  rw [PinnedPullback.transport_apply, Representation.Equiv.symm_apply_apply]

theorem PinnedPullback.transport_injective (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) {A : InducedMap F.canonicalTopologicalData B π s τ t}
    (hA : Function.Injective A) : Function.Injective (PinnedPullback.transport P Q A) := by
  intro x y hxy
  rw [PinnedPullback.transport_apply, PinnedPullback.transport_apply] at hxy
  exact P.equiv.symm.injective (hA (Q.equiv.injective hxy))

theorem PinnedPullback.transport_surjective (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) {A : InducedMap F.canonicalTopologicalData B π s τ t}
    (hA : Function.Surjective A) : Function.Surjective (PinnedPullback.transport P Q A) := by
  intro y
  obtain ⟨x, hx⟩ := hA (Q.equiv.symm y)
  refine ⟨P.equiv x, ?_⟩
  rw [PinnedPullback.transport_apply_equiv, hx, Representation.Equiv.apply_symm_apply]

/-- A map that agrees with `A` through the pinned pullbacks is its transport. -/
theorem PinnedPullback.eq_transport (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (A : InducedMap F.canonicalTopologicalData B π s τ t)
    (M : InducedMap F.canonicalTopologicalData B.reverse (thetaBlocks F c hc hcont B π)
      (thetaParameter s) (thetaBlocks F c hc hcont D τ) (thetaParameter t))
    (hM : ∀ f, M (P.equiv.toLinearEquiv f) = Q.equiv.toLinearEquiv (A f)) :
    M = PinnedPullback.transport P Q A := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change M x = PinnedPullback.transport P Q A x
  have h := hM (P.equiv.symm x)
  change M (P.equiv (P.equiv.symm x)) = Q.equiv (A (P.equiv.symm x)) at h
  rw [Representation.Equiv.apply_symm_apply] at h
  rw [h, PinnedPullback.transport_apply]

/-- Transport is compatible with composition. -/
theorem PinnedPullback.transport_comp (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (R : PinnedPullback F c hc hcont E ρ w)
    (A : InducedMap F.canonicalTopologicalData B π s τ t)
    (A' : InducedMap F.canonicalTopologicalData D τ t ρ w) :
    PinnedPullback.transport P R (Representation.IntertwiningMap.comp A' A) =
      Representation.IntertwiningMap.comp (PinnedPullback.transport Q R A')
        (PinnedPullback.transport P Q A) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change PinnedPullback.transport P R (Representation.IntertwiningMap.comp A' A) x =
    PinnedPullback.transport Q R A' (PinnedPullback.transport P Q A x)
  rw [PinnedPullback.transport_apply, PinnedPullback.transport_apply,
    PinnedPullback.transport_apply, Representation.Equiv.symm_apply_apply]
  rfl

end Transport

/-- The left rectangle for arbitrary inducing data: a normalized value `A` with named
target, on irreducible admissible tempered blocks, and a surjection `q` followed by an
injection `j` whose composite is the normalized value for `σ`. -/
theorem leftRectangle_of {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B D : BlockShape n) (κ : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (π : Blocks.{u,max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (r σ : Equiv.Perm (Fin D.length)) (A : ReorderingMap.{u,v} F D π s r)
    (q : InducedMap F.canonicalTopologicalData D π s κ 0)
    (j : InducedMap F.canonicalTopologicalData B κ 0 (permutedBlocks σ π)
      (permutedParameter (B := D) σ s))
    (hψ : ∀ x, ψ (c x) = ψ x)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (hA : IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D r⁻¹) r A)
    (hq : Function.Surjective q) (hj : Function.Injective j)
    (hjq : IsNormalizedValue.{u,v} F ψ ν σ π s (Representation.IntertwiningMap.comp j q)) :
    LeftRectangle.{u,v,z} F c hc hcont ψ ν B D κ π s r σ A q j := by
  intro P₂ P₁ P P₃
  let := F.canonicalTopologicalData.topology
  obtain ⟨Aθ₀, hAθ₀, hAθ₀P⟩ := pinnedValue.{u,v,z} F c hc hcont ψ ν
    (B := permutedShape D r⁻¹) (D := D) r A hψ (fun i => hπ (r⁻¹⁻¹ i)) hA
  have hjqTo : IsNormalizedTo.{u,v} F ψ ν σ (Representation.IntertwiningMap.comp j q) :=
    ⟨rfl, HEq.rfl, HEq.rfl, _, hjq, rfl⟩
  obtain ⟨Mθ, hMθ, hMθP⟩ := pinnedValue.{u,v,z} F c hc hcont ψ ν (B := D)
    (D := permutedShape D σ) σ (Representation.IntertwiningMap.comp j q) hψ hπ hjqTo
  intro jθ upper lower
  let qθ₀ := PinnedPullback.transport.{u,max u v,z} P₁ P q
  have key : Representation.IntertwiningMap.comp jθ qθ₀ = Mθ :=
    ((PinnedPullback.eq_transport P₁ P₃ _ Mθ (hMθP P₁ P₃)).trans
      (PinnedPullback.transport_comp P₁ P P₃ q j)).symm
  have hjθ : Function.Injective jθ := PinnedPullback.transport_injective P P₃ hj
  have hlower₀ : lower qθ₀ := by
    have h : IsNormalizedTo.{u,v} F ψ ν (B := D.reverse) (thetaWeyl σ)
        (Representation.IntertwiningMap.comp jθ qθ₀) := by
      rw [key]
      exact hMθ
    exact h
  have hupper_unique : ∀ Aθ, upper Aθ → Aθ = Aθ₀ := fun Aθ h =>
    IsNormalizedTo.unique.{u,v} h hAθ₀
  have hlower_unique : ∀ qθ, lower qθ → qθ = qθ₀ := fun qθ h =>
    IsNormalizedTo.unique_comp.{u,v} hjθ h hlower₀
  refine ⟨⟨Aθ₀, hAθ₀, hupper_unique⟩, ⟨qθ₀, hlower₀, hlower_unique⟩, hjθ, ?_⟩
  intro Aθ hAθ qθ hqθ
  rw [hupper_unique Aθ hAθ, hlower_unique qθ hqθ]
  have hA₀ : ∀ f, Aθ₀ (P₂.equiv.toLinearEquiv f) = P₁.equiv.toLinearEquiv (A f) :=
    hAθ₀P P₂ P₁
  have hq₀ : ∀ f, qθ₀ (P₁.equiv.toLinearEquiv f) = P.equiv.toLinearEquiv (q f) :=
    fun f => PinnedPullback.transport_apply_equiv P₁ P q f
  refine ⟨PinnedPullback.transport_surjective P₁ P hq, hA₀, hq₀, fun f => ?_⟩
  rw [hA₀, hq₀]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
/-- AGIKMS Theorem 3.4.2, left rectangle on pinned induced sections. -/
theorem leftRectangle : LeftRectangleStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n B S δ v₀ Q r hψ hδ hv hQ A hA
  let := F.canonicalTopologicalData.topology
  obtain ⟨-, hrow⟩ := rowQuotientFactorization.{u,v} F ψ ν B S δ (rowReversals B S) v₀ hδ hv
  obtain ⟨hq, hj, hjq⟩ := hrow Q hQ 0
  obtain ⟨R, hR, hAR⟩ := hA
  refine leftRectangle_of.{u,v,z} F c hc hcont ψ ν B (B.flatten S) _ _ _ r _ A _ _ hψ
    (fun k => hδ _ _) ⟨permutedShape_undoSort (B.flatten S) r,
      permutedBlocks_undoSort_heq F.canonicalTopologicalData (B.flatten S) r _,
      heq_of_eq (permutedParameter_undoSort (B.flatten S) r _), R, hR, hAR⟩ hq hj hjq

section Factorization

open Geometric

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type z} [Field K]
    [Algebra K F.Carrier] {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n : ℕ} {B D : BlockShape n}

set_option maxHeartbeats 800000

section Transport

variable {π : Blocks.{u,v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,v} F.canonicalTopologicalData D} {s : Fin B.length → ℂ}
    {t : Fin D.length → ℂ} (P : PinnedPullback F c hc hcont B π s)
    (Q : PinnedPullback F c hc hcont D τ t) (A : InducedMap F.canonicalTopologicalData B π s τ t)

/-- The conjugated operator on a section pulled back from the source. -/
theorem PinnedPullback.transport_equiv (f : induced F.canonicalTopologicalData B π s) :
    P.transport Q A (P.equiv.toLinearEquiv f) = Q.equiv.toLinearEquiv (A f) := by
  change Q.equiv.toLinearEquiv (A (P.equiv.toLinearEquiv.symm (P.equiv.toLinearEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

end Transport

section Normalization

variable {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData D} {s : Fin B.length → ℂ}
    {t : Fin D.length → ℂ} {σ : Equiv.Perm (Fin B.length)}
    {A A' : InducedMap F.canonicalTopologicalData B π s τ t}

/-- Pinned transport realizes the normalized value for the reflected permutation. -/
theorem IsNormalizedTo.transport (hA : IsNormalizedTo.{u,v} F ψ ν (B := B) (D := D) σ A)
    (hψ : ∀ x, ψ (c x) = ψ x)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (P : PinnedPullback F c hc hcont B π s) (Q : PinnedPullback F c hc hcont D τ t) :
    IsNormalizedTo.{u,v} F ψ ν (B := B.reverse) (thetaWeyl σ) (P.transport Q A) := by
  obtain ⟨U, hU, he⟩ := pinnedValue.{u,v,z} F c hc hcont ψ ν (B := B) (D := D) σ A hψ hπ hA
  suffices P.transport Q A = U by rwa [this]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := P.equiv.toLinearEquiv.surjective x
  exact (P.transport_equiv Q A f).trans (he P Q f).symm

end Normalization

set_option maxHeartbeats 2000000 in
/-- The left rectangle for any image factorization of the second normalized value. -/
theorem leftRectangle_of_factorization
    {κ : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData D} {s : Fin D.length → ℂ}
    {r σ : Equiv.Perm (Fin D.length)} (A : ReorderingMap.{u,v} F D π s r)
    (q : InducedMap F.canonicalTopologicalData D π s κ 0)
    (j : InducedMap F.canonicalTopologicalData B κ 0 (permutedBlocks σ π)
      (permutedParameter (B := D) σ s))
    (hψ : ∀ x, ψ (c x) = ψ x)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (hA : IsReorderingValue.{u,v} F D π s r ψ ν A)
    (hq : Function.Surjective q) (hj : Function.Injective j)
    (hjq : letI := F.canonicalTopologicalData.topology
      IsNormalizedValue.{u,v} F ψ ν σ π s (Representation.IntertwiningMap.comp j q)) :
    LeftRectangle.{u,v,z} F c hc hcont ψ ν B D κ π s r σ A q j := by
  intro P₂ P₁ P P₃ jθ upper lower
  let T := F.canonicalTopologicalData
  let := T.topology
  let E := permutedShape D r⁻¹
  let Z := permutedShape D σ
  have hA' : IsNormalizedTo.{u,v} F ψ ν (B := E) (D := D) r A := by
    obtain ⟨U, hU, he⟩ := hA
    exact ⟨permutedShape_undoSort D r, permutedBlocks_undoSort_heq T D r π,
      heq_of_eq (permutedParameter_undoSort D r s), U, hU, he⟩
  have hjq' : IsNormalizedTo.{u,v} F ψ ν (B := D) (D := Z) σ (j.comp q) :=
    ⟨rfl, HEq.rfl, HEq.rfl, j.comp q, hjq, rfl⟩
  have hu : upper (P₂.transport P₁ A) :=
    hA'.transport hψ (fun i => hπ ((r⁻¹)⁻¹ i)) P₂ P₁
  have hl : lower (P₁.transport P q) := by
    have h := hjq'.transport hψ hπ P₁ P₃
    rw [P₁.transport_comp P P₃ q j] at h
    exact h
  have hinj : Function.Injective jθ := P.transport_injective P₃ hj
  have uniqueUpper : ∃! U, upper U :=
    ⟨_, hu, fun _ h => IsNormalizedTo.unique h hu⟩
  have uniqueLower : ∃! V, lower V := by
    refine ⟨_, hl, ?_⟩
    intro V hV
    have he : jθ.comp V = jθ.comp (P₁.transport P q) := IsNormalizedTo.unique hV hl
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact hinj (congrArg (fun a => a x) he)
  refine ⟨uniqueUpper, uniqueLower, hinj, ?_⟩
  intro U hU V hV
  rw [uniqueUpper.unique hU hu, uniqueLower.unique hV hl]
  refine ⟨P₁.transport_surjective P hq, P₂.transport_equiv P₁ A, P₁.transport_equiv P q, ?_⟩
  intro f
  rw [P₂.transport_equiv, P₁.transport_equiv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- Both normalized arrows, the two squares and their composite on the induced row images. -/
theorem leftRectangle_via_factorization : LeftRectangleStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n B S δ v₀ Q r hψ hδ hv hQ A hA
  obtain ⟨hq, hj, hjq⟩ :=
    (rowQuotientFactorization.{u,v} F ψ ν B S δ (rowReversals B S) v₀ hδ hv).2 Q hQ 0
  exact leftRectangle_of_factorization.{u,v,z} (B := B) (D := B.flatten S)
    (σ := blockDiagonalPermutation B S (rowReversals B S)) A
    (rowQuotient.{u,v} F B S δ (rowReversals B S) v₀ Q 0)
    (rowEmbedding.{u,v} F B S δ (rowReversals B S) v₀ Q 0) hψ
    (fun i => hδ ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2)
    hA hq hj hjq

end Factorization

end Langlands.Endoscopy.TwistedGL
