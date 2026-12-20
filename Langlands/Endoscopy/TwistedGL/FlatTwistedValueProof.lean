import Langlands.Endoscopy.TwistedGL.FlatTwistedValueStatement
import Langlands.Endoscopy.TwistedGL.EqualInversionShiftProof
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Endoscopy.TwistedGL.TopBijectionProof
import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-! # The upper twisted operator is constant in the compact model -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining

universe u v z

section CompactTransport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N}

/-- Compact transports compose. -/
theorem extendParameterEquiv_comp_apply (π : Blocks.{u,v} T B) (a b d : Fin B.length → ℂ)
    (f : induced T B π a) :
    extendParameterEquiv π b d (extendParameterEquiv π a b f) = extendParameterEquiv π a d f :=
  compactRestriction_injective d (by simp only [compactRestriction_extendParameterEquiv])

/-- Compact transport to the same parameter is the identity. -/
theorem extendParameterEquiv_self_apply (π : Blocks.{u,v} T B) (a : Fin B.length → ℂ)
    (f : induced T B π a) : extendParameterEquiv π a a f = f :=
  compactRestriction_injective a (by simp only [compactRestriction_extendParameterEquiv])

/-- The inverse of a compact transport is the transport back. -/
theorem extendParameterEquiv_symm_apply (π : Blocks.{u,v} T B) (a b : Fin B.length → ℂ)
    (f : induced T B π b) :
    (extendParameterEquiv π a b).symm f = extendParameterEquiv π b a f := by
  apply (extendParameterEquiv π a b).injective
  rw [LinearEquiv.apply_symm_apply, extendParameterEquiv_comp_apply,
    extendParameterEquiv_self_apply]

/-- Induced block maps commute with compact transport. -/
theorem induceBlocks_extendParameterEquiv {π' π : Blocks.{u,v} T B}
    (e : BlockEquivalences T B π' π) (a b : Fin B.length → ℂ) (f : induced T B π' a) :
    induceBlocks T B π' π e b (extendParameterEquiv π' a b f) =
      extendParameterEquiv π a b (induceBlocks T B π' π e a f) := by
  apply compactRestriction_injective b
  rw [compactRestriction_extendParameterEquiv]
  change compactRestriction (inducedBlockMap _ b _) = compactRestriction (inducedBlockMap _ a _)
  rw [compactRestriction_inducedBlockMap, compactRestriction_inducedBlockMap,
    compactRestriction_extendParameterEquiv]

/-- Casts along equal data commute with compact transport. -/
theorem inducedCast_extendParameterEquiv {D : BlockShape N} (h : B = D)
    {ρ : Blocks.{u,v} T B} {τ : Blocks.{u,v} T D} (hρ : HEq ρ τ)
    {a b : Fin B.length → ℂ} {a' b' : Fin D.length → ℂ} (ha : HEq a a') (hb : HEq b b')
    (f : induced T B ρ a) :
    inducedCast T h hρ hb (extendParameterEquiv ρ a b f) =
      extendParameterEquiv τ a' b' (inducedCast T h hρ ha f) := by
  apply compactRestriction_injective b'
  rw [compactRestriction_inducedCast, compactRestriction_extendParameterEquiv,
    compactRestriction_extendParameterEquiv, compactRestriction_inducedCast]

end CompactTransport

section Pinned

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type z} [Field K]
    [Algebra K F.Carrier] {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {n : ℕ} {B : BlockShape n} {π : Blocks.{u,v} F.canonicalTopologicalData B}

/-- The pinned pullbacks commute with compact transport, since the pinned twist
preserves the maximal compact subgroup. -/
theorem PinnedPullback.extendParameterEquiv_apply {a b : Fin B.length → ℂ}
    (P : PinnedPullback F c hc hcont B π a) (Q : PinnedPullback F c hc hcont B π b)
    (f : induced F.canonicalTopologicalData B π a) :
    Q.equiv.toLinearEquiv (extendParameterEquiv π a b f) =
      extendParameterEquiv (thetaBlocks F c hc hcont B π) (thetaParameter a) (thetaParameter b)
        (P.equiv.toLinearEquiv f) := by
  have hR := compactRestriction_extendParameterEquiv (π := thetaBlocks F c hc hcont B π)
    (thetaParameter a) (thetaParameter b) (P.equiv.toLinearEquiv f)
  refine compactRestriction_injective (π := thetaBlocks F c hc hcont B π) (thetaParameter b)
    (Eq.trans ?_ hR.symm)
  funext k
  have h3 : inducedEval (extendParameterEquiv π a b f)
      (glTwist c n hc (k : GeneralLinear n F.Carrier)) =
      inducedEval f (glTwist c n hc (k : GeneralLinear n F.Carrier)) :=
    congrFun (compactRestriction_extendParameterEquiv a b f)
      ⟨_, glTwist_mem_maximalCompact F c hc hcont k.property⟩
  exact (Q.eval (extendParameterEquiv π a b f) (k : GeneralLinear n F.Carrier)).trans
    ((congrArg _ h3).trans (P.eval f (k : GeneralLinear n F.Carrier)).symm)

end Pinned

section Covariance

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type z} [Field K]
    [Algebra K F.Carrier] {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {n : ℕ} {D : BlockShape n} {π' π : Blocks.{u,v} F.canonicalTopologicalData D}

/-- A pinned pullback followed by an intertwining map and the induced block equivalences
turns the action of `g` into the action of its pinned twist. -/
theorem pinnedComposite_covariant {t : Fin D.length → ℂ}
    (P : PinnedPullback F c hc hcont D π t)
    (R : InducedMap F.canonicalTopologicalData D.reverse (thetaBlocks F c hc hcont D π)
      (thetaParameter t) π' t)
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (g : GeneralLinear n F.Carrier) (f : induced F.canonicalTopologicalData D π t) :
    letI := F.canonicalTopologicalData.topology
    induceBlocks F.canonicalTopologicalData D π' π e t (R (P.equiv.toLinearEquiv
      ((induced F.canonicalTopologicalData D π t).representation g f))) =
    (induced F.canonicalTopologicalData D π t).representation (glTwist c n hc g)
      (induceBlocks F.canonicalTopologicalData D π' π e t (R (P.equiv.toLinearEquiv f))) := by
  let := F.canonicalTopologicalData.topology
  have h1 := repEquiv_apply P.equiv (glTwist c n hc g) f
  have h2 : (induced F.canonicalTopologicalData D π t).representation g f =
      ((induced F.canonicalTopologicalData D π t).representation.comp
        (glTwist c n hc).toMonoidHom) (glTwist c n hc g) f := by
    show _ = (induced F.canonicalTopologicalData D π t).representation
      (glTwist c n hc (glTwist c n hc g)) f
    rw [glTwist_glTwist]
  rw [h2, h1, Representation.IntertwiningMap.isIntertwining _ _ R,
    Representation.IntertwiningMap.isIntertwining _ _ (induceBlocks F.canonicalTopologicalData D π' π e t)]

end Covariance

section Normalized

/-- Under the conclusion of `EqualInversionShiftStatement`, the normalized values at two
parameters that are equal on every inverted pair correspond under compact transport. -/
theorem normalizedValue_extendParameterEquiv (hE : EqualInversionShiftStatement.{u,v})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {B : BlockShape n} (π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (σ : Equiv.Perm (Fin B.length)) {x y : Fin B.length → ℂ}
    (hx : ∀ ij ∈ permutationInversions B.length σ, x ij.1 = x ij.2)
    (hy : ∀ ij ∈ permutationInversions B.length σ, y ij.1 = y ij.2)
    {Nx : InducedMap F.canonicalTopologicalData B π x (permutedBlocks σ π)
      (permutedParameter σ x)}
    {Ny : InducedMap F.canonicalTopologicalData B π y (permutedBlocks σ π)
      (permutedParameter σ y)}
    (hNx : IsNormalizedValue.{u,v} F ψ ν σ π x Nx) (hNy : IsNormalizedValue.{u,v} F ψ ν σ π y Ny)
    (f : induced F.canonicalTopologicalData B π x) :
    Ny (extendParameterEquiv π x y f) =
      extendParameterEquiv (permutedBlocks σ π) (permutedParameter σ x) (permutedParameter σ y)
        (Nx f) := by
  obtain ⟨⟨A, hA, -⟩, -, -⟩ := hE p F ψ ν n B π hπ σ x hx
  have h₁ := (hE p F ψ ν n B π hπ σ x hx).2.2 A Nx hA hNx
  have h₂ := (hE p F ψ ν n B π hπ σ y hy).2.2 A Ny hA hNy
  obtain ⟨g, rfl⟩ : ∃ g, extendParameterEquiv π 0 x g = f :=
    ⟨extendParameterEquiv π x 0 f, by
      rw [extendParameterEquiv_comp_apply, extendParameterEquiv_self_apply]⟩
  rw [extendParameterEquiv_comp_apply, h₁, h₂, extendParameterEquiv_comp_apply]

end Normalized

/-- A sorted real parameter whose reflected list, permuted, is the parameter itself has
equal reflected entries on every inverted pair, along the whole complex line. -/
theorem thetaParameter_smul_eq_of_inversion {r : ℕ} (w : Equiv.Perm (Fin r))
    (s : Fin r → ℂ) (hanti : Antitone fun i => (s i).re) (him : ∀ i, (s i).im = 0)
    (hs : ∀ k, thetaParameter s (w⁻¹ k) = s k) (a : ℂ) :
    ∀ ij ∈ permutationInversions r w,
      thetaParameter (a • s) ij.1 = thetaParameter (a • s) ij.2 := by
  intro ij hij
  obtain ⟨hlt, hw⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  have hi : thetaParameter s ij.1 = s (w ij.1) := by
    have h := hs (w ij.1)
    rwa [show w⁻¹ (w ij.1) = ij.1 from w.symm_apply_apply ij.1] at h
  have hj : thetaParameter s ij.2 = s (w ij.2) := by
    have h := hs (w ij.2)
    rwa [show w⁻¹ (w ij.2) = ij.2 from w.symm_apply_apply ij.2] at h
  have h₁ : (s (w ij.1)).re ≤ (s (w ij.2)).re := hanti hw.le
  have h₂ : (s ij.1.rev).re ≤ (s ij.2.rev).re := hanti (Fin.rev_strictAnti hlt).le
  have heq : thetaParameter s ij.1 = thetaParameter s ij.2 := by
    apply Complex.ext
    · have e₁ := congrArg Complex.re hi
      have e₂ := congrArg Complex.re hj
      simp only [thetaParameter, Complex.neg_re] at e₁ e₂ ⊢
      linarith
    · simp only [thetaParameter, Complex.neg_im, him]
  have hsmul : ∀ i, thetaParameter (a • s) i = a * thetaParameter s i := fun i => by
    simp only [thetaParameter, Pi.smul_apply, smul_eq_mul, mul_neg]
  rw [hsmul, hsmul, heq]

section Twisted

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (w : Equiv.Perm (Fin D.length)) (e : BlockEquivalences F.canonicalTopologicalData D π' π)

/-- A twisted value is covariant for the pinned twist. -/
theorem IsTwistedValue.covariant {t : Fin D.length → ℂ}
    {V : induced F.canonicalTopologicalData D π t ≃ₗ[ℂ] induced F.canonicalTopologicalData D π t}
    (hV : IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π t w e V) :
    letI := F.canonicalTopologicalData.topology
    ∀ g f, V ((induced F.canonicalTopologicalData D π t).representation g f) =
      (induced F.canonicalTopologicalData D π t).representation (glTwist c n hc g) (V f) := by
  obtain ⟨P, R, -, hR⟩ := hV
  intro g f
  rw [hR, hR]
  exact pinnedComposite_covariant P R e g f

set_option maxHeartbeats 1600000 in
/-- Under `EqualInversionShiftStatement`, compact transport carries a twisted value at `s`
to a twisted value at every `t` whose reflected parameter is equal on the inversions of `w`
and whose reflected parameter permuted by `w` is `t` itself. -/
theorem IsTwistedValue.extendParameter (hE : EqualInversionShiftStatement.{u,v})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    {s t : Fin D.length → ℂ}
    (hs1 : ∀ ij ∈ permutationInversions D.length w,
      thetaParameter s ij.1 = thetaParameter s ij.2)
    (ht1 : ∀ ij ∈ permutationInversions D.length w,
      thetaParameter t ij.1 = thetaParameter t ij.2)
    (ht2 : HEq (permutedParameter (B := D.reverse) w (thetaParameter t)) t)
    {U : induced F.canonicalTopologicalData D π s ≃ₗ[ℂ] induced F.canonicalTopologicalData D π s}
    (hU : IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e U) :
    IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π t w e
      (((extendParameterEquiv π t s).trans U).trans (extendParameterEquiv π s t)) := by
  obtain ⟨P, R, ⟨hD, hπ', hs', N, hN, rfl⟩, hUeq⟩ := hU
  have hδ := (topBijection.{u,v,z} F c hc hcont ψ ν D π 0 1 hπ (fun _ _ _ _ => rfl)).1
  obtain ⟨Nt, hNt, -⟩ :=
    (hE p F ψ ν n D.reverse (thetaBlocks F c hc hcont D π) hδ w (thetaParameter t) ht1).2.1
  let Pt := pinnedChoice F c hc hcont D π t
  refine ⟨Pt, (inducedCast F.canonicalTopologicalData hD hπ' ht2).toIntertwiningMap.comp Nt,
    ⟨hD, hπ', ht2, Nt, hNt, rfl⟩, fun f => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hUeq]
  show extendParameterEquiv π s t (induceBlocks F.canonicalTopologicalData D π' π e s
      (inducedCast F.canonicalTopologicalData hD hπ' hs'
        (N (P.equiv.toLinearEquiv (extendParameterEquiv π t s f))))) =
    induceBlocks F.canonicalTopologicalData D π' π e t
      (inducedCast F.canonicalTopologicalData hD hπ' ht2 (Nt (Pt.equiv.toLinearEquiv f)))
  rw [PinnedPullback.extendParameterEquiv_apply Pt P f]
  have hNE := normalizedValue_extendParameterEquiv hE F ψ ν (thetaBlocks F c hc hcont D π) hδ w
    ht1 hs1 hNt hN (Pt.equiv.toLinearEquiv f)
  have hC := inducedCast_extendParameterEquiv hD hπ' ht2 hs' (Nt (Pt.equiv.toLinearEquiv f))
  have hI := induceBlocks_extendParameterEquiv e t s
    (inducedCast F.canonicalTopologicalData hD hπ' ht2 (Nt (Pt.equiv.toLinearEquiv f)))
  have hX := extendParameterEquiv_comp_apply π t s t
    (induceBlocks F.canonicalTopologicalData D π' π e t
      (inducedCast F.canonicalTopologicalData hD hπ' ht2 (Nt (Pt.equiv.toLinearEquiv f))))
  rw [extendParameterEquiv_self_apply] at hX
  exact (congrArg (fun x => extendParameterEquiv π s t (induceBlocks F.canonicalTopologicalData
      D π' π e s (inducedCast F.canonicalTopologicalData hD hπ' hs' x))) hNE).trans
    ((congrArg (fun x => extendParameterEquiv π s t
      (induceBlocks F.canonicalTopologicalData D π' π e s x)) hC).trans
    ((congrArg (extendParameterEquiv π s t) hI).trans hX))

end Twisted

/-- The compact model operator of the conjugate of `U` back to the origin, at `t`. -/
theorem flatOperator_conj_apply {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {T : F.TopologicalData} {n : ℕ} {D : BlockShape n} {π : Blocks.{u,v} T D}
    {s : Fin D.length → ℂ} (U : induced T D π s ≃ₗ[ℂ] induced T D π s)
    (t : Fin D.length → ℂ) (f : induced T D π t) :
    flatOperator (((extendParameterEquiv π 0 s).trans U).trans (extendParameterEquiv π s 0)) t f =
      extendParameterEquiv π s t (U (extendParameterEquiv π t s f)) := by
  simp only [flatOperator, LinearEquiv.trans_apply, extendParameterEquiv_symm_apply,
    extendParameterEquiv_comp_apply]

set_option maxHeartbeats 1600000 in
/-- `FlatTwistedValueStatement` from `EqualInversionShiftStatement`. -/
theorem flatTwistedValue_of_equalInversionShift (hE : EqualInversionShiftStatement.{u,v}) :
    FlatTwistedValueStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n D π' π s w e T I H hπ hanti him U hU
  have hsEq : ∀ k, thetaParameter s (w⁻¹ k) = s k := by
    obtain ⟨-, -, ⟨-, -, hs', -⟩, -⟩ := hU
    exact fun k => congrFun (eq_of_heq hs') k
  have hinv := thetaParameter_smul_eq_of_inversion w s hanti him hsEq
  have hs1 : ∀ ij ∈ permutationInversions D.length w,
      thetaParameter s ij.1 = thetaParameter s ij.2 := by
    simpa only [one_smul] using hinv 1
  have hW : ∀ t, flatOperator (((extendParameterEquiv π 0 s).trans U).trans
      (extendParameterEquiv π s 0)) t =
      ((extendParameterEquiv π t s).trans U).trans (extendParameterEquiv π s t) :=
    fun t => LinearEquiv.ext fun f => flatOperator_conj_apply U t f
  refine ⟨((extendParameterEquiv π 0 s).trans U).trans (extendParameterEquiv π s 0),
    IsTwistedValue.extendParameter F c hc hcont ψ ν D π' π w e hE hπ (s := s) (t := 0) hs1
      (fun _ _ => rfl) (heq_of_eq (funext fun _ => neg_zero)) hU, ?_, fun z => ?_⟩
  · refine LinearEquiv.ext fun f => ?_
    rw [flatOperator_conj_apply, extendParameterEquiv_self_apply, extendParameterEquiv_self_apply]
  · have ht2 : HEq (permutedParameter (B := D.reverse) w (thetaParameter (z • s))) (z • s) := by
      refine heq_of_eq (funext fun k => ?_)
      have hk := hsEq k
      simp only [thetaParameter] at hk
      change -(z * s (w⁻¹ k).rev) = z * s k
      rw [← hk, mul_neg]
    have hV : IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π (z • s) w e
        (flatOperator (((extendParameterEquiv π 0 s).trans U).trans
          (extendParameterEquiv π s 0)) (z • s)) := by
      rw [hW]
      exact IsTwistedValue.extendParameter F c hc hcont ψ ν D π' π w e hE hπ (s := s)
        (t := z • s) hs1 (hinv z) ht2 hU
    exact ⟨hV, IsTwistedValue.covariant F c hc hcont ψ ν D π' π w e hV⟩

/-- AGIKMS §3.4: a twisted value on an ordered real induction of tempered blocks is the
value at `s` of a single compact model operator, which gives a twisted value at every
`z • s`. -/
theorem flatTwistedValue : FlatTwistedValueStatement.{u,v,z} :=
  flatTwistedValue_of_equalInversionShift equalInversionShift.{u,v}

end Langlands.Endoscopy.TwistedGL
