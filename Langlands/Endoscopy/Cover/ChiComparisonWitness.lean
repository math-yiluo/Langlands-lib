import Langlands.Endoscopy.Cover.ChiDataComparison

/-! # Classical χ-data embeddings permitted by the χ-data comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

section WeilPoints

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} (t : TwoCocycle ρ)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

/-- Every point of the Weil form is a Weil point. -/
theorem exists_eq_weilPoint (y : weilPullback t q) : ∃ z w, y = weilPoint t q z w := by
  obtain ⟨⟨⟨z, r⟩, w⟩, h⟩ := y
  change r = q w at h
  subst h
  exact ⟨z, w, rfl⟩

/-- Lifts with the same dual components are equal. -/
theorem parameterLift_ext {φ ψ : ParameterLift t q}
    (h : ∀ w, (φ.val w).left = (ψ.val w).left) : φ = ψ := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro w
  apply NormalizedTwoCocycle.Extension.ext
  · exact h w
  · exact (φ.property w).trans (ψ.property w).symm

end WeilPoints

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]

/-- The cochain changing a gauge to itself is trivial. -/
theorem gaugeChange_self (D : CoverDatum F K T R) (p : D.Gauge) (σ : K ≃ₐ[F] K) :
    D.gaugeChange p p σ = 1 := by
  unfold CoverDatum.gaugeChange
  rw [Finset.filter_false_of_mem, Finset.prod_empty, map_one]
  intro a _ h
  rcases h with ⟨-, h1, -, h2⟩ | ⟨h1, -, h2, -⟩
  · exact h1 h2
  · exact h2 h1

end CoverDatum

section Law

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} {C : D.TitsSystem}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {art : Subgroup W → W → Kˣ} {L : MatrixLGroup W} {j : SplitDual F K T →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

/-- The values of a twist of a canonical map with matrix part `a w * s w`. -/
theorem IsChiTwist.apply {χ : splitCharacters F K T → Kˣ → ℂˣ} {θ : GenuineCharacter D.inl}
    {A : D.WeilChoice q} {ξ : TorusLHom q L T} {a : W → ComplexGL L.n}
    (hξ : IsChiTwist C q art L p f χ θ A ξ)
    (ha : ∀ z w, (f (weilPoint (C.cocycle p) q z w)).val =
      (j (AnalyticDual.character _ z) * a w * s w, w))
    (t : AnalyticDual (torusAction F K T)) (w : W) :
    (ξ (weilPoint 1 q t w)).val = (j (AnalyticDual.character _ t) *
      (j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) * a w * s w), w) := by
  obtain ⟨-, -, φ, hφ, -, e, he, hξe⟩ := hξ
  rw [hξe, he, ha, hφ, map_mul, map_mul]
  simp only [mul_assoc]

/-- A twist is determined by its χ-data, genuine character and choice of representatives. -/
theorem IsChiTwist.unique {χ : splitCharacters F K T → Kˣ → ℂˣ} {θ : GenuineCharacter D.inl}
    {A : D.WeilChoice q} {ξ₁ ξ₂ : TorusLHom q L T}
    (h₁ : IsChiTwist C q art L p f χ θ A ξ₁) (h₂ : IsChiTwist C q art L p f χ θ A ξ₂) :
    ξ₁ = ξ₂ := by
  obtain ⟨-, -, φ₁, hφ₁, -, e₁, he₁, hξ₁⟩ := h₁
  obtain ⟨-, -, φ₂, hφ₂, -, e₂, he₂, hξ₂⟩ := h₂
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨t, w, rfl⟩ := exists_eq_weilPoint 1 q y
  rw [hξ₁, hξ₂, he₁, he₂, hφ₁, hφ₂]

omit [TopologicalSpace F] [TopologicalSpace K] [Fintype I] in
/-- A Tits representative of the relative Weyl element at `w` is the value of the
pinned lift, by uniqueness of the pinned lift. -/
theorem pinnedLift_apply_eq (hPin : PinnedProductLaw P b q L j x s D) {a : W → ComplexGL L.n}
    (ha : IsPinnedLift P b q L j x s a) {w : W} {ω : P.weylGroup} {m : ComplexGL L.n}
    (hm : IsGaloisWeylTwist L.group P b (torusAction F K T) q.toMonoidHom j x s w ω m) :
    m = a w := by
  have h' : IsPinnedLift P b q L j x s (Function.update a w m) := by
    intro w'
    by_cases hw : w' = w
    · subst hw
      exact ⟨ω, by rw [Function.update_self]; exact hm⟩
    · rw [Function.update_of_ne hw]
      exact ha w'
  have h := congrFun (hPin.2.1.unique h' ha) w
  rwa [Function.update_self] at h

omit [TopologicalSpace F] [TopologicalSpace K] [Fintype I] in
/-- Conjugation by `a w * s w` realizes the Galois action of `w` on `j(T̂)`. -/
theorem pinnedLift_conj {a : W → ComplexGL L.n} (ha : IsPinnedLift P b q L j x s a) (w : W)
    (α : AnalyticDual (torusAction F K T)) :
    j (AnalyticDual.character _ (q w • α)) * (a w * s w) =
      a w * s w * j (AnalyticDual.character _ α) := by
  obtain ⟨ω, -, hω⟩ := ha w
  have h : j (AnalyticDual.character _ (q w • α)) =
      a w * (s w * j (AnalyticDual.character _ α) * (s w)⁻¹) * (a w)⁻¹ :=
    (hω (AnalyticDual.character _ α)).symm
  rw [h]
  group

omit [TopologicalSpace F] [TopologicalSpace K] in
/-- The matrix part of a Weil matrix is the value over the identity of the dual torus. -/
theorem HasWeilMatrix.apply_one {ξ : TorusLHom q L T} {c : W → ComplexGL L.n}
    (h : HasWeilMatrix q L j ξ c) (w : W) : (ξ (weilPoint 1 q 1 w)).val = (c w, w) := by
  rw [h 1 w, map_one, map_one, one_mul]

omit [TopologicalSpace F] [TopologicalSpace K] in
/-- An embedding has at most one Weil matrix. -/
theorem HasWeilMatrix.unique {ξ : TorusLHom q L T} {c c' : W → ComplexGL L.n}
    (h : HasWeilMatrix q L j ξ c) (h' : HasWeilMatrix q L j ξ c') : c = c' := by
  funext w
  exact congrArg Prod.fst ((h.apply_one w).symm.trans (h'.apply_one w))

/-- The Weil matrix of a twist of a canonical map with matrix part `a w * s w`: the
pulled-back χ-parameter of the representatives, then `a w * s w`. -/
theorem IsChiTwist.weilMatrix_eq {χ : splitCharacters F K T → Kˣ → ℂˣ}
    {θ : GenuineCharacter D.inl} {A : D.WeilChoice q} {ξ : TorusLHom q L T}
    {a c : W → ComplexGL L.n} (hξ : IsChiTwist C q art L p f χ θ A ξ)
    (ha : ∀ z w, (f (weilPoint (C.cocycle p) q z w)).val =
      (j (AnalyticDual.character _ z) * a w * s w, w))
    (hc : HasWeilMatrix q L j ξ c) (w : W) :
    c w = j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) * a w * s w := by
  have e := (hc.apply_one w).symm.trans (IsChiTwist.apply hξ ha 1 w)
  simpa only [map_one, one_mul] using congrArg Prod.fst e

/-- Under the comparison law, every classical χ-data embedding has matrix part
`j(r(w)) * a(w) * s(w)`, with `r` the pulled-back χ-parameter of some representatives and
`a` the pinned lift of the canonical map. -/
theorem ChiComparisonLaw.classical_eq (h : ChiComparisonLaw C P b q art L j x s p f)
    (hf : IsCanonicalEmbedding C P b q L j x s p f) {χ : splitCharacters F K T → Kˣ → ℂˣ}
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (hχc : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    {c : W → ComplexGL L.n}
    (hc : IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ) j x s c) :
    ∃ (θ : GenuineCharacter D.inl) (A : D.WeilChoice q) (a : W → ComplexGL L.n),
      D.HasChiCharacter (χ ∘ Subtype.val) θ ∧ IsPinnedLift P b q L j x s a ∧
      ∀ w, c w = j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
        a w * s w := by
  obtain ⟨-, -, a, ha, hfa⟩ := hf
  obtain ⟨⟨θ, hθ, -⟩, htw⟩ := h.2 χ ⟨hχ, hχc⟩
  obtain ⟨-, -, hto, -, -⟩ := htw θ hθ
  obtain ⟨A, ξ, hξ, hcξ⟩ := hto c hc
  exact ⟨θ, A, a, hθ, ha, hξ.weilMatrix_eq hfa hcξ⟩

/-- For fixed χ-data, the matrix parts of any two classical χ-data embeddings are conjugate
under the image of the dual torus. -/
theorem ChiComparisonLaw.classical_conj (h : ChiComparisonLaw C P b q art L j x s p f)
    {χ : splitCharacters F K T → Kˣ → ℂˣ}
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (hχc : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    {c c' : W → ComplexGL L.n}
    (hc : IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ) j x s c)
    (hc' : IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ) j x s c') :
    ∃ g : SplitDual F K T, ∀ w, c' w = j g * c w * (j g)⁻¹ := by
  obtain ⟨⟨θ, hθ, -⟩, htw⟩ := h.2 χ ⟨hχ, hχc⟩
  obtain ⟨-, -, hto, hconj, -⟩ := htw θ hθ
  obtain ⟨A, ξ, hξ, hcξ⟩ := hto c hc
  obtain ⟨B, ξ', hξ', hcξ'⟩ := hto c' hc'
  obtain ⟨g, hg⟩ := hconj A B ξ ξ' hξ hξ'
  refine ⟨g, fun w => ?_⟩
  have e := hg (weilPoint 1 q 1 w)
  rw [hcξ.apply_one, hcξ'.apply_one] at e
  simpa only [Prod.fst_mul, Prod.fst_inv] using congrArg Prod.fst e

/-- The change of χ-data of LS (2.6.3) on classical embeddings: multiplying by the ordinary
cocycle of `ζ = χ'/χ` on the left carries a classical embedding for `χ` to one for `χ'`, and
every classical embedding for `χ'` is conjugate to that one under the dual torus. -/
theorem ChiComparisonLaw.classical_change (h : ChiComparisonLaw C P b q art L j x s p f)
    {χ χ' : splitCharacters F K T → Kˣ → ℂˣ}
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (hχc : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (hχ' : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ')
    (hχc' : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ')
    {c : W → ComplexGL L.n}
    (hc : IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ) j x s c) :
    let ζ := (χ' / χ) ∘ (Subtype.val : ↥(rootFinset K i) → _)
    D.IsZeta ζ ∧ D.IsContinuous ζ ∧
    ∃ (A : D.WeilChoice q) (θ θ' : GenuineCharacter D.inl)
      (δ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) (z : ordinaryCocycles (torusAction F K T) q)
      (c' : W → ComplexGL L.n),
      D.HasChiCharacter (χ ∘ Subtype.val) θ ∧ D.HasChiCharacter (χ' ∘ Subtype.val) θ' ∧
      D.HasZetaCharacter ζ δ ∧ (∀ w, z.val w = A.product art ζ w) ∧
      (∀ M, IsOrdinaryTorusLLC (torusAction F K T) q M → D.IsInductionCompatible q art M →
        M z = δ) ∧
      (∀ y, θ'.val y = θ.val y * δ (D.projection y)) ∧
      IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ') j x s c' ∧
      (∀ w, c' w = j (AnalyticDual.character _ (z.val w)) * c w) ∧
      ∀ c'' : W → ComplexGL L.n,
        IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
      (torusAction F K T) q.toMonoidHom (weilChi q art χ') j x s c'' →
        ∃ g : SplitDual F K T, ∀ w, c'' w = j g * c' w * (j g)⁻¹ := by
  intro ζ
  obtain ⟨⟨θ, hθ, -⟩, htw⟩ := h.2 χ ⟨hχ, hχc⟩
  obtain ⟨-, -, hto, -, hchg⟩ := htw θ hθ
  obtain ⟨A, ξ, hξ, hcξ⟩ := hto c hc
  obtain ⟨⟨θ', hθ', -⟩, htw'⟩ := h.2 χ' ⟨hχ', hχc'⟩
  obtain ⟨hex', hfrom', -, -, -⟩ := htw' θ' hθ'
  obtain ⟨ξ', hξ', -⟩ := hex' A
  obtain ⟨c', hc', hcξ'⟩ := hfrom' A ξ' hξ'
  obtain ⟨hζ, hζc, δ, z, hδ, hz, hM, hθθ, hξξ⟩ := hchg χ' ⟨hχ', hχc'⟩ θ' A ξ ξ' hξ hξ'
  refine ⟨hζ, hζc, A, θ, θ', δ, z, c', hθ, hθ', hδ, hz, hM, hθθ, hc', fun w => ?_,
    fun c'' hc'' => h.classical_conj hχ' hχc' hc' hc''⟩
  have e := hξξ 1 w
  rw [hcξ.apply_one, hcξ'.apply_one] at e
  simpa only [Prod.fst_mul] using congrArg Prod.fst e

end Law

end Langlands.Endoscopy.Cover
