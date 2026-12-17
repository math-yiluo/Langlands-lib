import Langlands.Covering.KazhdanPatterson.KPLeviBlockSummand

/-! # Local occurrences in covered block summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Analysis GeneralLinear KTheory Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

section Density

variable {G V E : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : Representation ℂ G V) (ρ : Representation ℂ G E) (W : Submodule ℂ E)

/-- The ranges of occurrences of a local model span a dense subspace of `W`. -/
def DenseLocalImages : Prop :=
  W ≤ (⨆ (f : τ.IntertwiningMap ρ) (_ : ∀ x, f x ∈ W), LinearMap.range f.toLinearMap).topologicalClosure

variable {τ ρ W}

theorem DenseLocalImages.test {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : DenseLocalImages τ ρ W) (T : E →L[ℂ] F) {x : E} (hx : x ∈ W) (hne : T x ≠ 0) :
    ∃ f : τ.IntertwiningMap ρ, (∀ v, f v ∈ W) ∧ ∃ v, T (f v) ≠ 0 := by
  by_contra! h0
  refine hne (show x ∈ LinearMap.ker T.toLinearMap from ?_)
  refine (h.trans <| Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker) hx
  refine iSup_le fun f => iSup_le fun hf => ?_
  rintro _ ⟨v,rfl⟩
  exact h0 f hf v

end Density

section Blocks

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r s k : ℕ} {c : ℤ}
  {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem KPDiscreteLeviBlock.ofEquivariant_dense (D : KPTraceCoverData hζ (s+1) c)
    {H : Type} [Group H] {Δ : Subgroup H} [MeasurableSpace (LeftCosetSpace Δ)]
    {ι : rootsOfUnity n K →* H} {ε : rootsOfUnity n K →* ℂˣ}
    (e : D.datum.cocycle.Extension ≃* H)
    (q : letI := D.topology; KPAutomorphicQuotient D.datum D.rationalLift ≃ᵐ LeftCosetSpace Δ)
    (he : ∀ g x, q (LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D.datum D.rationalLift) g x) =
      LeftCosetSpace.rightTranslate Δ (e g) (q x))
    (hι : ∀ a, e (inl D.datum.cocycle a) = ι a) (hε : D.ε.val = ε)
    (S : GenuineBlockSummand Δ ι ε) (τ : Representation ℂ G V) (j : G →* D.datum.cocycle.Extension) :
    let B := ofEquivariant D e q he hι hε S
    letI := B.cover.topology
    IsKPL2RightTranslationIsotypic B.ν B.hν τ j B.X →
      DenseLocalImages τ ((blockQuotientL2Action S.ν S.hν).comp (e.toMonoidHom.comp j)) S.W := by
  let := D.topology
  let μ := S.ν.map q.symm
  have hμ : IsKPQuotientRightInvariant D.datum D.rationalLift μ :=
    fun g => measurePreserving_pullback q (S.hν (e g)) (he g)
  have hq : MeasurePreserving q μ S.ν :=
    MeasurePreserving.symm q.symm (q.symm.measurable.measurePreserving S.ν)
  let P := quotientL2Pullback q hq
  let T := P.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Z := S.W.map P.toLinearEquiv.toLinearMap
  change IsKPL2RightTranslationIsotypic μ hμ τ j Z → _
  intro h
  have hsub : S.W ≤ Z.map T.toLinearMap := fun x hx => ⟨P x,⟨x,hx,rfl⟩,P.symm_apply_apply x⟩
  refine hsub.trans <| (Submodule.map_mono h.2).trans ((Submodule.topologicalClosure_map T _).trans
    (Submodule.topologicalClosure_mono ?_))
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun R => iSup_le fun hR => ?_
  let f : τ.IntertwiningMap ((blockQuotientL2Action S.ν S.hν).comp (e.toMonoidHom.comp j)) :=
    { toLinearMap := T.toLinearMap.comp R
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro y
        apply P.injective
        change P (P.symm (R (τ g y))) = P (blockQuotientL2Action S.ν S.hν (e (j g)) (P.symm (R y)))
        rw [P.apply_symm_apply, hR.2]
        exact ((blockQuotientL2Action_intertwines e q he hμ S.hν hq (j g) (P.symm (R y))).trans
          (congrArg (blockQuotientL2Action μ hμ (j g)) (P.apply_symm_apply (R y)))).symm }
  have hf (y : V) : f y ∈ S.W := by
    obtain ⟨x,hx,hx'⟩ := hR.1 y
    change P x = R y at hx'
    change P.symm (R y) ∈ S.W
    rwa [← hx',P.symm_apply_apply]
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem hf ⟨x,rfl⟩)

variable (C : KPTraceCoverData hζ r c) {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r) (hr : 0 < r)
    (X : ∀ i, KPTraceCoverData hζ (l i + 1) c) (i : Fin k) (hε : (X i).ε = C.ε)
    (S : C.CoveredBlockSummand (kpLeviShape l hs) i)
    (v : Global.FinitePlace K)
    (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

/-- The single-place action on the actual block quotient via the adelic block equivalence. -/
def KPTraceCoverData.coveredBlockLocalAction (hr : 0 < r) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup (kpLeviShape l hs) i)) := borel _
    Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c (X i).hc (X i).ρ).Extension (Lp ℂ 2 S.ν) := by
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup (kpLeviShape l hs) i)) := borel _
  exact (blockQuotientL2Action S.ν S.hν).comp ((C.fullBlockEquiv (kpLeviShape l hs) X hr i).toMonoidHom.comp
    (kpFinitePlaceTwistedAdelicEmbedding hζ v c (X i).hc (X i).ρ (X i).hJ (X i).s (X i).hs))

/-- Each local model found by lower-rank discrete spectrum theory gives a
family of occurrences spanning a dense subspace of the original block summand. -/
theorem KPDiscreteLeviBlock.ofCoveredBlock_dense (A : (X i).TameLeviLine v hv)
    (h : (ofCoveredBlock C hs hr X i hε S).IsLine v hv A) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup (kpLeviShape l hs) i)) := borel _
    DenseLocalImages A.τ (C.coveredBlockLocalAction hs X i S v hr) S.W := by
  let B := kpLeviShape l hs
  let := C.topology
  let := (X i).topology
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := borel _
  have : BorelSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := ⟨rfl⟩
  have : BorelSpace (KPAutomorphicQuotient (X i).datum (X i).rationalLift) := ⟨rfl⟩
  exact ofEquivariant_dense (X i) (C.fullBlockEquiv B X hr i)
    (C.blockQuotientHomeomorph B X hr i).toMeasurableEquiv
    (C.blockQuotientHomeomorph_rightTranslate B X hr i) (C.fullBlockEquiv_inl B X hr i)
    (congrArg (fun χ => χ.val) hε) S A.τ
    (kpFinitePlaceTwistedAdelicEmbedding hζ v c (X i).hc (X i).ρ (X i).hJ (X i).s (X i).hs) h.2

end Blocks
end Langlands.KazhdanPatterson
