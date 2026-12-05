import Langlands.BaseChange.TwistedCharacter.InducedRegularity
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.Equivalences

/-! # Induced character-twisting operators and their traces

Let `P ≤ G`, `p : P →* M`, `Ξ` a representation of `M` and `χ : G →* ℂˣ` a character with
open kernel. For a linear operator `B` on the space of `Ξ` with
`Ξ(p x) ∘ B = χ(x) • (B ∘ Ξ(p x))` for `x ∈ P`, the operator `(A f)(g) = χ(g) • B(f(g))`
on the smooth induction of `Ξ ∘ p` satisfies the same relation for the induced
representation. When `B` is bijective it is a twisting isomorphism `χ ⊗ Ind ≅ Ind`.

The module also proves that, for a fixed test function, the twisted trace of such an operator
on the induction of an unramified twist `ψ ⊗ Ξ` is a finite linear combination of values
`ψ(m)` with coefficients independent of `ψ`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis MeasureTheory Induction

universe uG uM uX

section Operator

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [Group M]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]
  (P : Subgroup G) (p : P →* M) (Ξ : Representation ℂ M X)
  (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))

/-- A linear equivalence `B` with `Ξ(p x) ∘ B = χ(x) • (B ∘ Ξ(p x))` as an isomorphism
`χ ⊗ (Ξ ∘ p) ≅ Ξ ∘ p` of representations of `P`. -/
def characterTwistOfRelation (B : X ≃ₗ[ℂ] X)
    (hB : ∀ x : P, Ξ (p x) ∘ₗ B.toLinearMap = (χ x : ℂ) • (B.toLinearMap ∘ₗ Ξ (p x))) :
    (twist (χ.comp P.subtype) (Ξ.comp p)).Equiv (Ξ.comp p) :=
  Representation.Equiv.mk B fun x => by
    ext v
    have h := LinearMap.congr_fun (hB x) v
    change B ((χ x : ℂ) • Ξ (p x) v) = Ξ (p x) (B v)
    rw [map_smul]
    exact (h.trans rfl).symm

/-- The induced twisting isomorphism `χ ⊗ Ind_P(Ξ ∘ p) ≅ Ind_P(Ξ ∘ p)`,
`f ↦ (g ↦ χ(g) • B(f(g)))`. -/
def inducedCharacterTwistEquiv (B : X ≃ₗ[ℂ] X)
    (hB : ∀ x : P, Ξ (p x) ∘ₗ B.toLinearMap = (χ x : ℂ) • (B.toLinearMap ∘ₗ Ξ (p x))) :
    (twist χ (smoothInduced P (Ξ.comp p))).Equiv (smoothInduced P (Ξ.comp p)) :=
  (smoothInductionTwistEquiv P ⟨χ, hχ⟩ (Ξ.comp p)).trans
    (smoothInducedEquiv P (characterTwistOfRelation P p Ξ χ B hB))

/-- The defining formula of the induced twisting isomorphism. -/
theorem eval_inducedCharacterTwistEquiv (B : X ≃ₗ[ℂ] X)
    (hB : ∀ x : P, Ξ (p x) ∘ₗ B.toLinearMap = (χ x : ℂ) • (B.toLinearMap ∘ₗ Ξ (p x)))
    (f : SmoothFunctions P (Ξ.comp p)) (g : G) :
    eval P (Ξ.comp p) (inducedCharacterTwistEquiv P p Ξ χ hχ B hB f) g =
      (χ g : ℂ) • B (eval P (Ξ.comp p) f g) := by
  change B ((χ g : ℂ) • eval P (Ξ.comp p) f g) = _
  rw [map_smul]

end Operator

section Trace

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {M : Type uM} [Group M] [TopologicalSpace M]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]

set_option maxHeartbeats 800000 in
/-- For a fixed test function, the twisted trace of any operator of the form
`(A f)(g) = χ(g) • B(f(g))` on the compact-quotient induction of an unramified twist
`ψ ⊗ Ξ` has a finite character expansion in `ψ`, with coefficients chosen before `ψ`. -/
theorem exists_inducedCharacterTwistedDistribution_coefficients
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (P : Subgroup G) (hcl : IsClosed (P : Set G)) [CompactSpace (LeftQuotient P)]
    (p : P →* M) (hpc : Continuous p)
    (Ξ : Representation ℂ M X) (hΞ : IsAdmissible (Ξ.comp p))
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) (B : Module.End ℂ X)
    (f : SchwartzBruhat G) :
    ∃ c : M →₀ ℂ, ∀ (ψ : M →* ℂˣ), IsUnramifiedCharacter ψ →
      ∀ (hI : IsAdmissible (smoothInduced P ((twist ψ Ξ).comp p)))
        (A : Module.End ℂ (SmoothFunctions P ((twist ψ Ξ).comp p))),
        (∀ v x, eval P _ (A v) x = (χ x : ℂ) • B (eval P _ v x)) →
        twistedDistribution μ _ hI A f =
          Finsupp.linearCombination ℂ (fun m : M => (ψ m : ℂ)) c := by
  classical
  obtain ⟨K₀, _, hK₀, hf₀⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  let Kχ : OpenSubgroup G := ⟨χ.ker, hχ⟩
  let K : OpenSubgroup G := K₀ ⊓ Kχ
  have hK : IsCompact (K : Set G) := hK₀.inter_right Kχ.isClosed
  have hKK₀ : K ≤ K₀ := inf_le_left
  have hKχ (k : G) (hk : k ∈ K) : χ k = 1 := (Subgroup.mem_inf.mp hk).2
  have hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
    Hecke.TestFunction.biInvariant_antitone hKK₀ hKK₀ (hf₀ f (Finset.mem_singleton_self f))
  obtain ⟨t, hcover, hdistinct⟩ := exists_finset_doubleCoset_representatives P K
  have hfactor := hcover
  choose r hr q hq k hk he using hfactor
  let σ₀ := Ξ.comp p
  let U := (i : t) → fixedVectors σ₀ (conjOpenSubgroup P K i).toSubgroup
  let (i : t) : Module.Finite ℂ (fixedVectors σ₀ (conjOpenSubgroup P K i).toSubgroup) :=
    hΞ.2 _
  let b := Module.finBasis ℂ U
  let S := Hecke.fixedLevelActionSamples μ K f hf.2
  let x (y : t) (a : Fin S.size) : G := (y : G) * S.points a
  let rep (y : t) (a : Fin S.size) : t := ⟨r (x y a), hr _⟩
  let par (y : t) (a : Fin S.size) : P := ⟨q (x y a), hq _⟩
  let coeff (j : Fin (Module.finrank ℂ U)) (y : t) (a : Fin S.size) : ℂ :=
    S.coefficients a * (χ (x y a) : ℂ) * fixedModelCoordinate P σ₀ K t b j y
      (B (Ξ (p (par y a)) (b j (rep y a)).val))
  refine ⟨∑ j, ∑ y : t, ∑ a, Finsupp.single (p (par y a)) (coeff j y a), ?_⟩
  intro ψ hψ hI A hA
  let χP := ψ.comp p
  let σ := (twist ψ Ξ).comp p
  have hχP (i : t) : (conjOpenSubgroup P K i).toSubgroup ≤ χP.ker := by
    intro g hg
    exact hψ ((conjOpenSubgroup P K i).toSubgroup.map p)
      ((isCompact_conjOpenSubgroup P hcl K hK i).image hpc) (p g) ⟨g, hg, rfl⟩
  let e : fixedVectors (smoothInduced P σ) K.toSubgroup ≃ₗ[ℂ] U :=
    fixedTwistEvaluationEquiv P σ₀ K hK t hcover hdistinct χP hχP
  have hpres (v : fixedVectors (smoothInduced P σ) K.toSubgroup) :
      A v.val ∈ fixedVectors (smoothInduced P σ) K.toSubgroup := by
    intro k'
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change eval P σ (A v.val) (z * (k' : G)) = eval P σ (A v.val) z
    rw [hA, hA, eval_mul_of_mem_fixedVectors P σ K.toSubgroup v.property, map_mul,
      hKχ k' k'.property, mul_one]
  let Aₖ : fixedVectors (smoothInduced P σ) K.toSubgroup →ₗ[ℂ]
      fixedVectors (smoothInduced P σ) K.toSubgroup :=
    (A.comp (fixedVectors (smoothInduced P σ) K.toSubgroup).subtype).codRestrict _ hpres
  let T := (Hecke.integratedActionToFixed μ (smoothInduced P σ) hI.1 hf).comp
    ((fixedVectors (smoothInduced P σ) K.toSubgroup).subtype.comp Aₖ)
  let := hI.2 K
  have htrace : twistedDistribution μ _ hI A f = LinearMap.trace ℂ _ T := by
    have hrange : ((Hecke.integratedAction μ (smoothInduced P σ) hI.1 f).comp A).range ≤
        fixedVectors (smoothInduced P σ) K.toSubgroup := by
      rintro _ ⟨v, rfl⟩
      exact Hecke.integratedAction_mem_fixedVectors μ _ hI.1 hf (A v)
    rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ _ hrange]
    rfl
  rw [htrace, ← LinearMap.trace_conj' T e, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ← Module.Basis.coord_apply, LinearEquiv.conj_apply_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← fixedModelCoordinate_sum P σ₀ K t b j (e (T (e.symm (b j)))), map_sum]
  apply Finset.sum_congr rfl
  intro y _
  let L : SmoothFunctions P σ →ₗ[ℂ] ℂ :=
    { toFun := fun v => fixedModelCoordinate P σ₀ K t b j y (eval P σ v y)
      map_add' := fun _ _ => (fixedModelCoordinate P σ₀ K t b j y).map_add _ _
      map_smul' := fun _ _ => (fixedModelCoordinate P σ₀ K t b j y).map_smul _ _ }
  let v := e.symm (b j)
  change L (Hecke.integratedAction μ (smoothInduced P σ) hI.1 f (A v.val)) = _
  have hv : A v.val ∈ fixedVectors (smoothInduced P σ) K.toSubgroup := hpres v
  rw [Hecke.fixedLevelActionSamples_action μ K f hf.2 _ hI.1 _ hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, Finsupp.linearCombination_single]
  have hval : eval P σ v.val (rep y a) = (b j (rep y a)).val := by
    have h := congrArg (fun u : U => (u (rep y a)).val) (e.apply_symm_apply (b j))
    exact h
  have hpoint : x y a = (par y a : G) * (rep y a : G) *
      (⟨k (x y a), hk (x y a)⟩ : K) := he (x y a)
  change S.coefficients a • fixedModelCoordinate P σ₀ K t b j y
    (eval P σ (A v.val) ((y : G) * S.points a)) =
      coeff j y a • (ψ (p (par y a)) : ℂ)
  rw [hA]
  change S.coefficients a • fixedModelCoordinate P σ₀ K t b j y
    ((χ (x y a) : ℂ) • B (eval P σ v.val (x y a))) = _
  rw [hpoint, eval_mul_of_mem_fixedVectors P σ K.toSubgroup v.property,
    eval_covariant, hval, ← hpoint]
  change S.coefficients a • fixedModelCoordinate P σ₀ K t b j y
    ((χ (x y a) : ℂ) • B ((ψ (p (par y a)) : ℂ) • Ξ (p (par y a)) (b j (rep y a)).val)) = _
  rw [map_smul, map_smul, map_smul]
  simp only [coeff, smul_eq_mul]
  ring_nf

end Trace

end Langlands.BaseChange
