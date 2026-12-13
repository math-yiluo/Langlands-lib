import Langlands.Global.AdelicIntertwiningLineContinuation
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion

/-! # Regular values of a meromorphic intertwining operator on a transverse line -/

noncomputable section

universe u

open Set Filter
open scoped Topology
set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

/-- A meromorphic continuation of `I` from a right half-plane with prescribed
holomorphic values `f` on `S`. -/
def HasMeromorphicLineTrace (I f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ (σ : ℝ) (M : ℂ → ℂ), Meromorphic M ∧ (∀ z : ℂ, σ < z.re → M z = I z) ∧
    ∀ z ∈ S, AnalyticAt ℂ M z ∧ M z = f z

variable {X ι : Type*} [AddCommGroup X] [Module ℂ X]
  {L : ι → X →ₗ[ℂ] ℂ} {R : Set ι} {f g : X → ℂ} {D E O : Set X}

/-- Transfer the local root denominators from one model to another by agreement
on an open patch. Neither holomorphy domain has to contain the other. -/
theorem HasRootHyperplanePoles.transfer_of_open
    (hp : HasRootHyperplanePoles L R f D) (hf : IsMeromorphicInCoordinatesOn f D)
    (hg : IsMeromorphicInCoordinatesOn g E)
    (ho : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' O))
    (hne : O.Nonempty) (heq : EqOn f g O) : HasRootHyperplanePoles L R g E := by
  let : FiniteDimensional ℂ X := hf.1
  let n := Module.finrank ℂ X
  let e : (Fin n → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  have he : EqOn f g (D ∩ E) := hf.eqOn_of_eqOn_open hg e (ho n e)
    (hne.preimage e.surjective) (fun _ hx => heq hx.1)
  apply (hp.mono (inter_subset_left (s := D) (t := E))).of_eqOn_of_isMeromorphicInCoordinatesOn
    inter_subset_right _ hg (fun _ hx => he hx)
  intro m b
  rw [preimage_inter]
  exact (hf.2 m b).2.1.inter_of_isOpen_left (hg.2 m b).2.1 (hf.2 m b).1

/-- The restriction to a transverse line keeps the holomorphic values of `f`.
The open set `O` provides the initial right half-plane. -/
theorem HasRootHyperplanePoles.lineTrace (hp : HasRootHyperplanePoles L R f D)
    (hf : IsMeromorphicInCoordinatesOn f D)
    (ho : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen (e ⁻¹' O))
    (hd : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), DifferentiableOn ℂ (f ∘ e) (e ⁻¹' O))
    (v : X) (hv : ∀ β ∈ R, L β v ≠ 0) (σ : ℝ) (hσ : ∀ z : ℂ, σ < z.re → z • v ∈ O)
    (I : ℂ → ℂ) (hI : ∀ z : ℂ, σ < z.re → f (z • v) = I z) :
    HasMeromorphicLineTrace I (fun z => f (z • v)) {z : ℂ | z • v ∈ D} := by
  have hf' : IsMeromorphicInCoordinatesOn f (D ∪ O) :=
    hf.union_of_differentiableOn ho hd (fun _ _ => rfl)
  have hp' := hp.of_eqOn_of_isMeromorphicInCoordinatesOn subset_union_left
    (fun n e => (hf.2 n e).2.1) hf' (fun _ _ => rfl)
  obtain ⟨M, hM, hval⟩ := exists_meromorphic_smul_line_of_hasRootHyperplanePoles hf' hp' v hv
  refine ⟨σ, M, hM, fun z hz => (hval z (Or.inr (hσ z hz))).trans (hI z hz), fun z hz =>
    ⟨?_, hval z (Or.inl hz)⟩⟩
  let : FiniteDimensional ℂ X := hf.1
  let n := Module.finrank ℂ X
  let e : (Fin n → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  let l : ℂ → Fin n → ℂ := fun t => t • e.symm v
  have hel (t : ℂ) : e (l t) = t • v := by simp [l]
  have hl : Differentiable ℂ l := differentiable_id.smul_const _
  obtain ⟨hDo, -, hfd, -⟩ := isMeromorphicOn_iff.mp (hf.2 n e)
  have hz' : l z ∈ e ⁻¹' D := by rw [mem_preimage, hel]; exact hz
  have hn := hl.continuous.continuousAt (hDo.mem_nhds hz')
  have ha : AnalyticAt ℂ ((f ∘ e) ∘ l) z :=
    (hfd.comp hl.differentiableOn (mapsTo_preimage l _)).analyticAt hn
  apply ha.congr
  filter_upwards [hn] with t ht
  rw [Function.comp_apply, Function.comp_apply, hel, hval t (Or.inl (by
    change e (l t) ∈ D at ht
    rw [hel] at ht
    exact ht))]

end Langlands.Analysis.Meromorphic

open CategoryTheory AlgebraicGeometry Set
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
open Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

set_option maxHeartbeats 800000 in
/-- A meromorphic scalar model for an intertwining evaluation, agreeing with the
ordinary integral in a sufficiently regular region, gives its holomorphic values
on every transverse, eventually regular line through the origin. -/
theorem intertwiningOperator_lineTrace
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) (l' : M' ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmul : IsIso (subgroupMultiplication l' iV))
    (hπ : l' ≫ π' = 𝟙 M') (hw : IsWeylConjugation p l q l' w c)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    (φ : AdelicGroupPoints F G → ℂ) (hKmax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho)
    (hφ : IsAutomorphicFunctionOn F G hs hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (v : ComplexCharacterParameter F P) (hv : IsTransverseRegularParameterLine r hA hT v)
    (g : AdelicGroupPoints F G) {H : ComplexCharacterParameter F P → ℂ}
    {E : Set (ComplexCharacterParameter F P)} (hH : IsMeromorphicInCoordinatesOn H E)
    (R₂ : ℝ) (hR₂ : ∀ lam, r.IsRegularParameter hA hT R₂ lam →
      H lam = hK.intertwiningOperator hK' iU l iV c π' w φ lam g) :
    HasMeromorphicLineTrace (fun z : ℂ => hK.intertwiningOperator hK' iU l iV c π' w φ (z • v) g)
      (fun z => H (z • v)) {z : ℂ | z • v ∈ E} := by
  obtain ⟨k, ψ, coeff, D, hcoeff, ⟨R₀, hR₀⟩, hpole⟩ :=
    intertwiningRootHyperplaneContinuation F G P M U Q M' V A p iU l a r hA hT
      q iV l' π' w c hG hU hQ hV hl' hmul hπ hw K hK hK' rho hs hcalc φ hKmax hrho hφ
  obtain ⟨R₁, hR₁⟩ := intertwiningRegularHolomorphy F G P M U Q M' V A p iU l a r hA hT
    q iV l' π' w c hG hU hQ hV hl' hmul hw K hK hK' rho hs hcalc φ hKmax hrho hφ
  let R := max (max R₀ R₁) R₂
  let O : Set (ComplexCharacterParameter F P) := {lam | r.IsRegularParameter hA hT R lam}
  obtain ⟨σ, hσ⟩ := hv.2 R
  let f (lam : ComplexCharacterParameter F P) := ∑ i, coeff i lam * ψ i g
  let I (lam : ComplexCharacterParameter F P) := hK.intertwiningOperator hK' iU l iV c π' w φ lam g
  have he : EqOn H I O := fun lam hlam =>
    hR₂ lam fun β hβ => (le_max_right _ R₂).trans_lt (hlam β hβ)
  have he' : EqOn f H O := fun lam hlam =>
    (hR₀ lam (fun β hβ => ((le_max_left R₀ R₁).trans (le_max_left _ R₂)).trans_lt
      (hlam β hβ)) g).symm.trans (he hlam).symm
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := hH.1
  have hO (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
      IsOpen (e ⁻¹' O) := isOpen_setOf_isRegularParameter r hA hT hG R e
  have hfd (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
      DifferentiableOn ℂ (H ∘ e) (e ⁻¹' O) := by
    have hsub : e ⁻¹' O ⊆ {z | r.IsRegularParameter hA hT R₁ (e z)} := by
      intro z hz
      change r.IsRegularParameter hA hT R (e z) at hz
      exact fun β hβ => ((le_max_right R₀ R₁).trans (le_max_left _ R₂)).trans_lt (hz β hβ)
    exact ((hR₁ n e g).mono hsub).congr (fun z hz => he hz)
  have hne : O.Nonempty := ⟨_, hσ (σ + 1) (by simp)⟩
  suffices hp : HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots H E from
    hp.lineTrace hH hO hfd v hv.1 σ hσ _ (fun z hz => he (hσ z hz))
  rcases isEmpty_or_nonempty (Fin k) with hempty | hneK
  · apply (hasRootHyperplanePoles_const 0).transfer_of_open
      (isMeromorphicInCoordinatesOn_const 0) hH hO hne
    intro x hx
    rw [← he' hx]
    simp [f]
  have hD := (hcoeff (Classical.choice hneK)).isOpenDenseInCoordinates
  have hf : IsMeromorphicInCoordinatesOn f D :=
    isMeromorphicInCoordinatesOn_sum' Finset.univ (h := fun j lam => coeff j lam * ψ j g)
      hD fun j _ => (hcoeff j).mul_const' hD (ψ j g)
  have hp : HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots f D := by
    intro n e s₀
    obtain ⟨S, m, W, hS, hW, hsW, hq⟩ := hpole n e s₀
    obtain ⟨H, hH, hEH⟩ := hq g
    exact ⟨S, m, W, hS, hW, hsW, H, hH, hEH⟩
  exact hp.transfer_of_open hf hH hO hne he'

end Langlands.Global
