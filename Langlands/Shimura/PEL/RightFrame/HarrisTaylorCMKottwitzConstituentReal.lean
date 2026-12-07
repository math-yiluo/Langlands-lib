import Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityProof
import Langlands.Shimura.Unitary.HarrisUnitarySquareMeanDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryCompactAdmissibility
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisAdmissibleClosure
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRepresentation
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Representation.Unitary.TemperedComponentGNS

/-! # Real representations from the Hilbert constituents of a compact Harris quotient

For a discrete cocompact subgroup `Δ` of the Harris norm-one group `G¹`, a nonzero closed
subspace `H` of `L²(Δ \ G¹)` that is invariant and irreducible under right translation is
a continuous, topologically irreducible, unitary representation of `G¹`. Its compact-finite
vectors are the classes of the compact-finite smooth functions whose class lies in `H`. These
carry the differentiated right translation as a `(𝔤, K)`-module. With a positive multiplier on
the norm-one group and a central character of the real group, the Library's
`harrisNormOneRealRepresentation` turns these data into a `RealRepresentation`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.TraceFormula.IsotypicTrace Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A curve in a subspace whose values have a derivative in the ambient space has the same
derivative in the subspace. -/
theorem hasDerivAt_submodule_of_coe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {P : Submodule ℂ V} {f : ℝ → P} {f' : P} {t : ℝ}
    (h : HasDerivAt (fun s => (f s : V)) (f' : V) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.isLittleO_norm_left.mp ?_
  refine (Asymptotics.isLittleO_norm_left.mpr h).congr_left (fun s => ?_)
  exact Submodule.norm_coe (f s - f t - (s - t) • f')

/-- A `(𝔤, K)`-module structure transfers along a linear equivalence intertwining the
compact actions. -/
theorem isGKModule_of_linearEquiv {K : Type*} [Group K] [TopologicalSpace K]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {P : HarishChandraPair K 𝔤}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (e : W ≃ₗ[ℂ] V) (he : ∀ k w, e (τ k w) = ρ k (e w))
    {ξ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W} (hGK : P.IsGKModule τ ξ) :
    P.IsGKModule ρ (e.lieConj.toLieHom.comp ξ) := by
  have hLie (X : 𝔤) (x : V) :
      (e.lieConj.toLieHom.comp ξ) X x = e (ξ X (e.symm x)) := rfl
  have hK (k : K) (x : V) : e (τ k (e.symm x)) = ρ k x := by
    rw [he, LinearEquiv.apply_symm_apply]
  have hK' (k : K) (x : V) : e.symm (ρ k x) = τ k (e.symm x) := by
    rw [← hK, LinearEquiv.symm_apply_apply]
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := hGK
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hγ x ℓ => ?_, fun k X x => ?_⟩
  · let T : τ.IntertwiningMap ρ :=
      { toLinearMap := e.toLinearMap
        isIntertwining' := fun k => LinearMap.ext (he k) }
    have h := (FiniteVectors.isFiniteVector_map_iff T e.injective (e.symm x)).mpr
      (hfin (e.symm x))
    convert h using 1
    exact (e.apply_symm_apply x).symm
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hK] using
      hcont (e.symm x) (ℓ.comp e.toLinearMap)
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hK, ← hLie] using
      hderiv γ X hγ (e.symm x) (ℓ.comp e.toLinearMap)
  · apply e.symm.injective
    simp only [hLie, LinearEquiv.symm_apply_apply, hK']
    exact hcov k X (e.symm x)

section Constituent

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {Δ : Subgroup (HarrisUnitaryGroup n I d)} (L : HarrisUnitaryQuotientL2 n I d Δ)
  (H : Submodule ℂ (Lp ℂ 2 L.measure)) [CompleteSpace H]
  (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H)

local instance constituentRealSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- Right translation restricted to a complete invariant subspace of `L²(Δ \ G¹)`. -/
abbrev constituentAction : HarrisUnitaryGroup n I d →* (H →L[ℂ] H) :=
  restrictAction L.rightAction H hHi

theorem coe_constituentAction_apply (g : HarrisUnitaryGroup n I d) (x : H) :
    (constituentAction L H hHi g x : Lp ℂ 2 L.measure) = L.rightAction g x :=
  rfl

theorem isClosed_constituent : IsClosed (H : Set (Lp ℂ 2 L.measure)) :=
  (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace H›).isClosed

theorem inner_constituentAction (g : HarrisUnitaryGroup n I d) (x y : H) :
    inner ℂ (constituentAction L H hHi g x) (constituentAction L H hHi g y) = inner ℂ x y := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_constituentAction_apply,
    coe_constituentAction_apply, L.inner_preserving]

theorem continuous_constituentAction_apply (x : H) :
    Continuous fun g => constituentAction L H hHi g x :=
  continuous_induced_rng.mpr (L.orbit_continuous x)

theorem norm_constituentAction_apply (g : HarrisUnitaryGroup n I d) (x : H) :
    ‖constituentAction L H hHi g x‖ = ‖x‖ :=
  (LinearMap.norm_map_iff_inner_map_map (constituentAction L H hHi g).toLinearMap).mpr
    (inner_constituentAction L H hHi g) x

open scoped Matrix.Norms.Operator in
theorem isContinuousRepresentation_constituentAction :
    IsContinuousRepresentation (constituentAction L H hHi) := by
  have : LocallyCompactSpace (HarrisUnitaryGroup n I d) :=
    locallyCompactSpace_harrisUnitaryGroup (d := d)
  have : SecondCountableTopology (HarrisUnitaryGroup n I d) :=
    LinearLieGroup.secondCountableTopology_subgroup _
  let : MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
  have : BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩
  refine Langlands.Analysis.TemperedComponent.isContinuousRepresentation_of_dense _
    (fun g => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul, norm_constituentAction_apply])) Set.univ ?_
    (fun x _ => continuous_constituentAction_apply L H hHi x)
  simp only [Submodule.span_univ, Submodule.top_coe, dense_univ]

variable (hH0 : H ≠ ⊥)
  (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
    IsClosed (T : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)

include hH0 hHirr in
/-- An irreducible invariant subspace gives a topologically irreducible representation. -/
theorem isTopologicallyIrreducible_constituentAction :
    IsTopologicallyIrreducible (constituentAction L H hHi) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hH0, fun W hWc hWi => ?_⟩
  have hinj := Submodule.map_injective_of_injective H.injective_subtype
  have hclosed : IsClosed ((W.map H.subtype : Submodule ℂ (Lp ℂ 2 L.measure)) :
      Set (Lp ℂ 2 L.measure)) := by
    rw [Submodule.map_coe]
    exact (isClosed_constituent L H).isClosedEmbedding_subtypeVal.isClosedMap _ hWc
  rcases hHirr (W.map H.subtype) (Submodule.map_subtype_le H W) hclosed (by
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨constituentAction L H hHi g w, hWi g w hw, rfl⟩) with h | h
  · exact Or.inl (hinj (h.trans (Submodule.map_bot _).symm))
  · exact Or.inr (hinj (h.trans (Submodule.map_subtype_top H).symm))

include hH0 hHirr in
/-- Harish-Chandra admissibility of the constituent for the norm-one compact subgroup. -/
theorem isAdmissible_constituentAction :
    Langlands.Archimedean.IsAdmissible (constituentAction L H hHi)
      (harrisUnitaryCompact n I d) := by
  rw [harrisUnitaryCompact_eq]
  exact harrisUnitary_isAdmissible n d _ (inner_constituentAction L H hHi)
    (continuous_constituentAction_apply L H hHi)
    (isTopologicallyIrreducible_constituentAction L H hHi hH0 hHirr)

variable (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆
    Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
  (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (hn : 1 < n)
  [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]

/-- The class map from the compact-finite smooth constituent into `H`. -/
def constituentClass : harrisUnitaryConstituent L H →ₗ[ℂ] H :=
  (L.smoothEmbedding.comp (harrisUnitaryConstituent L H).subtype).codRestrict H
    (fun v => v.2.1)

theorem coe_constituentClass (v : harrisUnitaryConstituent L H) :
    (constituentClass L H v : Lp ℂ 2 L.measure) = L.smoothEmbedding v :=
  rfl

theorem constituentClass_injective : Function.Injective (constituentClass L H) :=
  fun _ _ h => Subtype.ext (L.smoothEmbedding_injective (congrArg Subtype.val h))

theorem constituentClass_compact (k : harrisUnitaryCompact n I d)
    (v : harrisUnitaryConstituent L H) :
    constituentClass L H
        (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi) k v) =
      constituentAction L H hHi k (constituentClass L H v) := by
  apply Subtype.ext
  change L.smoothEmbedding (harrisUnitarySmoothRightAction n I d Δ k v) =
    L.rightAction k (L.smoothEmbedding v)
  exact L.smoothEmbedding_equivariant k v

/-- The constituent's compact action, as an intertwining map into `H`. -/
def constituentClassIntertwining :
    (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi)).IntertwiningMap
      ((linearRepresentation (constituentAction L H hHi)).comp
        (harrisUnitaryCompact n I d).subtype) where
  toLinearMap := constituentClass L H
  isIntertwining' := fun k => LinearMap.ext (constituentClass_compact L H hHi k)

include hπ hn in
theorem constituentClass_mem_kFinite (v : harrisUnitaryConstituent L H) :
    constituentClass L H v ∈
      kFiniteVectors (linearRepresentation (constituentAction L H hHi))
        (harrisUnitaryCompact n I d) :=
  (FiniteVectors.isFiniteVector_map_iff (constituentClassIntertwining L H hHi)
    (constituentClass_injective L H) v).mpr
    ((harrisUnitaryConstituent_isGKModule (Nat.zero_lt_of_lt hn) hπ L
      (isClosed_constituent L H) hHi).1.1 v)

include hπ hn hH0 hHirr in
/-- Every compact-finite vector of `H` is the class of a compact-finite smooth function: the
constituent is dense in `H` and admissible, so the compact-finite vectors of its closure lie
in it. -/
theorem mem_range_constituentClass (x : H)
    (hx : x ∈ kFiniteVectors (linearRepresentation (constituentAction L H hHi))
      (harrisUnitaryCompact n I d)) :
    x ∈ LinearMap.range (constituentClass L H) := by
  have hAC := harrisAdmissibleClosure n I d H (constituentAction L H hHi)
  rw [← harrisUnitaryCompact_eq] at hAC
  let Wr : Subrepresentation (normCompactRepresentation (harrisUnitaryCompact n I d)
      (constituentAction L H hHi)) :=
    { toSubmodule := LinearMap.range (constituentClass L H)
      apply_mem_toSubmodule := by
        rintro k _ ⟨v, rfl⟩
        exact ⟨_, constituentClass_compact L H hHi k v⟩ }
  obtain ⟨-, hrec⟩ := hAC (inner_constituentAction L H hHi)
    (continuous_constituentAction_apply L H hHi)
    (isAdmissible_constituentAction L H hHi hH0 hHirr) Wr
    (by
      rintro _ ⟨v, rfl⟩
      exact constituentClass_mem_kFinite L H hHi π hπ hn v)
    (by
      rintro c X hc _ ⟨v, rfl⟩
      refine ⟨constituentClass L H ⟨π X v, harrisUnitaryConstituent_lie (Nat.zero_lt_of_lt hn)
        hπ L (isClosed_constituent L H) hHi X v v.2⟩, ⟨_, rfl⟩, ?_⟩
      exact hasDerivAt_submodule_of_coe (hasDerivAt_harrisUnitary_rightAction L π hπ hc v))
  have hcl : x ∈ Wr.toSubmodule.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : Subtype.val '' (Wr.toSubmodule : Set H) =
        ((harrisUnitaryConstituent L H).map L.smoothEmbedding : Set (Lp ℂ 2 L.measure)) := by
      ext y
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, v.2, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    have hd : (x : Lp ℂ 2 L.measure) ∈
        closure (((harrisUnitaryConstituent L H).map L.smoothEmbedding :
          Submodule ℂ (Lp ℂ 2 L.measure)) : Set (Lp ℂ 2 L.measure)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact harrisUnitaryConstituentDense n I d hn Δ inferInstance inferInstance L H
        (isClosed_constituent L H) hHi x.2
    rw [Set.mem_preimage]
    convert hd using 2
  exact hrec x hcl hx

/-- The compact-finite smooth constituent is linearly equivalent to the compact-finite
vectors of `H`. -/
def constituentKFiniteEquiv : harrisUnitaryConstituent L H ≃ₗ[ℂ]
    kFiniteVectors (linearRepresentation (constituentAction L H hHi))
      (harrisUnitaryCompact n I d) :=
  LinearEquiv.ofBijective ((constituentClass L H).codRestrict _
      (constituentClass_mem_kFinite L H hHi π hπ hn))
    ⟨fun v w h => constituentClass_injective L H (congrArg Subtype.val h), fun x => by
      obtain ⟨v, hv⟩ := mem_range_constituentClass L H hHi hH0 hHirr π hπ hn x x.2
      exact ⟨v, Subtype.ext hv⟩⟩

theorem coe_constituentKFiniteEquiv (v : harrisUnitaryConstituent L H) :
    ((constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn v :
      kFiniteVectors (linearRepresentation (constituentAction L H hHi))
        (harrisUnitaryCompact n I d)) : H) = constituentClass L H v :=
  rfl

/-- The differentiated right translation on the compact-finite vectors of `H`. -/
def constituentLie : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆
    Module.End ℂ (kFiniteVectors (linearRepresentation (constituentAction L H hHi))
      (harrisUnitaryCompact n I d)) :=
  (constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn).lieConj.toLieHom.comp
    (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie (Nat.zero_lt_of_lt hn) hπ L
      (isClosed_constituent L H) hHi))

theorem constituentLie_equiv (X : HarrisUnitaryLieAlgebra n I)
    (v : harrisUnitaryConstituent L H) :
    ((constituentLie L H hHi hH0 hHirr π hπ hn X
        (constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn v) :
      kFiniteVectors (linearRepresentation (constituentAction L H hHi))
        (harrisUnitaryCompact n I d)) : H) =
      constituentClass L H ⟨π X v, harrisUnitaryConstituent_lie (Nat.zero_lt_of_lt hn) hπ L
        (isClosed_constituent L H) hHi X v v.2⟩ := by
  change ((constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn
    (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie (Nat.zero_lt_of_lt hn) hπ L
      (isClosed_constituent L H) hHi) X
      ((constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn).symm
        (constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn v))) :
      kFiniteVectors (linearRepresentation (constituentAction L H hHi))
        (harrisUnitaryCompact n I d)) : H) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The compact-finite vectors of `H` with the differentiated right translation form a
`(𝔤, K)`-module. -/
theorem isGKModule_constituentLie :
    (harrisUnitaryStabilizerPair n I d).IsGKModule
      (FiniteVectors.subrepresentation ((linearRepresentation (constituentAction L H hHi)).comp
        (harrisUnitaryCompact n I d).subtype)).toRepresentation
      (constituentLie L H hHi hH0 hHirr π hπ hn) := by
  refine isGKModule_of_linearEquiv (constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn)
    (fun k v => ?_)
    (harrisUnitaryConstituent_isGKModule (Nat.zero_lt_of_lt hn) hπ L
      (isClosed_constituent L H) hHi).1
  apply Subtype.ext
  apply Subtype.ext
  change (constituentClass L H
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi) k v) :
      Lp ℂ 2 L.measure) = _
  rw [constituentClass_compact L H hHi]
  rfl

/-- On compact-finite vectors of `H`, right translation along a tangent curve has derivative
given by the differentiated action, in the norm of `L²`. -/
theorem hasDerivAt_constituentLie {γ : ℝ → HarrisUnitaryGroup n I d}
    {Y : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ Y)
    (x : kFiniteVectors (linearRepresentation (constituentAction L H hHi))
      (harrisUnitaryCompact n I d)) :
    HasDerivAt (fun t => L.rightAction (γ t) ((x : H) : Lp ℂ 2 L.measure))
      ((constituentLie L H hHi hH0 hHirr π hπ hn Y x : H) : Lp ℂ 2 L.measure) 0 := by
  obtain ⟨v, rfl⟩ := (constituentKFiniteEquiv L H hHi hH0 hHirr π hπ hn).surjective x
  rw [constituentLie_equiv, coe_constituentKFiniteEquiv]
  exact hasDerivAt_harrisUnitary_rightAction L π hπ hγ v

end Constituent

namespace KottwitzReal

open NumberField AlgebraInvolution
open scoped Classical

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {Δ : Subgroup (HarrisUnitaryGroup n (E →+* ℝ) C.distinguished)}
  [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]
  (L : HarrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished Δ)
  (π : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆
    Module.End ℂ (harrisUnitarySmoothQuotient n (E →+* ℝ) C.distinguished Δ))
  (hπ : IsHarrisUnitarySmoothQuotientDifferential n (E →+* ℝ) C.distinguished Δ π)
  (H : Submodule ℂ (Lp ℂ 2 L.measure)) [CompleteSpace H]
  (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
  (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
    IsClosed (T : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ) (s : ℂ)
  (hχ : Continuous χ)
  (hχ' : HasDerivAt
    (fun t => (χ (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ)) s 0)

/-- **The real representation of a Hilbert constituent.** An irreducible closed invariant
subspace `H` of `L²(Δ \ G¹)`, with the norm-one group acting through the Harris chart and the
positive real scalars through `χ`, is a `RealRepresentation` on the Hilbert space `H`. -/
def constituentRealRepresentation : RealRepresentation.{0, 0, 0, 0} D C :=
  harrisNormOneRealRepresentation D C (Equiv.refl (E →+* ℝ))
    (Nat.zero_lt_of_lt D.rank_gt_one) hpos χ (constituentAction L H hHi) s
    (constituentLie L H hHi hH0 hHirr π hπ D.rank_gt_one) hχ hχ'
    (isContinuousRepresentation_constituentAction L H hHi)
    (isTopologicallyIrreducible_constituentAction L H hHi hH0 hHirr)
    (isAdmissible_constituentAction L H hHi hH0 hHirr)
    (isGKModule_constituentLie L H hHi hH0 hHirr π hπ D.rank_gt_one)
    (fun hγ x => hasDerivAt_submodule_of_coe
      (hasDerivAt_constituentLie L H hHi hH0 hHirr π hπ D.rank_gt_one hγ x))

/-- On a norm-one element `g`, the real representation of `H` is right translation by the
image of `g` under the Harris norm-one chart. -/
theorem constituentRealRepresentation_action_normOne (g : normOne D.rationalInvolution) :
    (constituentRealRepresentation D C L π hπ H hHi hH0 hHirr hpos χ s hχ hχ').action g.val =
      constituentAction L H hHi (harrisNormOneChart D C hpos g) :=
  transportNormOneAction_apply_normOne D.rationalInvolution
    (harrisReindexedNormOneChart D C (Equiv.refl (E →+* ℝ)) hpos) χ
    (constituentAction L H hHi) g

end KottwitzReal

end Langlands.Shimura
