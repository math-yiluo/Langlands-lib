import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.TraceAdditivityStatement
import Langlands.Representation.RealReductive.TraceInfinitesimalEquivalence
import Langlands.Representation.RealReductive.TraceSubquotient

/-!
# Additivity of integrated traces

This file proves `TraceAdditivityStatement`. Its first two clauses are
`hasTraceOn_subquotient` (additivity along a closed invariant subspace) and
`hasTraceOn_eq_of_isEquivalent` (equality of traces of infinitesimally equivalent admissible
representations, for groups of inner type).

For the third clause, `TraceAdditivity.hcTrace Y` is the trace of `π(f)` on any admissible
Hilbert representation whose Harish-Chandra module is isomorphic to `Y` and whose integrated
operator is trace class, and `0` if there is none; by the second clause it does not depend on the
choice. The sum of `hcTrace` over the factors of a composition series defines an additive map on
the Grothendieck group (`exists_addMonoidHom_factorSum`). For an admissible `V` with trace-class
`π(f)`, this sum equals the trace of `π(f)` (`TraceAdditivity.factorSum_hcTrace`), by induction on
the length of the series: the last proper term `U` of the series has closure a closed invariant
subspace of `V`, the subrepresentation on it has Harish-Chandra module `U` and the quotient has
Harish-Chandra module the last factor (`exists_intertwiner_subRep`,
`exists_intertwiner_quotientRep`), and the traces add along the subspace and its quotient.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace TraceAdditivity

open GKModule HilbertRepresentation

variable (R : RealReductiveGroup 𝔸 G) [MeasurableSpace (⊤ : Subgroup G)]
  [BorelSpace (⊤ : Subgroup G)] (μ : Measure (⊤ : Subgroup G)) (f : G → ℂ)

/-- `Y` is isomorphic to the Harish-Chandra module of an admissible Hilbert representation whose
integrated operator `π(f)` is trace class with trace `c`. -/
def IsRealization (Y : GKModule.{u, v, w} R) (c : ℂ) : Prop :=
  ∃ (V : HilbertRepresentation.{v, w} G) (_ : IsAdmissibleLC V.action R.maximalCompact)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
    (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsEquivalent Y ∧
      HasTraceOn V.action ⊤ μ f c

open Classical in
/-- The trace of `π(f)` on an admissible Hilbert realization of `Y`, and `0` if there is none. -/
def hcTrace (Y : GKModule.{u, v, w} R) : ℂ :=
  if h : ∃ c, IsRealization R μ f Y c then h.choose else 0

variable {R μ f}

theorem hcTrace_eq (hR : R.IsInnerType) {Y : GKModule.{u, v, w} R} {c : ℂ}
    (hc : IsRealization R μ f Y c) : hcTrace R μ f Y = c := by
  have hex : ∃ c, IsRealization R μ f Y c := ⟨c, hc⟩
  rw [hcTrace, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨V, hV, ρ, dπ, h, he, ht⟩ := hex.choose_spec
  obtain ⟨W, -, ρ', dπ', h', he', ht'⟩ := hc
  exact hasTraceOn_eq_of_isEquivalent R hR μ f V W hV ρ dπ h ρ' dπ' h' (he.trans he'.symm) ht ht'

theorem hcTrace_congr (hR : R.IsInnerType) (Y Y' : GKModule.{u, v, w} R)
    (hY : Y.IsEquivalent Y') : hcTrace R μ f Y = hcTrace R μ f Y' := by
  by_cases hex : ∃ c, IsRealization R μ f Y c
  · obtain ⟨c, V, hV, ρ, dπ, h, he, ht⟩ := hex
    rw [hcTrace_eq hR ⟨V, hV, ρ, dπ, h, he, ht⟩, hcTrace_eq hR ⟨V, hV, ρ, dπ, h, he.trans hY, ht⟩]
  · have hex' : ¬ ∃ c, IsRealization R μ f Y' c := by
      rintro ⟨c, V, hV, ρ, dπ, h, he, ht⟩
      exact hex ⟨c, V, hV, ρ, dπ, h, he.trans hY.symm, ht⟩
    rw [hcTrace, hcTrace, dite_eq_right_of_eq_false (eq_false hex),
      dite_eq_right_of_eq_false (eq_false hex')]

/-- If the Harish-Chandra module of `V` is zero, the trace of `π(f)` is zero. -/
theorem hasTraceOn_eq_zero (V : HilbertRepresentation.{v, w} G)
    (hzero : ∀ x : harishChandraSpace R V.toFrechet, x = 0) {c : ℂ}
    (hc : HasTraceOn V.action ⊤ μ f c) : c = 0 := by
  have hsub : (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) ⊆ {0} :=
    fun x hx => congrArg Subtype.val (hzero ⟨x, hx⟩)
  have hall : ∀ v : V.Space, v = 0 := fun v => by
    have hv : v ∈ closure (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) := by
      rw [(dense_harishChandraSpace R V.toFrechet).closure_eq]
      exact Set.mem_univ _
    have hv' := closure_mono hsub hv
    rwa [closure_singleton] at hv'
  have : Subsingleton V.Space := ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨T, -, hT, -⟩ := hc
  have hT0 : T = 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
  rw [← hT, hT0, operatorTrace_zero]

/-- **Traces as sums over composition factors.** For an admissible Hilbert representation `V`
whose integrated operator `π(f)` is trace class with trace `c`, the sum of `hcTrace` over the
factors of a composition series of its Harish-Chandra module from `⊥` to `⊤` is `c`. -/
theorem factorSum_hcTrace (hR : R.IsInnerType) (n : ℕ) :
    ∀ (V : HilbertRepresentation.{v, w} G) (_ : IsAdmissibleLC V.action R.maximalCompact)
      (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
      (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
      (s : CompositionSeries (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice),
      s.length = n → s.head = ⊥ → s.last = ⊤ → ∀ c : ℂ, HasTraceOn V.action ⊤ μ f c →
      factorSum (hcTrace R μ f) (GKModule.ofRepresentation V.toFrechet ρ dπ h) s = c := by
  induction n with
  | zero =>
    intro V hadm ρ dπ h s hn hh hl c hc
    have : IsEmpty (Fin s.length) := by rw [hn]; infer_instance
    have hsum : factorSum (hcTrace R μ f) (GKModule.ofRepresentation V.toFrechet ρ dπ h) s = 0 :=
      Fintype.sum_empty _
    rw [hsum]
    have hbt : (⊥ : (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice) = ⊤ :=
      hh.symm.trans ((congrArg s (Fin.ext (by rw [Fin.val_zero, Fin.val_last, hn]))).trans hl)
    refine (hasTraceOn_eq_zero (R := R) V (fun x => ?_) hc).symm
    have hx : x ∈ ((⊤ : (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice).val) :=
      True.intro
    rw [← hbt] at hx
    exact hx
  | succ n ih =>
    intro V hadm ρ dπ h s hn hh hl c hc
    obtain ⟨len, toFun, step⟩ := s
    change len = n + 1 at hn
    subst hn
    let X := GKModule.ofRepresentation V.toFrechet ρ dπ h
    let U : X.StableLattice := toFun (Fin.last n).castSucc
    let t : CompositionSeries X.StableLattice :=
      { length := n
        toFun := fun i => toFun i.castSucc
        step := fun i => step i.castSucc }
    have hsplit : factorSum (hcTrace R μ f) X ⟨n + 1, toFun, step⟩ =
        factorSum (hcTrace R μ f) X t +
          hcTrace R μ f (X.subquotient U (toFun (Fin.last (n + 1)))) := by
      change ∑ i : Fin (n + 1), _ = _
      rw [Fin.sum_univ_castSucc]
      rfl
    refine hsplit.trans ?_
    -- the subrepresentation and the quotient
    have hU : IsGKSubmodule ρ dπ U.val := U.prop
    obtain ⟨Fs, hFs, hFsinj, hFsrange⟩ := exists_intertwiner_subRep R V hadm h U.val hU
    obtain ⟨Fq, hFq, hFqsurj, hFqker⟩ := exists_intertwiner_quotientRep R V hadm h U.val hU
    obtain ⟨a, b, ha, hb, rfl⟩ := hasTraceOn_subquotient (subRep R V hadm h U.val hU) V
      (quotientRep R V hadm h U.val hU) ⊤ μ f
      (V.restrictSubIncl _ (isClosed_hcClosure R V U.val) (hcClosure_invariant R V hadm h U.val hU))
      (V.quotMap R.maximalCompact R.maximalCompactHaar _ (isClosed_hcClosure R V U.val)
        (hcClosure_invariant R V hadm h U.val hU))
      (fun _ _ => rfl) (V.quotMap_intertwines _ _ _ _ _)
      (V.restrictSubIncl_injective _ _ _) (V.quotMap_surjective _ _ _ _ _)
      (by rw [range_restrictSubIncl, ker_quotMap]) c hc
    congr 1
    · -- the sum over the factors below `U`
      let M := hilbertGKModule R (subRep R V hadm h U.val hU)
      let Fs' : M.Space →ₗ[ℂ] X.Space := Fs
      have hFs' : M.IsIntertwiner X Fs' := hFs
      have hFsinj' : Function.Injective Fs' := hFsinj
      have hFsrange' : LinearMap.range Fs' = U.val := hFsrange
      have ht : ∀ i, (t i).val ≤ LinearMap.range Fs' := fun i => by
        rw [hFsrange']
        exact CompositionSeries.le_last (s := t) i
      let t' := seriesComap Fs' hFs' hFsinj' t ht
      have ht'h : t'.head = ⊥ := by
        change stableComap Fs' hFs' (toFun 0) = ⊥
        rw [show toFun 0 = ⊥ from hh]
        refine Subtype.ext ?_
        change Submodule.comap Fs' ⊥ = ⊥
        rw [Submodule.comap_bot]
        exact LinearMap.ker_eq_bot.mpr hFsinj'
      have ht'l : t'.last = ⊤ := by
        refine Subtype.ext ?_
        change Submodule.comap Fs' U.val = ⊤
        rw [← hFsrange']
        exact eq_top_iff.mpr fun x _ => LinearMap.mem_range_self Fs' x
      refine (factorSum_seriesComap (hcTrace R μ f) (hcTrace_congr hR) Fs' hFs' hFsinj' t
        ht).symm.trans ?_
      exact ih (subRep R V hadm h U.val hU) (isAdmissibleLC_subRep R V hadm h U.val hU)
        (harishChandraKAction R _) (harishChandraLieAction R _)
        (isHarishChandraModuleOf_harishChandra R _) t' rfl ht'h ht'l a ha
    · -- the last factor
      have hlast : toFun (Fin.last (n + 1)) = ⊤ := hl
      rw [hlast]
      have heq : (X.subquotient U ⊤).IsEquivalent
          (hilbertGKModule R (quotientRep R V hadm h U.val hU)) := by
        refine isEquivalent_quotientOf _ (X.isGKSubmodule_comap U ⊤)
          (Fq ∘ₗ (⊤ : X.StableLattice).val.subtype)
          ⟨fun k (x : (⊤ : X.StableLattice).val) => hFq.1 k x.1,
            fun Z (x : (⊤ : X.StableLattice).val) => hFq.2 Z x.1⟩
          (fun y => ?_) ?_
        · obtain ⟨x, hx⟩ := hFqsurj y
          exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
        · ext (x : (⊤ : X.StableLattice).val)
          change Fq x.1 = 0 ↔ x.1 ∈ U.val
          have key : ∀ y, y ∈ LinearMap.ker Fq ↔ y ∈ U.val := fun y => by
            rw [hFqker]; exact Iff.rfl
          exact LinearMap.mem_ker.symm.trans (key x.1)
      refine (hcTrace_congr hR _ _ heq).trans ?_
      exact hcTrace_eq hR ⟨quotientRep R V hadm h U.val hU,
        isAdmissibleLC_quotientRep R V hadm h U.val hU, harishChandraKAction R _,
        harishChandraLieAction R _, isHarishChandraModuleOf_harishChandra R _,
        isEquivalent_refl _, hb⟩

end TraceAdditivity

open TraceAdditivity GKModule

/-- **`TraceAdditivityStatement` holds**: traces of admissible Hilbert representations are
additive along closed invariant subspaces, agree under infinitesimal equivalence, and factor
through the Grothendieck group of finite-length Harish-Chandra modules. -/
theorem traceAdditivity (R : RealReductiveGroup 𝔸 G) [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] : TraceAdditivityStatement.{u, v, w} R := by
  intro hR μ _ f _ _ Admissible HasTrace
  refine ⟨fun W V Q i q _ hi hq hinj hsurj hex c hc =>
      hasTraceOn_subquotient W V Q ⊤ μ f i q hi hq hinj hsurj hex c hc,
    fun V W hV _ ρV dV hV' ρW dW hW' heq a b ha hb =>
      hasTraceOn_eq_of_isEquivalent R hR μ f V W hV ρV dV hV' ρW dW hW' heq ha hb, ?_⟩
  obtain ⟨Θ, hΘ⟩ := exists_addMonoidHom_factorSum (hcTrace R μ f) (hcTrace_congr hR)
  refine ⟨Θ, fun V hV ρ dπ h => ?_⟩
  intro X hX c hc
  obtain ⟨s, hs, hs'⟩ := gkCompositionSeries X.compactAction X.lieAction hX.2.1 hX.2.2 ⊥ ⊤ bot_le
  rw [hΘ ⟨X, hX⟩ s hs hs']
  exact factorSum_hcTrace hR s.length V hV ρ dπ h s rfl hs hs' c hc

end Langlands.RealReductive
