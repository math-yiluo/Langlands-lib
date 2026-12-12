import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.TraceSubquotient
import Langlands.Representation.RealReductive.BiKFiniteTrace

/-!
# Equality of traces from irreducible to finite-length Harish-Chandra modules

Let `(H₁, μ₁, f₁)` and `(H₂, μ₂, f₂)` be two subgroups of `G` with measures and functions, and
suppose that `π(f₂) = ∫_{H₂} f₂(h) π(h) dμ₂(h)` is trace class on every admissible Hilbert
representation `π`. If every trace of `π(f₁)` is a trace of `π(f₂)` whenever the
Harish-Chandra module of `π` is irreducible, the same holds whenever it has finite length
(`hasTraceOn_of_hasFiniteLength`). The proof is an induction on the length of a composition
series: the closure of the last proper term of the series gives a subrepresentation with a
shorter series and an irreducible quotient, the traces over both subgroups add along the
subrepresentation and its quotient (`hasTraceOn_subquotient`), and traces are unique.

The main application (`hasTraceOn_top_of_hasFiniteLength`) takes for `f₂` a bi-`K`-finite
test function on `G`, whose integrated operator is always of finite rank
(`exists_hasTraceOn_of_mem_biKFiniteTestFunctions`), and for `f₁` a density on
`K = R.maximalCompact`.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w

section Subsingleton

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On the zero space every trace is zero. -/
theorem HasTraceOn.eq_zero_of_subsingleton [Subsingleton E] {π : G →* (E →L[ℂ] E)}
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c : ℂ}
    (hc : HasTraceOn π H μ f c) : c = 0 := by
  obtain ⟨T, -, hT, -⟩ := hc
  have hT0 : T = 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
  rw [← hT, hT0, operatorTrace_zero]

end Subsingleton

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace GKModule

variable {R : RealReductiveGroup 𝔸 G}

/-- The target of a surjective intertwiner whose kernel is a maximal proper jointly stable
subspace is irreducible. -/
theorem isIrreducible_of_covBy_top {X N : GKModule.{u, v, w} R} (F : X.Space →ₗ[ℂ] N.Space)
    (hF : X.IsIntertwiner N F) (hsurj : Function.Surjective F) (U : X.StableLattice)
    (hker : LinearMap.ker F = U.val) (hU : U ⋖ ⊤) : N.IsIrreducible := by
  refine ⟨?_, fun W hWk hWl => ?_⟩
  · have hne : U.val ≠ ⊤ := fun h => hU.lt.ne (Subtype.ext h)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ U.val := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    refine ⟨⟨F x, 0, fun h0 => hx ?_⟩⟩
    rw [← hker]
    exact LinearMap.mem_ker.mpr h0
  · let W' : X.StableLattice := ⟨W.comap F, fun k x hx => by
      change F (X.compactAction k x) ∈ W
      rw [hF.1 k x]
      exact hWk k _ hx, fun Z x hx => by
      change F (X.lieAction Z x) ∈ W
      rw [hF.2 Z x]
      exact hWl Z _ hx⟩
    have hUW : U ≤ W' := fun x hx => by
      change F x ∈ W
      rw [← hker] at hx
      rw [LinearMap.mem_ker.mp hx]
      exact W.zero_mem
    rcases hU.eq_or_eq hUW le_top with h | h
    · left
      refine eq_bot_iff.mpr fun y hy => ?_
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ W'.val := hy
      rw [h, ← hker] at hx
      exact (Submodule.mem_bot ℂ).mpr (LinearMap.mem_ker.mp hx)
    · right
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ W'.val := by rw [h]; exact Submodule.mem_top
      exact hx

end GKModule

open GKModule HilbertRepresentation

variable (R : RealReductiveGroup 𝔸 G)

/-- A Hilbert representation whose Harish-Chandra space is zero has only zero traces. -/
theorem HasTraceOn.eq_zero_of_harishChandraSpace (V : HilbertRepresentation.{v, w} G)
    (hzero : ∀ x : harishChandraSpace R V.toFrechet, x = 0) {H : Subgroup G} [MeasurableSpace H]
    [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c : ℂ} (hc : HasTraceOn V.action H μ f c) :
    c = 0 := by
  have hsub : (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) ⊆ {0} :=
    fun x hx => congrArg Subtype.val (hzero ⟨x, hx⟩)
  have hall : ∀ v : V.Space, v = 0 := fun v => by
    have hv : v ∈ closure (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) := by
      rw [(dense_harishChandraSpace R V.toFrechet).closure_eq]
      exact Set.mem_univ _
    have hv' := closure_mono hsub hv
    rwa [closure_singleton] at hv'
  have : Subsingleton V.Space := ⟨fun a b => (hall a).trans (hall b).symm⟩
  exact hc.eq_zero_of_subsingleton

variable {H₁ H₂ : Subgroup G} [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace H₂]
  [BorelSpace H₂] (μ₁ : Measure H₁) (μ₂ : Measure H₂) (f₁ f₂ : G → ℂ)

/-- The induction behind `hasTraceOn_of_hasFiniteLength`, on the length `n` of a composition
series of the Harish-Chandra module. -/
theorem hasTraceOn_of_compositionSeries
    (hex : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∃ c, HasTraceOn V.action H₂ μ₂ f₂ c)
    (hirr : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIrreducible →
        ∀ c, HasTraceOn V.action H₁ μ₁ f₁ c → HasTraceOn V.action H₂ μ₂ f₂ c)
    (n : ℕ) :
    ∀ (V : HilbertRepresentation.{v, w} G) (_ : IsAdmissibleLC V.action R.maximalCompact)
      (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
      (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
      (s : CompositionSeries (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice),
      s.length = n → s.head = ⊥ → s.last = ⊤ → ∀ c : ℂ, HasTraceOn V.action H₁ μ₁ f₁ c →
      HasTraceOn V.action H₂ μ₂ f₂ c := by
  induction n with
  | zero =>
    intro V hadm ρ dπ h s hn hh hl c hc
    obtain ⟨c', hc'⟩ := hex V hadm
    have hbt : (⊥ : (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice) = ⊤ :=
      hh.symm.trans ((congrArg s (Fin.ext (by rw [Fin.val_zero, Fin.val_last, hn]))).trans hl)
    have hzero : ∀ x : harishChandraSpace R V.toFrechet, x = 0 := fun x => by
      have hx : x ∈ ((⊤ : (GKModule.ofRepresentation V.toFrechet ρ dπ h).StableLattice).val) :=
        True.intro
      rw [← hbt] at hx
      exact hx
    rwa [HasTraceOn.eq_zero_of_harishChandraSpace R V hzero hc,
      ← HasTraceOn.eq_zero_of_harishChandraSpace R V hzero hc']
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
    have hU : IsGKSubmodule ρ dπ U.val := U.prop
    obtain ⟨Fs, hFs, hFsinj, hFsrange⟩ := exists_intertwiner_subRep R V hadm h U.val hU
    obtain ⟨Fq, hFq, hFqsurj, hFqker⟩ := exists_intertwiner_quotientRep R V hadm h U.val hU
    have hsplit := fun (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
        (f : G → ℂ) => hasTraceOn_subquotient (subRep R V hadm h U.val hU) V
      (quotientRep R V hadm h U.val hU) H μ f
      (V.restrictSubIncl _ (isClosed_hcClosure R V U.val) (hcClosure_invariant R V hadm h U.val hU))
      (V.quotMap R.maximalCompact R.maximalCompactHaar _ (isClosed_hcClosure R V U.val)
        (hcClosure_invariant R V hadm h U.val hU))
      (fun _ _ => rfl) (V.quotMap_intertwines _ _ _ _ _)
      (V.restrictSubIncl_injective _ _ _) (V.quotMap_surjective _ _ _ _ _)
      (by rw [range_restrictSubIncl, ker_quotMap])
    obtain ⟨a, b, ha, hb, rfl⟩ := hsplit H₁ μ₁ f₁ c hc
    obtain ⟨c', hc'⟩ := hex V hadm
    obtain ⟨a', b', ha', hb', rfl⟩ := hsplit H₂ μ₂ f₂ c' hc'
    -- the subrepresentation, by induction
    have : CompleteSpace (subRep R V hadm h U.val hU).Space :=
      HilbertRepresentation.completeSpace _
    have ha₂ : HasTraceOn (subRep R V hadm h U.val hU).action H₂ μ₂ f₂ a := by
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
      exact ih (subRep R V hadm h U.val hU) (isAdmissibleLC_subRep R V hadm h U.val hU)
        (harishChandraKAction R _) (harishChandraLieAction R _)
        (isHarishChandraModuleOf_harishChandra R _) t' rfl ht'h ht'l a ha
    -- the irreducible quotient
    have hb₂ : HasTraceOn (quotientRep R V hadm h U.val hU).action H₂ μ₂ f₂ b := by
      have hlast : toFun (Fin.last (n + 1)) = ⊤ := hl
      have hcov : U ⋖ ⊤ := by
        rw [← hlast, ← Fin.succ_last]
        exact step (Fin.last n)
      refine hirr _ (isAdmissibleLC_quotientRep R V hadm h U.val hU) _ _
        (isHarishChandraModuleOf_harishChandra R _) ?_ b hb
      exact isIrreducible_of_covBy_top (X := X) Fq hFq hFqsurj U hFqker hcov
    rw [ha'.eq ha₂, hb'.eq hb₂] at hc'
    exact hc'

/-- **Traces from irreducible to finite-length Harish-Chandra modules.** Suppose that
`π(f₂)` (integrated over `H₂` against `μ₂`) has a trace on every admissible Hilbert
representation `π`, and that every trace of `π(f₁)` (over `H₁`, against `μ₁`) is a trace of
`π(f₂)` whenever the Harish-Chandra module of `π` is irreducible. Then the same holds whenever
the Harish-Chandra module of `π` has finite length. -/
theorem hasTraceOn_of_hasFiniteLength
    (hex : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∃ c, HasTraceOn V.action H₂ μ₂ f₂ c)
    (hirr : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIrreducible →
        ∀ c, HasTraceOn V.action H₁ μ₁ f₁ c → HasTraceOn V.action H₂ μ₂ f₂ c)
    (V : HilbertRepresentation.{v, w} G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    (hfin : (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength)
    (c : ℂ) (hc : HasTraceOn V.action H₁ μ₁ f₁ c) : HasTraceOn V.action H₂ μ₂ f₂ c := by
  let X := GKModule.ofRepresentation V.toFrechet ρ dπ h
  obtain ⟨s, hs, hs'⟩ := gkCompositionSeries X.compactAction X.lieAction hfin.1 hfin.2 ⊥ ⊤ bot_le
  exact hasTraceOn_of_compositionSeries R μ₁ μ₂ f₁ f₂ hex hirr s.length V hadm ρ dπ h s rfl hs hs'
    c hc

/-- **Traces of a bi-`K`-finite test function from those of a density on `K`.** If `f` is a
bi-`K`-finite test function on `G` and, on every admissible Hilbert representation `π` with
irreducible Harish-Chandra module, every trace of `π(h) = ∫_K h(k) π(k) dk` is the trace of
`π(f) = ∫_G f(g) π(g) dμ(g)`, then the same holds on every admissible Hilbert representation
whose Harish-Chandra module has finite length. -/
theorem hasTraceOn_top_of_hasFiniteLength [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : f ∈ R.biKFiniteTestFunctions) (h₁ : G → ℂ)
    (hirr : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIrreducible →
        ∀ c, HasTraceOn V.action R.maximalCompact R.maximalCompactHaar h₁ c →
          HasTraceOn V.action ⊤ μ f c)
    (V : HilbertRepresentation.{v, w} G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    (hfin : (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength)
    (c : ℂ) (hc : HasTraceOn V.action R.maximalCompact R.maximalCompactHaar h₁ c) :
    HasTraceOn V.action ⊤ μ f c :=
  hasTraceOn_of_hasFiniteLength R R.maximalCompactHaar μ h₁ f
    (fun W hW => exists_hasTraceOn_of_mem_biKFiniteTestFunctions R W hW μ hf) hirr V hadm ρ dπ h
    hfin c hc

end Langlands.RealReductive
