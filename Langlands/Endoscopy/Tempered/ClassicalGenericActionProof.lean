import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Tempered.LeviNormalizationProof
import Langlands.Endoscopy.Tempered.ResidualSlotProof
import Langlands.Endoscopy.Tempered.CycleNormalizationProof
import Langlands.Endoscopy.Tempered.SelfMapFixesGenericProof
import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof
import Langlands.Endoscopy.Classification.StandardDescentProof

/-! # From the tempered Levi identity to the generic action

The residual factor is normalized by `residualSlot` and every cycle factor by
`cycleNormalization`. The resulting factor extensions are assembled into one family
and `leviNormalization` identifies the paired Levi maps with their tensor product, up
to the residual units. Applied to a second lift differing by a central element, which
induces the same conjugation of the Levi, it gives the same linear maps. The Levi
functionals are then invariant, so `openCellComparison` compares the Jacquet values at
zero and `selfMapFixesGeneric` gives the conclusion on generic summands. The degree
bounds come from `standardDescent`. -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification

universe u v w i g r o a j t m y l e d h b x s k

/-- Comparison of two Jacquet values at zero for representations `τ` and `τ'` on the
same carrier, along an equivalence `τ' ≃ τ` carrying the first Levi functional to the
second. The representation equalities at zero are substituted before the comparison
`openCellComparison` is applied. -/
theorem jacquetValue_comp_map {G : Type h} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {U : Subgroup G} (C : JacquetCell U) (χ : U →* ℂˣ) (P : Parabolic G)
    {X : Type x} [AddCommGroup X] [Module ℂ X] {τ τ' : Representation ℂ P.M X}
    (q : τ'.Equiv τ) {ω ω' : Module.Dual ℂ X}
    {Λ : functionals U χ (P.ind τ)} {Λ' : functionals U χ (P.ind τ')}
    (hΛ : JacquetValue C χ P τ ω Λ) (hΛ' : JacquetValue C χ P τ' ω' Λ')
    (hrank : Module.finrank ℂ (functionals U χ (P.ind τ')) = 1)
    (hP : IsClosed (P.P : Set G)) (hdom : IsClosed (C.domain : Set G))
    (hemb : Topology.IsOpenEmbedding
      (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)))
    (hker : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain))
    (hsmooth : IsSmooth (τ'.comp P.split.projection))
    (hω : ω.comp q.toLinearMap = ω') (hω' : ω' ≠ 0) :
    Λ.val.comp (P.map q).toLinearMap = Λ'.val := by
  obtain ⟨L, π, Ω, S, A, hL, hc, rfl, hΩ⟩ := hΛ
  obtain ⟨L', π', Ω', S', A', hL', hc', rfl, hΩ'⟩ := hΛ'
  obtain rfl := eq_of_heq hΩ
  obtain rfl := eq_of_heq hΩ'
  exact openCellComparison C χ P L L' π π' ω ω' Ω Ω' S A S' A' q hc hc' hrank hP hdom hemb
    hL hL' hker hsmooth hω hω'

/-- Two lifts whose representatives differ on the right by an element of the center of
the Levi induce the same conjugation of the Levi. -/
theorem Lift.levi_eq_of_mul_center {G : Type h} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {P : Parabolic G} (w w' : Lift P P)
    (z : P.M) (hz : z ∈ Subgroup.center P.M) (hw : w'.rep = w.rep * z) :
    w'.levi = w.levi := by
  refine ContinuousMulEquiv.ext fun n => Subtype.ext ?_
  change w'.rep * (n : G) * w'.rep⁻¹ = w.rep * (n : G) * w.rep⁻¹
  have hc : (z : G) * (n : G) = (n : G) * (z : G) :=
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp hz n).symm)
  rw [hw]
  calc w.rep * (z : G) * (n : G) * (w.rep * (z : G))⁻¹
      = w.rep * ((z : G) * (n : G)) * (z : G)⁻¹ * w.rep⁻¹ := by group
    _ = w.rep * ((n : G) * (z : G)) * (z : G)⁻¹ * w.rep⁻¹ := by rw [hc]
    _ = w.rep * (n : G) * w.rep⁻¹ := by group

/-- The degree bounds: the residual index and every general linear block indexed by a
cycle coordinate are strictly smaller than `G₀` in standard degree. -/
theorem classicalGenericAction_degree {Q : Type u} (G₀ : Index Q) (M : G₀.ProperLevi)
    {ι : Type b} (r : ι) (n len : ι → ℕ)
    (pos : (Σ i : {i // i ≠ r}, Fin (len i.val + 1)) ≃ Fin M.blocks.length)
    (hpos : ∀ i k, M.blocks.get (pos ⟨i, k⟩) = n i.val) :
    M.residual.Smaller G₀ ∧ ∀ i, i ≠ r → n i < G₀.degree := by
  obtain ⟨_, hd⟩ := standardDescent Q
  refine ⟨(hd G₀ M).1, fun i hi => ?_⟩
  rw [← hpos ⟨i, hi⟩ 0]
  exact (hd G₀ M).2 _ (List.get_mem _ _)

/-- The comparison with the residual factor given by its normalized form: a total
matching relation, nonzero weights, units `p a` and extensions `T a` of the residual
factors with the grouped character identity and fixing every residual Whittaker
functional after scaling by `p a`. These are exactly the conclusions of
`residualSlot`. -/
theorem classicalGenericAction_of_residual
    {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
    {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (P : Parabolic G) (w : Lift P P)
    [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
    [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
    {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι) (n len : ι → ℕ) (sign : ι → ZMod 2)
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
    (α : P.M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i)
    (hν : ν.map α = Measure.pi μ) (hθ : ∀ h i, α (w.levi h) i = θ i (α h i))
    (hfin : ∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h)
    {J : Type j} [Fintype J] [DecidableEq J] [Nonempty J]
    {X : J → Type x} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (π : ∀ a, Representation ℂ P.M (X a)) (hπ : ∀ a, IsAdmissible (π a))
    (A : ∀ a, (w.act (π a)).Equiv (π a))
    {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
    (ρ : ∀ a i, Representation ℂ (H i) (V a i))
    (e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom))
    (hρ : ∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible)
    (hdist : Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
      (FiniteTensor.external (ρ d))))
    (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (N : ∀ i, Subgroup (H i))
    (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀)
    (haxis : ∀ i h, α (axis i h) = Pi.mulSingle i (h : H i))
    (hχ : ∀ i h, χ₀ (axis i h) = ψ i h)
    (c : J → ℂ) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop)
    (hres : (∀ f, ∃ z, Match r f z) ∧ (∀ a, c a ≠ 0) ∧
      ∃ (p : J → ℂˣ) (T : ∀ a, Extension (θ r) (ρ a r)),
        (∀ f z, Match r f z → ∑ a, c a * (p a : ℂ) *
          twistedDistribution (μ r) (ρ a r) (hρ a r).1 (T a).toLinearMap f = z) ∧
        ∀ a (ℓ : functionals (N r) (ψ r) (ρ a r)),
          ℓ.val.comp ((p a : ℂ) • (T a).toLinearMap) = ℓ.val)
    (hcyc : ∀ i, i ≠ r → ∀ a, IsGLCycle.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i)
      (θ i) (N i) (ψ i) (ρ a i) (Match i))
    (hsum : ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
      ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
        (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
          ∏ i, z i) :
    (∃ (p : J → ℂˣ) (T : ∀ a i, Extension (θ i) (ρ a i)),
        (∀ a i (ℓ : functionals (N i) (ψ i) (ρ a i)),
          ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (T a i).toLinearMap) = ℓ.val) ∧
        ∀ a y, e a (A a y) =
          (p a : ℂ) • PiTensorProduct.map (fun i => (T a i).toLinearMap) (e a y)) ∧
      (∀ (w' : Lift P P) (A' : ∀ a, (w'.act (π a)).Equiv (π a)),
        (∃ z : P.M, z ∈ Subgroup.center P.M ∧ w'.rep = w.rep * z) →
        (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
          ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A' a).toLinearMap
            (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
              ∏ i, z i) →
        w'.levi = w.levi ∧ ∀ a, (A' a).toLinearMap = (A a).toLinearMap) ∧
      (∀ a (ω : functionals U₀ χ₀ (π a)), ω.val.comp (A a).toLinearMap = ω.val) ∧
      ∀ (U : Subgroup G) (χ : U →* ℂˣ) (C : JacquetCell U)
        (R : ∀ a, (P.ind (π a)).IntertwiningMap (P.ind (w.act (π a))))
        (Δ : ∀ a, Splitting.{h, max h x, s, k} (P.ind (π a))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ a, Nontrivial (functionals U χ (P.ind (π a))) →
          Module.finrank ℂ (functionals U χ (P.ind (π a))) = 1 ∧
          Module.finrank ℂ (functionals U χ (P.ind (w.act (π a)))) = 1 ∧
          IsSmooth ((w.act (π a)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π a)) (Ω : functionals U χ (P.ind (π a)))
            (Ωw : functionals U χ (P.ind (w.act (π a)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π a) ω.val Ω ∧
            JacquetValue C χ P (w.act (π a)) ω.val Ωw ∧
            w.WhittakerEquation (π a) (R a) Ω Ωw) →
        FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ U χ := by
  obtain ⟨hMr, hc, p, Tr, hTr, hTrW⟩ := hres
  -- the cycle factors, normalized by `cycleNormalization`
  have hcyc' : ∀ i, i ≠ r → ∀ a, (∀ f, ∃ z, Match i f z) ∧ ∃ B : Extension (θ i) (ρ a i),
      (∀ f z, Match i f z → twistedDistribution (μ i) (ρ a i) (hρ a i).1 B.toLinearMap f = z) ∧
      ∀ ℓ : functionals (N i) (ψ i) (ρ a i), ℓ.val.comp B.toLinearMap = ℓ.val :=
    fun i hi a => cycleNormalization.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i) (θ i)
      (N i) (ψ i) (ρ a i) (hρ a i).1 (Match i) (hcyc i hi a)
  choose hMc Bc hBc hBcW using hcyc'
  -- the assembled family of factor extensions
  obtain ⟨T, hTr', hTc⟩ : ∃ T : ∀ a i, Extension (θ i) (ρ a i),
      (∀ a, T a r = Tr a) ∧ ∀ a i (hi : i ≠ r), T a i = Bc i hi a :=
    ⟨fun a i => if hi : i = r then hi ▸ Tr a else Bc i hi a,
      fun a => dite_eq_left rfl, fun a i hi => dite_eq_right hi⟩
  have hM : ∀ i f, ∃ z, Match i f z := by
    intro i
    by_cases hi : i = r
    · subst hi
      exact hMr
    · exact hMc i hi (Classical.arbitrary J)
  have hresid : ∀ f z, Match r f z → ∑ a, c a * (p a : ℂ) *
      twistedDistribution (μ r) (ρ a r) (hρ a r).1 (T a r).toLinearMap f = z := by
    simpa only [hTr'] using hTr
  have hcycid : ∀ i, i ≠ r → ∀ a f z, Match i f z →
      twistedDistribution (μ i) (ρ a i) (hρ a i).1 (T a i).toLinearMap f = z := by
    intro i hi a f z hfz
    rw [hTc a i hi]
    exact hBc i hi a f z hfz
  have hfix : ∀ a i (ℓ : functionals (N i) (ψ i) (ρ a i)),
      ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (T a i).toLinearMap) = ℓ.val := by
    intro a i ℓ
    by_cases hi : i = r
    · subst hi
      rw [ite_eq_left rfl, hTr' a]
      exact hTrW a ℓ
    · rw [ite_eq_right hi, one_smul, hTc a i hi]
      exact hBcW i hi a ℓ
  -- the Levi normalization for `w`
  have hL : ∀ a, _ := fun a => leviNormalization.{h, b, m, j, y, x} P w ν r μ α θ hν hθ hfin
    π hπ A ρ (fun a i => (hρ a i).1) e (fun a i => (hρ a i).2) hdist c p T Match hM hsum
    hresid hcycid a (hc a)
  have hlev : ∀ a (ω : functionals U₀ χ₀ (π a)), ω.val.comp (A a).toLinearMap = ω.val :=
    fun a => ((hL a).2 U₀ χ₀ N ψ axis haxis hχ).2 (hfix a)
  refine ⟨⟨p, T, hfix, fun a y => (hL a).1 y⟩, ?_, hlev, ?_⟩
  · -- central change of lift
    rintro w' A' ⟨z, hz, hw⟩ hsum'
    have hlevi : w'.levi = w.levi := Lift.levi_eq_of_mul_center w w' z hz hw
    refine ⟨hlevi, fun a => ?_⟩
    have hθ' : ∀ h i, α (w'.levi h) i = θ i (α h i) := by
      rw [hlevi]
      exact hθ
    have hfin' : ∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w'.levi)^[z] h = h := by
      rw [hlevi]
      exact hfin
    have hL' := leviNormalization.{h, b, m, j, y, x} P w' ν r μ α θ hν hθ' hfin'
      π hπ A' ρ (fun a i => (hρ a i).1) e (fun a i => (hρ a i).2) hdist c p T Match hM hsum'
      hresid hcycid a (hc a)
    refine LinearMap.ext fun y => (e a).toLinearEquiv.injective ?_
    exact (hL'.1 y).trans ((hL a).1 y).symm
  · -- the generic summands
    intro U χ C R Δ hP hdom hemb hker hgen
    apply selfMapFixesGeneric.{h, x, j, s, k} P w π R A Δ U χ
    · exact fun a ha => (hgen a ha).1
    · intro a ha
      obtain ⟨_, hrank', hsm, ω, Ω, Ωw, hω, hΩ, hJ, hJw, hW⟩ := hgen a ha
      refine ⟨Ω, Ωw, hΩ, hW, ?_⟩
      exact jacquetValue_comp_map C χ P (A a) hJ hJw hrank' hP hdom hemb hker hsm (hlev a ω)
        (fun h0 => hω (Subtype.ext h0))

/-- The connected generic-action comparison for a proper tempered Levi in product
coordinates. -/
theorem classicalGenericAction :
    ClassicalGenericActionStatement.{u, v, w, i, g, r, o, a, j, t, m, y, l, e, d, h, b, x, s, k} := by
  intro W _ _ K B D G₀ M allowed hE hT F _ E _ _ _ _ _ σ hσ G _ _ _ _ _ _ _ P w _ _ _ _ ν _
    ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hν hθ hfin J _ _ _ X _ _ π hπ A
    V _ _ ρ e hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hslot hcyc hsum
  have hres := residualSlot.{u, v, w, i, g, r, o, a, j, t, m, y} B D G₀ M allowed hE hT (μ r)
    (θ r) (N r) (ψ r) (fun a => ρ a r) (fun a => (hρ a r).1) c (Match r) hslot
  have hdeg := classicalGenericAction_degree G₀ M r n len pos hpos
  exact ⟨hdeg.1, hdeg.2, classicalGenericAction_of_residual σ hσ P w ν r n len sign μ α θ hν
    hθ hfin π hπ A ρ e hρ hdist U₀ χ₀ N ψ axis haxis hχ c Match hres hcyc hsum⟩

end Langlands.Endoscopy.Tempered
