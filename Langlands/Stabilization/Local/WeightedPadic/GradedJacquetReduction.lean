import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetInputs
import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceReduction
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof

/-! # Assembling a graded lift from normalized Jacquet traces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}

/-- The induction map with the given chart measures works for every coordinate system. -/
theorem isInduction (formula : CentreInduction.NormalizedTrace.{u})
    (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N) (Q : SourceLevi M N) :
    IsInduction.{u} Q (induce Q) := by
  intro B _ _ Γ d hd τ _ R P hR hP s
  apply LinearMap.ext
  intro f
  exact (formula Q d τ hM hN hd R P hR hP s f
    (Q.L.chart.constantTest M.D.ω M.D.continuous f) (fun _ => rfl)).symm

omit [CharZero F] in
private def piece (C : Chart M) : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ (S : Series.{u} C) (s : RealTorus C.lattice),
    x = inducingTrace (M := M) S.action s}

private theorem zeroSeries (hM : AdmissibleCharacter M) (C : Chart M)
    (hI : IsInduction.{u} C.Q (induce C.Q)) (τ : TemperedOmega.{u} C.N)
    (hi : τ.π.IsIrreducible) : ∃ S : Series.{u} C,
      induce C.Q τ.trace = inducingTrace (M := M) S.action 0 := by
  obtain ⟨⟨R, hR, _⟩, hP⟩ := twistedInduction.{u,0,0} C.Q C.d τ hM C.full
  obtain ⟨P, h, _⟩ := (hP R hR).1
  refine ⟨⟨τ, hi, P, R, hR, h⟩, ?_⟩
  have hz : τ.traceAt C.d 0 = τ.trace := LinearMap.ext (TraceCriterion.traceAt_zero C.d τ)
  rw [← hz]
  exact hI C.d C.full τ hi R P hR h 0

private theorem induce_mem_piece (formula : CentreInduction.NormalizedTrace.{u})
    (span : IrreducibleSpan.{u}) (hM : AdmissibleCharacter M) (C : Chart M) :
    tempered.{u} C.N ≤ (piece.{u} C).comap (induce C.Q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨τ, rfl⟩
  refine (Submodule.span_le.mpr ?_) (span C.character τ)
  rintro _ ⟨σ, hi, rfl⟩
  obtain ⟨S, hS⟩ := zeroSeries hM C (isInduction formula hM C.character C.Q) σ hi
  exact Submodule.subset_span ⟨S, 0, hS⟩

private theorem induce_mem_proper (formula : CentreInduction.NormalizedTrace.{u})
    (span : IrreducibleSpan.{u}) (hM : AdmissibleCharacter M) (hN : AdmissibleCharacter N)
    (Q : SourceLevi M N) (hd : Lie.dimension N.G < Lie.dimension M.G)
    (τ : TemperedOmega.{u} N) : induce Q τ.trace ∈ proper.{u} M := by
  obtain ⟨full, ⟨e⟩⟩ := (hasLatticeCoordinates N).2.2
  let C : Chart M := { N := N, character := hN, Q := Q, space := _, lattice := _, full := full, d := e }
  have h : induce C.Q τ.trace ∈ piece.{u} C :=
    induce_mem_piece formula span hM C (Submodule.subset_span ⟨τ, rfl⟩)
  suffices piece.{u} C ≤ proper.{u} M from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨S, s, rfl⟩
  obtain ⟨R, hR, hP⟩ := S.induces
  exact Submodule.subset_span ⟨C.N, C.Q, hd, C.character, C.space, C.add, C.moduleReal,
    C.lattice, C.d, C.full, S.τ, S.irr, R, S.action, hR, hP, s, rfl⟩

/-- Proper tempered vanishing forces vanishing on all the smaller covariant terms. -/
theorem kills_lower (formula : CentreInduction.NormalizedTrace.{u})
    (span : IrreducibleSpan.{u}) (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (hM : AdmissibleCharacter M)
    {f : Tests M} (hf : Kills f (proper.{u} M)) : Kills f (lower M) := by
  intro x hx
  unfold lower at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, Q, hd, hN, t, ht, rfl⟩ := hx
    let g := Q.L.chart.constantTest M.D.ω M.D.continuous f
    apply density N hN t ht g
    intro p
    apply (TraceCriterion.normalized_zero_iff p g).mp
    apply ((kernel N hN).1 g).mpr _ p
    intro τ
    exact hf _ (induce_mem_proper formula span hM hN Q hd τ)
  | zero => rfl
  | add _ _ _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | smul _ _ _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- The transfer equation for arbitrary admissible twisted operators, with scalar `c`. -/
def Transfers (Q : SourceLevi M N) (L : Tests N →ₗ[ℂ] Tests M) (c : ℂ) : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (rationalPoints M.G) V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V),
    (∀ a v, ρ (rationalPoints.mapEquiv M.α a) (A v) = (M.D.ω a : ℂ) • A (ρ a v)) →
    ∀ t, IsJacquetTrace Q ρ A t → (BaseChange.twistedDistribution M.D.dg ρ hρ A).comp L = c • t

/-- Realize simultaneous Jacquet tests on a basis, then extend by linearity. -/
theorem linearRealization (realize : Realization.{u}) (hM : AdmissibleCharacter M)
    (hN : AdmissibleCharacter N) (Q : SourceLevi M N) (c : ℂ) :
    ∃ L : Tests N →ₗ[ℂ] Tests M, Transfers.{u} Q L c := by
  let b := Module.Free.chooseBasis ℂ (Tests N)
  choose φ hφ using fun i => realize hM hN Q (b i)
  refine ⟨c • b.constr ℂ φ, ?_⟩
  intro V _ _ ρ hρ A hA t ht
  apply b.ext
  intro i
  rw [LinearMap.comp_apply, LinearMap.smul_apply, b.constr_basis ℂ φ i, map_smul,
    hφ i ρ hρ A hA t ht, LinearMap.smul_apply]

private theorem seriesTransfer {Q : SourceLevi M N} {L : Tests N →ₗ[ℂ] Tests M} {c : ℂ}
    (hL : Transfers.{u} Q L c) (hM : AdmissibleCharacter M)
    {D : Chart M} (S : Series.{u} D) (s : RealTorus D.lattice) {t : Dist N}
    (ht : IsJacquetTrace Q (S.action.ρ s) (S.action.origin s) t) :
    (inducingTrace (M := M) S.action s).comp L = c • t := by
  obtain ⟨R, hR, hP⟩ := S.induces
  have hc := (((twistedInduction.{u,0,0} D.Q D.d S.τ hM D.full).2 R hR).2 S.action hP).2.1
  exact hL _ (S.action.admissible s) (S.action.origin s) (hc s) t ht

/-- Extract a family of pairwise incomparable values that dominates the given family. -/
private theorem extract {α β : Type*} [Preorder β] (s : Finset α) (p : α → β) :
    ∃ (k : ℕ) (a : Fin k → α), (∀ i, a i ∈ s) ∧
      (∀ i j, p (a i) ≤ p (a j) → i = j) ∧ ∀ x ∈ s, ∃ i, p x ≤ p (a i) := by
  let R (t : Finset α) := ∀ x ∈ s, ∃ y ∈ t, p x ≤ p y
  let T := s.powerset.filter R
  have hs : s ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr le_rfl, fun x hx => ⟨x, hx, le_rfl⟩⟩
  obtain ⟨t, ht, min⟩ := T.exists_min_image Finset.card ⟨s, hs⟩
  obtain ⟨hts, hcov⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  let e := (Fintype.equivFin t).symm
  refine ⟨_, fun i => (e i).val, fun i => sub (e i).property, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hji : (e j).val ≠ (e i).val := fun h => hne (e.injective (Subtype.ext h.symm))
    apply (Finset.card_erase_lt_of_mem (e i).property).not_ge
    apply min
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    by_cases he : y = (e i).val
    · subst y
      exact ⟨_, Finset.mem_erase.mpr ⟨hji, (e j).property⟩, hxy.trans hij⟩
    exact ⟨_, Finset.mem_erase.mpr ⟨he, hy⟩, hxy⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hxy

private theorem charts (fin : FiniteCharts.{u}) (hM : AdmissibleCharacter M) (n : ℕ) :
    ∃ (k : ℕ) (C : Fin k → Chart M), (∀ i, Lie.dimension (C i).N.G = n) ∧
      (∀ i j, piece.{u} (C i) ≤ piece.{u} (C j) → i = j) ∧
      ∀ (D : Chart M), Lie.dimension D.N.G = n → ∀ S : Series.{u} D, ∀ s,
        ∃ i, inducingTrace (M := M) S.action s ∈ piece.{u} (C i) := by
  obtain ⟨m, B, _, hB⟩ := fin M hM
  let T := Finset.univ.filter (fun j : Fin m => Lie.dimension (B j).N.G = n)
  obtain ⟨k, a, ha, hn, hc⟩ := extract T (fun j => piece.{u} (B j))
  refine ⟨k, fun i => B (a i), fun i => (Finset.mem_filter.mp (ha i)).2, hn, ?_⟩
  intro D hd S s
  obtain ⟨j, R, hdj, c, t, p, r, y, _, h⟩ := hB D S
  obtain ⟨i, hi⟩ := hc j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj.trans hd⟩)
  refine ⟨i, hi ?_⟩
  rw [h s]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨R, t + r s, rfl⟩))

/-- Normalize a transfer at a single chart by the diagonal multiplicity. -/
private theorem single (formula : CentreInduction.NormalizedTrace.{u})
    (span : IrreducibleSpan.{u}) (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (realize : Realization.{u}) (mackey : Mackey.{u})
    (hM : AdmissibleCharacter M) (C : Chart M) :
    ∃ L : Tests C.N →ₗ[ℂ] Tests M,
      (∃ r : ℕ, 0 < r ∧ Transfers.{u} C.Q L (r : ℂ)⁻¹) ∧
      (∀ x ∈ piece.{u} C, ∃ y ∈ tempered.{u} C.N, induce C.Q y = x ∧
        ∀ g, Kills g (proper.{u} C.N) → x (L g) = y g) ∧
      (∀ D : Chart M, Lie.dimension D.N.G ≤ Lie.dimension C.N.G →
        (Lie.dimension D.N.G < Lie.dimension C.N.G ∨ ¬piece.{u} D ≤ piece.{u} C) →
        ∀ x ∈ piece.{u} D, ∀ g, Kills g (proper.{u} C.N) → x (L g) = 0) := by
  obtain ⟨r, hr, _, diag⟩ := mackey hM C C le_rfl
  have pos := hr rfl
  obtain ⟨L, hL⟩ := linearRealization realize hM C.character C.Q (r : ℂ)⁻¹
  have kill := @kills_lower.{u} F _ _ _ _ _ C.N formula span kernel density C.character
  refine ⟨L, ⟨r, pos, hL⟩, ?_, ?_⟩
  · intro x hx
    unfold piece at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, s, rfl⟩ := hx
      obtain ⟨t, ht, y, hy, hlow⟩ := diag S s
      have hy' : ∑ i, y i ∈ tempered.{u} C.N := Submodule.sum_mem _ (fun i _ => (hy i).1)
      refine ⟨(r : ℂ)⁻¹ • ∑ i, y i, (tempered.{u} C.N).smul_mem _ hy', ?_, ?_⟩
      · rw [map_smul, map_sum, Finset.sum_congr rfl (fun i _ => (hy i).2)]
        have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
          inv_smul_smul₀ hn]
      · intro g hg
        have eq := kill hg _ hlow
        rw [LinearMap.sub_apply, sub_eq_zero] at eq
        rw [← LinearMap.comp_apply, seriesTransfer hL hM S s ht,
          LinearMap.smul_apply, eq, LinearMap.smul_apply]
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, fun _ _ => rfl⟩
    | add x z _ _ hx hz =>
      obtain ⟨y, hy, ey, py⟩ := hx
      obtain ⟨w, hw, ew, pw⟩ := hz
      refine ⟨y + w, Submodule.add_mem _ hy hw, by rw [map_add, ey, ew], ?_⟩
      intro g hg
      rw [LinearMap.add_apply, LinearMap.add_apply, py g hg, pw g hg]
    | smul c x _ hx =>
      obtain ⟨y, hy, ey, py⟩ := hx
      refine ⟨c • y, Submodule.smul_mem _ _ hy, by rw [map_smul, ey], ?_⟩
      intro g hg
      rw [LinearMap.smul_apply, LinearMap.smul_apply, py g hg]
  · intro D hd hor
    obtain ⟨m, _, hlt, off⟩ := mackey hM C D hd
    have hm : m = 0 := by
      rcases hor with h | h
      · exact hlt h
      by_contra hm
      apply h
      apply Submodule.span_le.mpr
      rintro _ ⟨S, s, rfl⟩
      obtain ⟨_, _, y, hy, _⟩ := off S s
      obtain ⟨ht, he⟩ := hy ⟨0, Nat.pos_of_ne_zero hm⟩
      rw [← he]
      exact induce_mem_piece formula span hM C ht
    subst m
    intro x hx g hg
    unfold piece at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, s, rfl⟩ := hx
      obtain ⟨t, ht, y, _, hlow⟩ := off S s
      have ht0 : t ∈ lower C.N := by simpa using hlow
      rw [← LinearMap.comp_apply, seriesTransfer hL hM S s ht, LinearMap.smul_apply,
        kill hg t ht0, smul_zero]
    | zero => rfl
    | add _ _ _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul _ _ _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- The two requirements on the witnesses cut out a subspace of the ambient dual. -/
private def simultaneous {k : ℕ} (C : Fin k → Chart M)
    (L : ∀ i, Tests (C i).N →ₗ[ℂ] Tests M) (n : ℕ) : Submodule ℂ (Dist M) where
  carrier := {x | ∃ y : ∀ i, Dist (C i).N, (∀ i, y i ∈ tempered.{u} (C i).N) ∧
    x - ∑ i, induce (C i).Q (y i) ∈ below.{u} M n ∧
    ∀ i g, Kills g (proper.{u} (C i).N) → x (L i g) = y i g}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, ?_, fun _ _ _ => rfl⟩
    simp
  add_mem' := by
    rintro x z ⟨y, hy, hxy, py⟩ ⟨w, hw, hzw, pw⟩
    refine ⟨fun i => y i + w i, fun i => Submodule.add_mem _ (hy i) (hw i), ?_, ?_⟩
    · simp only [map_add, Finset.sum_add_distrib, add_sub_add_comm]
      exact Submodule.add_mem _ hxy hzw
    · intro i g hg
      rw [LinearMap.add_apply, LinearMap.add_apply, py i g hg, pw i g hg]
  smul_mem' := by
    rintro c x ⟨y, hy, hxy, py⟩
    refine ⟨fun i => c • y i, fun i => Submodule.smul_mem _ c (hy i), ?_, ?_⟩
    · simp only [map_smul, ← Finset.smul_sum, ← smul_sub]
      exact Submodule.smul_mem _ _ hxy
    · intro i g hg
      rw [LinearMap.smul_apply, LinearMap.smul_apply, py i g hg]

/-- The selected lifts realize the normalized Jacquet trace on every admissible
pair with such a trace, up to the reciprocal of a positive integer. -/
theorem withRealization (formula : CentreInduction.NormalizedTrace.{u})
    (fin : FiniteCharts.{u}) (span : IrreducibleSpan.{u}) (kernel : TemperedTraceStatement.{u,0})
    (density : TwistedDensityStatement) (realize : Realization.{u}) (mackey : Mackey.{u})
    (M : SourceSpace F) (hM : AdmissibleCharacter M) (n : ℕ) (_hn : n < Lie.dimension M.G) :
    ∃ (k : ℕ) (N : Fin k → SourceSpace F) (Q : ∀ i, SourceLevi M (N i))
      (I : ∀ i, Dist (N i) →ₗ[ℂ] Dist M) (L : ∀ i, Tests (N i) →ₗ[ℂ] Tests M),
    (∀ i, AdmissibleCharacter (N i) ∧ Lie.dimension (N i).G = n ∧
      IsInduction.{u} (Q i) (I i) ∧ I i = induce (Q i) ∧
      ∃ r : ℕ, 0 < r ∧ Transfers.{u} (Q i) (L i) (r : ℂ)⁻¹) ∧
    ∀ x ∈ below.{u} M (n + 1), ∃ y : ∀ i, Dist (N i),
      (∀ i, y i ∈ tempered.{u} (N i)) ∧ x - ∑ i, I i (y i) ∈ below.{u} M n ∧
      ∀ i g, Kills g (proper.{u} (N i)) → x (L i g) = y i g := by
  obtain ⟨k, C, dim, anti, cover⟩ := charts fin hM n
  choose L hL using fun i => single formula span kernel density realize mackey hM (C i)
  refine ⟨k, fun i => (C i).N, fun i => (C i).Q, fun i => induce (C i).Q, L, ?_, ?_⟩
  · exact fun i => ⟨(C i).character, dim i, isInduction formula hM (C i).character _,
      rfl, (hL i).1⟩
  suffices below.{u} M (n + 1) ≤ simultaneous.{u} C L n from fun x hx => this hx
  apply Submodule.span_le.mpr
  rintro x ⟨N, Q, hd, hN, B, add, modR, Γ, d, full, τ, hi, R, P, hR, hP, s, hx⟩
  let D : Chart M := { N := N, character := hN, Q := Q, space := B, lattice := Γ,
                       full := full, d := d }
  let S : Series.{u} D := ⟨τ, hi, P, R, hR, hP⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | heq
  · refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, ?_, ?_⟩
    · simp only [map_zero, Finset.sum_const_zero, sub_zero]
      exact Submodule.subset_span ⟨N, Q, hlt, hN, B, add, modR, Γ, d, full, τ, hi,
        R, P, hR, hP, s, hx⟩
    · intro i g hg
      have hd' : Lie.dimension D.N.G < Lie.dimension (C i).N.G := (dim i).symm ▸ hlt
      exact (hL i).2.2 D hd'.le (.inl hd') x (Submodule.subset_span ⟨S, s, hx⟩) g hg
  · obtain ⟨i, hxi⟩ := cover D heq S s
    have hix : x ∈ piece.{u} (C i) := hx.symm ▸ hxi
    obtain ⟨y, hy, ey, py⟩ := (hL i).2.1 x hix
    let z := Pi.single (M := fun j => Dist (C j).N) i y
    have zi : z i = y := Pi.single_eq_same _ _
    have zj (j) (hj : j ≠ i) : z j = 0 := Pi.single_eq_of_ne hj _
    refine ⟨z, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rwa [zi]
      rw [zj j hj]
      exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by rw [zj j hj, map_zero]),
        zi, ey, sub_self]
      exact Submodule.zero_mem _
    · intro j g hg
      by_cases hj : j = i
      · subst j
        rw [zi, py g hg]
      rw [zj j hj]
      exact (hL j).2.2 (C i) ((dim i).trans (dim j).symm).le
        (.inr (fun h => hj (anti i j h).symm)) x hix g hg

/-- The graded Jacquet criterion for the dimension filtration. -/
theorem reduction : Reduction.{u} := by
  intro formula fin span kernel density realize mackey F _ _ _ _ _ M hM n hn
  obtain ⟨k, N, Q, I, L, h, hx⟩ :=
    withRealization formula fin span kernel density realize mackey M hM n hn
  exact ⟨k, N, Q, I, L, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩, hx⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
