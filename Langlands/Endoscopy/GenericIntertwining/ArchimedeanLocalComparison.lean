import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseInvariant

/-! # Ordinary and twisted comparisons from separate charts at adjacent walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
  SmoothModel.PhaseCoordinate

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {a : ℝˣ}

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {cells : CompactLabel S → JacquetCell U} {W : PhaseWalls S cells χ}
  {D : RootSpectrum S} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}

private theorem PhaseWalls.ground_on_roots (h : ∀ j, W.Over a j) :
    ∀ α ∈ S.rootDirections.roots, (W.coord α).Over a := by
  have hp (α) (ha : α ∈ (labeling S).pos (baseLabel S)) : (W.coord α).Over a := by
    obtain ⟨i,j,hij⟩ := exists_crossing (((labeling S).chamber (baseLabel S)).subset ha)
    exact h j α (((labeling S).mem_crossings _ _).mpr ⟨ha,(((labeling S).mem_crossings _ _).mp hij).2⟩)
  intro α ha
  by_cases hx : α ∈ (labeling S).pos (baseLabel S)
  · exact hp _ hx
  · have hn := hp (-α) ((((labeling S).chamber (baseLabel S)).neg_mem ha).mpr hx)
    rwa [W.coord_neg α ha, over_opposite] at hn

theorem PhaseWalls.Realizes.detected (h : W.Realizes σ D) (ha : ∀ j, W.Over a j) :
    D.Detected σ a := by
  intro α hα
  obtain ⟨X,Y,hx,hw,hy⟩ := exists_adjacent hα
  obtain ⟨l,n,hl,hn,s⟩ := W.steps X Y α hx hw hy
  rw [hl] at hx
  rw [hl,hn] at hy
  have hg := W.ground_on_roots ha α hα
  have p := s.rayPhase ((over_map _ _ _).mpr hg) hx hy
  rw [map_cancel l.lift.levi.apply_symm_apply, LinearEquiv.apply_symm_apply] at p
  exact ⟨_,h.axes.symm ▸ p,h.weight α hα⟩

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {t : S.ComplexDual}
  {j : CompactLabel S} {A : j.lift.Operator (onZero π) t}

/-- A nonempty set of detected spectra, all giving the comparison with this one operator. -/
structure LocalComparison (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (t : S.ComplexDual)
    (a : ℝˣ) (j : CompactLabel S) (A : j.lift.Operator (onZero π) t) : Prop where
  exists_spectrum : ∃ D : RootSpectrum S, D.Detected (onZero π) a
  comparison : ∀ D : RootSpectrum S, D.Detected (onZero π) a →
    D.FlagComparison π cells χ t a (groundScale a) (groundScale_pos a) j A

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

omit [BorelSpace G] in
theorem localComparison_iff (h : D.Detected (onZero π) a) (hn : Nontrivial π.Space) :
    LocalComparison π cells χ t a j A ↔
    D.FlagComparison π cells χ t a (groundScale a) (groundScale_pos a) j A := by
  refine ⟨fun c => c.comparison D h, fun c => ⟨⟨D,h⟩,?_⟩⟩
  intro E k
  refine ⟨c.form,?_,c.equations⟩
  intro I hm
  rw [k.splitMeasure_eq h hn,k.groundProduct_eq h hn] at hm
  exact c.common I hm

omit [BorelSpace G] in
/-- Uniqueness even across different auxiliary cell systems at the same ground scale. -/
theorem LocalComparison.unique {B : j.lift.Operator (onZero π) t}
    {V : Subgroup G} {cells' : CompactLabel S → JacquetCell V} {χ' : V →* ℂˣ}
    (h : LocalComparison π cells χ t a j A) (k : LocalComparison π cells' χ' t a j B) : A = B := by
  obtain ⟨D,d⟩ := h.exists_spectrum
  have r := d.realTrace j
  have e := (h.comparison D d).common r.splitData r.splitData.matches_self A
  exact ((k.comparison D d).common r.splitData r.splitData.matches_self A).mp (e.mpr rfl)

end SmoothModel

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary) {cells : CompactLabel P.pair → JacquetCell U}
  (C : LocalCharts P.pair cells χ a) (h : CuspidalJacquetExistence.{u,v,b}) {j : CompactLabel P.pair}

include hl C h

theorem ordinary_local (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (he : π.IsEquivalent (w.actFull π)) :
    ∃! A, LocalComparison π cells χ (P.phaseParameter hi hu) a ⟨P.pair,w,hk⟩ A := by
  have d := (P.phaseSpectrum_spec hl hi hu C.walls).detected C.walls_over
  obtain ⟨A,hA,_⟩ := P.ordinary_phase hl hi hu C.walls h w hk (C.walls_over _) he
  have c := (localComparison_iff d hi.1).mpr hA
  exact ⟨A,c,fun _ hB => hB.unique c⟩

theorem twisted_local {τ : G ≃* G} {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) :
    ∃! A, LocalComparison π cells χ (P.phaseParameter hi hu) a j A := by
  have d := (P.phaseSpectrum_spec hl hi hu C.walls).detected C.walls_over
  obtain ⟨A,hA,_⟩ := P.twisted_phase hl hi hu C.walls h (C.walls_over _) hτ he
  have c := (localComparison_iff d hi.1).mpr hA
  exact ⟨A,c,fun _ hB => hB.unique c⟩

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
