import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseChart

/-! # Recovering one spectrum from geometric split walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LocalFactor.Archimedean ArchimedeanFactors
  WeylLift WeylLift.CompactLabel Module
open private parity_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades

universe u v b

namespace PhaseCoordinate

variable {M : Type v} [Group M] [TopologicalSpace M] {σ : HilbertRepresentation.{v,b} M}

theorem Weight.unique {g : PhaseCoordinate M} {L L' : WallSpectrum}
    (h : Weight σ g L) (h' : Weight σ g L') (hn : Nontrivial σ.Space) : L = L' := by
  obtain ⟨v,hv⟩ := exists_ne (0 : σ.Space)
  obtain ⟨ℓ,_,he⟩ := exists_dual_vector' ℂ v
  have hnz : ℓ v ≠ 0 := by rw [he]; exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  cases h with
  | real d hd e =>
    cases h' with
    | real f hf e' =>
      have hp : d.parity = f.parity := by
        apply parity_eq
        have p := mul_right_cancel₀ hnz ((e ℓ (-1) (by simp) v).symm.trans (e' ℓ (-1) (by simp) v))
        simpa [d.character_eq, f.character_eq] using p
      have hc : d.character = f.character := by
        apply ContinuousMonoidHom.ext
        intro x
        apply Units.ext
        rw [d.character_eq, f.character_eq, hp, hd, hf]
      have eq : d = f := by
        cases d; cases f
        simp only at hc hp hd hf
        congr
        all_goals grind
      subst f
      rfl
  | complex d hd e =>
    cases h' with
    | complex f hf e' =>
      have hp : d.weight = f.weight := by
        apply CompactGrade.weight_eq
        intro x hx
        have p := mul_right_cancel₀ hnz ((e ℓ x hx v).symm.trans (e' ℓ x hx v))
        simpa [d.character_eq, f.character_eq, hx] using p
      have hc : d.character = f.character := by
        apply ContinuousMonoidHom.ext
        intro x
        apply Units.ext
        rw [d.character_eq, f.character_eq, hp, hd, hf]
      have eq : d = f := by
        cases d; cases f
        simp only at hc hp hd hf
        congr
        all_goals grind
      subst f
      rfl

end PhaseCoordinate

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

/-- Geometric charts with a common oriented axis and norm-one diagonal on each root ray. -/
structure PhaseWalls (S : ParabolicPair R) (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) where
  axis : Dual ℝ S.splitPart → S.splitPart
  coord : Dual ℝ S.splitPart → PhaseCoordinate S.zeroLeviSubgroup
  axis_neg : ∀ α ∈ S.rootDirections.roots, axis (-α) = -axis α
  coord_neg : ∀ α ∈ S.rootDirections.roots, coord (-α) = (coord α).opposite
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)
  steps : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      PhaseChart R χ (l.lift.ratio n.lift) (cells l) (cells n)
        ((coord α).map l.lift.levi.symm) (l.lift.split.symm (axis α))

namespace PhaseWalls

variable {cells : CompactLabel S → JacquetCell U} (W : PhaseWalls S cells χ)
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {D : RootSpectrum S}

theorem exists_chart {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    ∃ l n : CompactLabel S, PhaseChart R χ (l.lift.ratio n.lift) (cells l) (cells n)
      ((W.coord α).map l.lift.levi.symm) (l.lift.split.symm (W.axis α)) := by
  classical
  obtain ⟨i,j,hα⟩ := exists_crossing ha
  refine CompactLabel.induction (fun i j => α ∈ (labeling S).crossings i j →
    ∃ l n : CompactLabel S, PhaseChart R χ (l.lift.ratio n.lift) (cells l) (cells n)
      ((W.coord α).map l.lift.levi.symm) (l.lift.split.symm (W.axis α))) ?_ ?_ ?_ i j hα
  · intro l n h
    simp [(labeling S).crossings_empty l n h]
  · rintro X Y ⟨β,hb,hw,hy⟩ h
    rw [RootArrangement.Labeling.crossings_single hb hy, Finset.mem_singleton] at h
    subst β
    obtain ⟨l,n,_,_,hs⟩ := W.steps X Y α hb hw hy
    exact ⟨l,n,hs⟩
  · intro l m n ht h₁ h₂ h
    rw [ht.crossings_union, Finset.mem_union] at h
    exact h.elim h₁ h₂

theorem axis_ne (α : Dual ℝ S.splitPart) (ha : α ∈ S.rootDirections.roots) : W.axis α ≠ 0 := by
  obtain ⟨l,n,hs⟩ := W.exists_chart ha
  intro e
  have h := hs.rho
  rw [e, map_zero, map_zero] at h
  exact two_ne_zero h.symm

/-- The spectrum has the chart axes, the observed weights and empty lists off the roots. -/
structure Realizes (W : PhaseWalls S cells χ) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (D : RootSpectrum S) : Prop where
  axes : D.axis = W.axis
  weight : ∀ α ∈ S.rootDirections.roots, PhaseCoordinate.Weight σ (W.coord α) (D.blocks α)
  empty : ∀ α ∉ S.rootDirections.roots, D.blocks α = ⟨[]⟩

theorem exists_unique_spectrum (hn : Nontrivial σ.Space)
    (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) :
    ∃! D, W.Realizes σ D := by
  classical
  have hw (α : Dual ℝ S.splitPart) (ha : α ∈ S.rootDirections.roots) :
      ∃ L, PhaseCoordinate.Weight σ (W.coord α) L := by
    obtain ⟨l,n,h⟩ := W.exists_chart ha
    obtain ⟨L,hL⟩ := h.exists_weight (σ := l.lift.act σ) hn (fun m => hs (l.lift.levi m))
    exact ⟨L,(l.lift.phaseWeight_iff σ _ L).mp hL⟩
  let B := fun α => if ha : α ∈ S.rootDirections.roots then (hw α ha).choose else ⟨[]⟩
  have hb (α) (ha : α ∈ S.rootDirections.roots) : PhaseCoordinate.Weight σ (W.coord α) (B α) := by
    dsimp only [B]
    rw [dite_eq_left ha]
    exact (hw α ha).choose_spec
  have hd (α) (ha : α ∈ S.rootDirections.roots) : B (-α) = (B α).dual := by
    have h := hb (-α) (S.rootDirections.neg ha)
    rw [W.coord_neg α ha] at h
    exact h.unique (hb α ha).opposite hn
  refine ⟨⟨W.axis,B,W.axis_ne,W.axis_neg,hd⟩,⟨rfl,hb,fun α h => dite_eq_right h⟩,?_⟩
  intro D hD
  have h : D.blocks = B := by
    funext α
    by_cases ha : α ∈ S.rootDirections.roots
    · exact (hD.weight α ha).unique (hb α ha) hn
    · simp only [B, dite_eq_right ha, hD.empty α ha]
  have e := hD.axes
  cases D
  simp only at h e
  cases e
  cases h
  rfl

variable {W}

theorem Realizes.flagCharts (h : W.Realizes σ D) (hn : Nontrivial σ.Space) : D.FlagCharts σ cells χ := by
  obtain ⟨ℓ,hℓ,_⟩ := exists_dual_vector' ℂ (0 : σ.Space)
  have hne : ℓ.toLinearMap ≠ 0 := by
    intro e
    have he : ℓ = 0 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun e v
    simp [he] at hℓ
  refine ⟨W.generic,W.translations,?_⟩
  intro X Y α ha hw hy
  obtain ⟨l,n,hl,hn',hs⟩ := W.steps X Y α ha hw hy
  refine ⟨l,n,hl,hn',ℓ.toLinearMap,hne,?_⟩
  rw [RootSpectrum.axisAt, h.axes]
  exact hs.weighted ((l.lift.phaseWeight_iff σ _ _).mpr (h.weight α (((labeling S).chamber _).subset ha))) ℓ

end PhaseWalls
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
