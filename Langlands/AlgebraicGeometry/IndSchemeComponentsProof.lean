import Langlands.AlgebraicGeometry.IndSchemeComponents
import Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof

/-! # Connected components by passage to a common stage -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)
    {x y z : F.obj (CommAlgCat.of K K)}

private theorem stage_noetherian (hp : P.FiniteType) (n : ℕ) :
    letI := P.stageTopology n
    NoetherianSpace (P.StagePoints n) := by
  have : LocallyOfFiniteType (P.X n).hom := (hp n).1
  have : QuasiCompact (P.X n).hom := (hp n).2
  have : IsNoetherian (P.X n).left := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (P.X n).hom
    __ := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom }
  let _ := P.stageTopology n
  have hi : _root_.Topology.IsInducing (P.stageValue n) := ⟨rfl⟩
  exact hi.noetherianSpace

private theorem component_step (n : ℕ) (h : P.sameStageComponent n x y) :
    P.sameStageComponent (n + 1) x y := by
  let _ := P.stageTopology n
  let _ := P.stageTopology (n + 1)
  let i : P.StagePoints n → P.StagePoints (n + 1) := fun a => a ≫ P.step n
  have hi : Continuous i := by
    apply continuous_induced_rng.mpr
    exact (P.step n).left.continuous.comp (continuous_induced_dom (f := P.stageValue n))
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨i a, i b, (P.compatible n _ a).trans ha, (P.compatible n _ b).trans hb,
    hi.mapsTo_connectedComponent a hab⟩

private theorem component_mono {m n : ℕ} (hle : m ≤ n) (h : P.sameStageComponent m x y) :
    P.sameStageComponent n x y := by
  induction hle with
  | refl => exact h
  | step _ ih => exact component_step P _ ih

private theorem component_symm {n : ℕ} (h : P.sameStageComponent n x y) :
    P.sameStageComponent n y x := by
  let _ := P.stageTopology n
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨b, a, hb, ha, connectedComponent_eq_iff_mem.mp (connectedComponent_eq hab)⟩

private theorem component_trans {m n : ℕ} (h : P.sameStageComponent m x y)
    (h' : P.sameStageComponent n y z) : P.sameStageComponent (max m n) x z := by
  let _ := P.stageTopology (max m n)
  obtain ⟨a, b, ha, hb, hab⟩ := component_mono P (le_max_left m n) h
  obtain ⟨b', c, hb', hc, hbc⟩ := component_mono P (le_max_right m n) h'
  obtain rfl := P.injective _ _ (hb.trans hb'.symm)
  exact ⟨a, c, ha, hc, (connectedComponent_eq hab).symm ▸ hbc⟩

private theorem open_of_saturated (hp : P.FiniteType) (U : Set (F.obj (CommAlgCat.of K K)))
    (hu : ∀ ⦃x y⦄, x ∈ U → ∀ n, P.sameStageComponent n x y → y ∈ U) :
    @IsOpen _ P.geometricTopology U := by
  unfold geometricTopology
  apply isOpen_iSup_iff.mpr
  intro n
  let _ := P.stageTopology n
  have : NoetherianSpace (P.StagePoints n) := stage_noetherian P hp n
  change IsOpen (P.points n (CommAlgCat.of K K) ⁻¹' U)
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  refine ⟨connectedComponent a, ?_,
    Langlands.AlgebraicGeometry.isOpen_connectedComponent_of_noetherianSpace a,
    mem_connectedComponent⟩
  intro b hb
  exact hu ha n ⟨a, b, rfl, rfl, hb⟩

/-- Components are open and are detected by membership in a common stage component. -/
theorem geometricComponents : GeometricComponentsStatement.{u,v} := by
  intro K _ F P hp
  let _ := P.geometricTopology
  intro x
  let C := {y | ∃ n, P.sameStageComponent n x y}
  have ho : IsOpen C := open_of_saturated P hp C (by
    rintro y z ⟨m, h⟩ n hyz
    exact ⟨_, component_trans P h hyz⟩)
  have hc : IsClosed C := isOpen_compl_iff.mp (open_of_saturated P hp Cᶜ (by
    rintro y z hy n hyz ⟨m, h⟩
    exact hy ⟨_, component_trans P h (component_symm P hyz)⟩))
  have hx : x ∈ C := by
    obtain ⟨n, a, ha⟩ := P.exhaustive _ x
    let _ := P.stageTopology n
    exact ⟨n, a, a, ha, ha, mem_connectedComponent⟩
  have he : connectedComponent x = C := by
    refine Set.Subset.antisymm (IsClopen.connectedComponent_subset ⟨hc, ho⟩ hx) ?_
    rintro y ⟨n, a, b, rfl, rfl, hab⟩
    let _ := P.stageTopology n
    have hi : Continuous (P.points n (CommAlgCat.of K K)) :=
      continuous_iff_coinduced_le.mpr (le_iSup (fun i => TopologicalSpace.coinduced
        (P.points i (CommAlgCat.of K K)) (P.stageTopology i)) n)
    exact hi.mapsTo_connectedComponent a hab
  rw [he]
  exact ⟨ho, fun _ => Iff.rfl⟩

end Langlands.IndSchemePresentation
