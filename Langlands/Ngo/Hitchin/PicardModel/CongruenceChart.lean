import Langlands.Ngo.Hitchin.PicardModel.CongruenceGlue
import Langlands.AlgebraicGeometry.AlgebraicSpace.FlatMorphismCharts

/-! # Testing congruence lifting in charts on the base -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace (flat_of_comp_etale)

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S Z U W : Scheme.{u}} {z : Z ⟶ S} {b : U ⟶ S} {w : W ⟶ U}
    {J K : Over S} {i : J ⟶ K}

theorem of_iso (V : S.Opens) [IsIso ((Over.pullback V.ι).map i)] :
    BijectiveOn V i := by
  intro T hT
  obtain ⟨D, t, rfl⟩ := Over.mk_surjective T
  have ht : Set.range t ⊆ Set.range V.ι := by rw [V.range_ι]; exact hT
  let a := IsOpenImmersion.lift V.ι t ht
  have he : (Over.map V.ι).obj (Over.mk a) = Over.mk t :=
    congrArg Over.mk (IsOpenImmersion.lift_fac V.ι t ht)
  rw [← he, ← (Over.mapPullbackAdj V.ι).comp_map_bijective_iff]
  exact ⟨fun _ _ h => (cancel_mono _).mp h, fun y =>
    ⟨y ≫ inv ((Over.pullback V.ι).map i), by simp⟩⟩

theorem BijectiveOn.chart {V : Set S} (h : BijectiveOn V i) (b : U ⟶ S)
    {A : Set U} (ha : A ⊆ b ⁻¹' V) : BijectiveOn A ((Over.pullback b).map i) := by
  intro T hT
  rw [(Over.mapPullbackAdj b).comp_map_bijective_iff]
  apply h
  rintro _ ⟨x, rfl⟩
  exact ha (hT ⟨x, rfl⟩)

private theorem agree_chart {T : Over U} {x y : (Over.map b).obj T ⟶ K}
    (h : Agree z x y) (l : W ⟶ Z) (hl : l ≫ z = w ≫ b) :
    Agree w ((Over.mapPullbackAdj b).homEquiv T K x)
      ((Over.mapPullbackAdj b).homEquiv T K y) := by
  intro D g a ha
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h ((Over.map b).map g) (a ≫ l) (by rw [Category.assoc, hl, ← Category.assoc, ha]; rfl))

private theorem lift_chart (h : Lifting w ((Over.pullback b).map i))
    (l : W ⟶ Z) (hl : l ≫ z = w ≫ b) (T : Over U) [Flat T.hom]
    (y : (Over.map b).obj T ⟶ K) (e : (Over.map b).obj T ⟶ J)
    (hy : Agree z y (e ≫ i)) : ∃! p : (Over.map b).obj T ⟶ J, p ≫ i = y := by
  have ha := agree_chart hy l hl
  rw [Adjunction.homEquiv_naturality_right] at ha
  obtain ⟨p, hp, hu⟩ := h _ _ _ ha
  refine ⟨((Over.mapPullbackAdj b).homEquiv T J).symm p, ?_, ?_⟩
  · dsimp only
    rw [← Adjunction.homEquiv_naturality_right_symm, hp, Equiv.symm_apply_apply]
  · intro q hq
    rw [Equiv.eq_symm_apply]
    apply hu
    rw [← Adjunction.homEquiv_naturality_right, hq]

/-- A mark containing the marks of the individual open charts suffices. -/
theorem of_charts (𝒰 : S.OpenCover.{v})
    (h : ∀ j, ∃ (W : Scheme.{u}) (w : W ⟶ 𝒰.X j) (l : W ⟶ Z),
      l ≫ z = w ≫ 𝒰.f j ∧ Lifting w ((Over.pullback (𝒰.f j)).map i)) :
    Lifting z i := by
  apply of_cover 𝒰
  intro j T hT hf
  obtain ⟨W, w, l, hl, hw⟩ := h j
  obtain ⟨a, ha⟩ := hf
  have ha' : Flat (a ≫ 𝒰.f j) := by rw [ha]; exact hT
  have : Flat (Over.mk a).hom := flat_of_comp_etale a (𝒰.f j)
  have he : (Over.map (𝒰.f j)).obj (Over.mk a) = T := congrArg Over.mk ha
  rw [← he]
  exact lift_chart hw l hl (Over.mk a)

end Langlands.Ngo.Hitchin.CongruenceLift
