import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberVolumes

/-! # Cartan transport of the two vector volume tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.Shimura Langlands.HarmonicAnalysis ArchimedeanFactors
  _root_.MeasureTheory Module WeylLift WeylLift.CompactLabel
open scoped NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {α : Dual ℝ S.splitPart} {B : RootBases S} {r : ℝ≥0}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace RootBases

private theorem dagger_ray {X : 𝔸} (hx : X ∈ S.raySpace α) : R.dagger X ∈ S.raySpace (-α) := by
  suffices h : S.raySpace α ≤ (S.raySpace (-α)).comap R.dagger.linear from h hx
  refine iSup₂_le fun β hβ Y hY => ?_
  obtain ⟨ht, rfl⟩ := S.mem_rayRoots.mp hβ
  have hn : -β ∈ S.rayRoots (-S.rootRay β) :=
    S.mem_rayRoots.mpr ⟨S.isRoot_neg ht, by simp [ParabolicPair.rootRay]⟩
  exact (le_biSup (fun γ => S.rootSpace γ) hn) (S.dagger_mem_rootSpace hY)

private theorem cartan_exp (X : R.lieAlgebra) : R.cartan (R.exp X) = R.exp (-R.daggerLie X) := by
  apply R.isEmbedding.injective
  rw [R.toUnits_cartan, R.cartanUnits_apply, R.exp_neg, map_inv, inv_inj]
  apply Units.ext
  rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp, R.coe_toUnits_exp,
    R.coe_daggerLie]

private theorem cartan_mem_ray {g : G} (hg : g ∈ S.rayExp α) : R.cartan g ∈ S.rayExp (-α) := by
  obtain ⟨X,hX,rfl⟩ := hg
  exact ⟨_,neg_mem (dagger_ray hX),(cartan_exp X).symm⟩

theorem cartan_ray (S : ParabolicPair R) (α : Dual ℝ S.splitPart) :
    R.cartan '' S.rayExp α = S.rayExp (-α) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨g,hg,rfl⟩
    exact cartan_mem_ray hg
  intro g hg
  exact ⟨R.cartan g, by simpa only [neg_neg] using cartan_mem_ray hg, R.cartan_cartan g⟩

theorem CartanPaired.basis_mem (hc : B.CartanPaired) {g : G}
    (hg : g ∈ B.rayBasisExp (S.raySpace α)) : R.cartan g ∈ B.rayBasisExp (S.raySpace (-α)) := by
  obtain ⟨X,⟨i,hi⟩,hX,rfl⟩ := hg
  have hn : i.1 ≠ 0 := by
    intro he
    have he' := B.ray_of_mem i (show B.vector i ∈ S.raySpace α by rwa [hi])
    rw [he, show S.rootRay 0 = 0 by simp [ParabolicPair.rootRay]] at he'
    have hz : S.raySpace α = ⊥ := by
      refine bot_unique (iSup₂_le fun β hb => ?_)
      obtain ⟨hr,hβ⟩ := S.mem_rayRoots.mp hb
      have h := S.rootRay_abs hr
      rw [hβ, ← he', LinearMap.zero_apply, abs_zero] at h
      exact (zero_ne_one h).elim
    exact B.independent.ne_zero i (hi.trans (show (X : 𝔸) = 0 by simpa [hz] using hX))
  refine ⟨-R.daggerLie X, ?_, neg_mem (dagger_ray hX), (cartan_exp X).symm⟩
  have h := hc i hn
  rw [hi] at h
  exact h

private theorem embedding (R : RealReductiveGroup 𝔸 G) : Topology.IsEmbedding R.cartan := by
  let h : G ≃ₜ G := ⟨R.cartan.toEquiv, R.continuous_cartan, by
    have he : ⇑R.cartan.symm = R.cartan := by
      funext g
      exact R.cartan.symm_apply_eq.mpr (R.cartan_cartan g).symm
    change Continuous R.cartan.symm
    rw [he]
    exact R.continuous_cartan⟩
  exact h.isEmbedding

private theorem swap {F : Type*} [RCLike F] {φ : SL2.G F →* G}
    (h : RootImages φ (S.rayExp α) (S.rayExp (-α))) (hk : φ sl2Weyl ∈ R.maximalCompact) :
    RootImages (R.cartan.toMonoidHom.comp φ) (S.rayExp (-α)) (S.rayExp α) ∧
      (R.cartan.toMonoidHom.comp φ) sl2Weyl ∈ R.maximalCompact := by
  have hm := h.map R.cartan (embedding R)
  rw [cartan_ray, cartan_ray, neg_neg] at hm
  have he : R.cartan (φ sl2Weyl) = φ sl2Weyl := R.toUnits_injective
    ((R.toUnits_cartan _).trans ((R.mem_maximalCompact_iff_cartanUnits _).mp hk))
  exact ⟨hm, he.symm ▸ hk⟩

variable {L : WallSpectrum} {q : ℝ≥0}

theorem VectorVolume.dual_iff {A D : Set G} {V : Submodule ℝ 𝔸} :
    B.VectorVolume r V A D q L.dual ↔ B.VectorVolume r V A D q L := by
  obtain ⟨_ | ⟨⟨m,t⟩, _ | ⟨u,l⟩⟩⟩ := L <;> first | rfl | cases t <;> rfl

theorem VectorVolume.cartan (hc : B.CartanPaired)
    (h : B.VectorVolume r (S.raySpace α) (S.rayExp α) (S.rayExp (-α)) q L) :
    B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) q L := by
  obtain ⟨_ | ⟨⟨m,t⟩, _ | ⟨u,l⟩⟩⟩ := L
  · exact False.elim h
  · cases t with
    | real =>
      obtain ⟨φ,hm,hk,x,hx,he⟩ := h
      obtain ⟨hm',hk'⟩ := swap hm hk
      exact ⟨_, hm', hk', x, hc.basis_mem hx, he⟩
    | complex =>
      obtain ⟨φ,hm,hk,x,y,hx,hy,hne,he⟩ := h
      obtain ⟨hm',hk'⟩ := swap hm hk
      exact ⟨_, hm', hk', x, y, hc.basis_mem hx, hc.basis_mem hy, hne, he⟩
  · cases t <;> exact False.elim h

end RootBases

namespace RootSpectrum

/-- Unit volume on the target ray for every oriented crossing. -/
def UnitRays (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0) : Prop :=
  ∀ α ∈ S.rootDirections.roots,
    B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α)

variable {D : RootSpectrum S}

theorem UnitRays.chamberVolumes (h : D.UnitRays B r) (X Y : S.splitPart)
    (ha : α ∈ (labeling S).pos (chamber X))
    (he : (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α) :
    ChamberVolumes ((chamber X).lift.ratio (chamber Y).lift) B r
      (chamber X).lift (chamber Y).lift (D.blocks α) := by
  have hr := ((labeling S).chamber _).subset ha
  have hp := (chamber X).lift.rayExp_cross (chamber Y).lift ha he
  have hn := (chamber X).lift.rayExp_cross_neg (chamber Y).lift ha he
  rw [show (chamber X).lift.rep = 1 from rfl, inv_one, map_one,
    show (⇑(1 : MulAut G)) = id from rfl, Set.image_id] at hp
  rw [show (chamber Y).lift.rep = 1 from rfl, inv_one, map_one,
    show (⇑(1 : MulAut G)) = id from rfl, Set.image_id] at hn
  constructor
  · rw [ratio_inverse, hp, hn, (chamber X).lift.raySpace_cross_neg (chamber Y).lift ha he]
    exact h α hr
  · rw [ratio_inverse, hp, hn, (chamber X).lift.raySpace_cross (chamber Y).lift ha he]
    have hv := h (-α) (S.rootDirections.neg hr)
    rwa [neg_neg, D.blocks_neg _ hr, RootBases.VectorVolume.dual_iff] at hv

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
  {cells : CompactLabel S → JacquetCell U}

theorem SplitCharts.unitRays (s : D.SplitCharts σ cells χ ω) (B : RootBases S) (hr : r ≠ 0) :
    D.UnitRays (D.unitBases B r) r := by
  have hp (β : Dual ℝ S.splitPart) (hb : β ∈ (labeling S).pos (baseLabel S)) :=
    ((s.walls B.paired hr).exists_wall (((labeling S).chamber _).subset hb)).dilate_unit hr
      (D.lineDilation_pos B.paired r hb)
  intro α ha
  by_cases h : α ∈ (labeling S).pos (baseLabel S)
  · exact hp α h
  have hn := hp (-α) ((((labeling S).chamber (baseLabel S)).neg_mem ha).mpr h)
  rw [neg_neg, D.blocks_neg _ ha, RootBases.VectorVolume.dual_iff] at hn
  exact hn.cartan (D.cartanPaired_unitBases B r)

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
