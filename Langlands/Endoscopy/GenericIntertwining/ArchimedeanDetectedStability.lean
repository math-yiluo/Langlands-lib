import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOutwardGallery

/-! # Stability of detected spectra under Levi symmetry -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Shimura Langlands.LocalFactor.Archimedean ArchimedeanFactors
  WeylLift WeylLift.CompactLabel Component Module

universe u v b

namespace PhaseCoordinate

/-- The part of the norm-one coordinate used to test compact grades. -/
def compact {M : Type v} : PhaseCoordinate M → CompactCoordinate M
  | .real g _ _ _ => .real (g (-1) (by simp))
  | .complex g _ _ _ => .complex g

theorem Weight.compactGrade {M : Type v} [Group M] [TopologicalSpace M]
    {σ : HilbertRepresentation.{v,b} M} {g : PhaseCoordinate M} {L : WallSpectrum}
    (h : Weight σ g L) (ℓ : σ.Space →L[ℂ] ℂ) : CompactGrade σ ℓ.toLinearMap g.compact L := by
  cases h with
  | real d hd e =>
    refine .real d hd fun v => ?_
    have h := e ℓ (-1) (by simp) v
    rw [d.character_eq] at h
    simpa using h
  | complex d hd e =>
    refine .complex d hd fun x hx v => ?_
    have h := e ℓ x hx v
    rw [d.character_eq] at h
    simpa [hx] using h

theorem Images.chart {G : Type v} [Group G] [TopologicalSpace G] {M : Subgroup G}
    {A B : Set G} {g : PhaseCoordinate M} (h : Images A B g) : ChartCoordinate A B g.compact := by
  cases h with
  | real r e => exact .real r (e (-1) (by simp))
  | complex r e => exact .complex r e

end PhaseCoordinate

namespace RootSpectrum.Detected

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {D : RootSpectrum S} {a : ℝˣ} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  {t : S.ComplexDual} {j : CompactLabel S}

theorem normalizedAxes (h : D.Detected σ a) : D.NormalizedAxes := by
  intro α ha
  obtain ⟨_,p,_⟩ := h α ha
  exact p.axis.value

theorem exists_coordinates (h : D.Detected σ a) (ℓ : σ.Space →L[ℂ] ℂ) :
    ∃ C : D.CompactCoordinates σ ℓ.toLinearMap, ∀ α ∈ S.rootDirections.roots,
      ChartCoordinate (S.rayExp α) (S.rayExp (-α)) (C.coord α) := by
  classical
  refine ⟨⟨fun α => if ha : α ∈ S.rootDirections.roots then (h α ha).choose.compact else .real 1,
    fun α ha => ?_⟩,?_⟩
  · rw [dite_eq_left ha]
    exact (h α ha).choose_spec.2.compactGrade ℓ
  · intro α ha
    simp only [dite_eq_left ha]
    exact (h α ha).choose_spec.1.images.chart

theorem gradedTransport (h : D.Detected (onZero π) a) (hl : ℓ ≠ 0)
    {δ : G ≃* G} {γ : S.zeroLeviSubgroup → S.zeroLeviSubgroup}
    (A : LeviReturn π δ ℓ) (hd : Topology.IsEmbedding δ) (hg : ∀ m, (γ m : G) = δ m)
    (e : Dual ℝ S.splitPart → Dual ℝ S.splitPart)
    (he : Set.MapsTo e ((labeling S).pos (baseLabel S)) S.rootDirections.roots)
    (hn : ∀ α, e (-α) = -e α)
    (hi : ∀ α ∈ S.rootDirections.roots, δ '' S.rayExp α = S.rayExp (e α)) :
    D.GradedTransport e := by
  obtain ⟨C,hC⟩ := h.exists_coordinates ℓ
  refine A.gradedTransport C hl hg he fun α hα => ?_
  have ha := ((labeling S).chamber _).subset hα
  apply (hC α ha).match_of_images (hC _ (he hα)) hd hg (hi α ha)
  rw [hi (-α) (S.rootDirections.neg ha),hn]

set_option maxHeartbeats 900000 in
theorem stable (h : D.Detected (onZero π) a) (hπ : SplitAction π t) (hn : Nontrivial π.Space)
    (hl : ℓ ≠ 0) (hr : LeviSymmetry π ℓ j) : D.StableAt (baseLabel S) j t := by
  cases hr with
  | ordinary w hc A =>
    have hg (m : S.zeroLeviSubgroup) : (w.levi m : G) = MulAut.conj w.rep⁻¹ (m : G) := by
      rw [w.conjM, MulAut.conj_apply, inv_inv]
    have k : LeviReturn π (MulAut.conj w.rep⁻¹) ℓ := by
      rw [show (MulAut.conj w.rep⁻¹ : G → G) = (fun m => w.rep⁻¹ * m * w.rep) by
        funext m
        rw [MulAut.conj_apply,inv_inv]]
      exact A
    refine stable_of_normalized h.normalizedAxes h.traceAxes w hc
      (A.parameter hπ hn w.split.toLinearMap ?_)
      (h.gradedTransport hl k (RootImages.conj w.rep⁻¹) hg _
        (fun _ hα => ((pullRay_bijOn w).mapsTo hα).1)
        (ParabolicPair.mapDirection_neg _) (fun _ => w.rayExp_image))
    intro X
    have hh := w.conjA X
    rw [ParabolicPair.coverA_id, ParabolicPair.coverA_id] at hh
    exact hh
  | @twisted j τ s θ hτ A =>
    have he : t.comp (θ.trans j.lift.split).toLinearMap = t := by
      apply A.parameter hπ hn
      intro X
      rw [hτ.splitPartExp]
      have hh := j.lift.conjA (θ X)
      rw [ParabolicPair.coverA_id, ParabolicPair.coverA_id] at hh
      exact hh
    let δ := τ.trans (MulAut.conj j.lift.rep⁻¹)
    have hd : Topology.IsEmbedding δ := (RootImages.conj j.lift.rep⁻¹).comp hτ.embedding
    have hg (m : S.zeroLeviSubgroup) : (j.lift.levi (hτ.zeroMap m) : G) = δ m := by
      rw [j.lift.conjM]
      change j.lift.rep⁻¹ * τ m * j.lift.rep = j.lift.rep⁻¹ * τ m * (j.lift.rep⁻¹)⁻¹
      rw [inv_inv]
    have k : LeviReturn π δ ℓ := by
      have e : (δ : G → G) = fun m => j.lift.rep⁻¹ * τ m * j.lift.rep := by
        funext m
        change j.lift.rep⁻¹ * τ m * (j.lift.rep⁻¹)⁻¹ = _
        rw [inv_inv]
      rw [e]
      exact A
    have hb := (pullRay_bijOn j.lift).comp
      (bijOn_mapDirection (unitLift S) (unitLift j.pair) θ hτ.positive_iff)
    refine stable_of_inverseTwist h.normalizedAxes h.traceAxes hτ (fun X => DFunLike.congr_fun he X)
      (h.gradedTransport hl (γ := j.lift.levi ∘ hτ.zeroMap) k hd hg _ (fun _ hα => (hb.mapsTo hα).1) ?_ ?_)
    · intro α
      simp only [Function.comp_apply, ParabolicPair.mapDirection_neg]
    · intro α hα
      change (fun x => MulAut.conj j.lift.rep⁻¹ (τ x)) '' S.rayExp α = _
      rw [← Set.image_image, hτ.rayExp_image hα, j.lift.rayExp_image (hτ.mapDirection_mem hα)]
      rfl

end RootSpectrum.Detected
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
