import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallImages
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeImages

/-! # Compact coordinates with canonical opposite root images -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- A compact coordinate furnished by a chart with the specified unipotent images. -/
inductive ChartCoordinate {M : Subgroup G} (A B : Set G) : CompactCoordinate M → Prop where
  | real {g : M} {φ : SL2.G ℝ →* G} (h : RootImages φ A B)
      (e : (g : G) = φ (sl2Diag (-1 : ℝˣ))) : ChartCoordinate A B (.real g)
  | complex {g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M} {φ : SL2.G ℂ →* G} (h : RootImages φ A B)
      (e : ∀ x hx, (g x hx : G) = φ (sl2Diag x)) : ChartCoordinate A B (.complex g)

namespace ChartCoordinate

variable {M : Subgroup G} {A B A' B' : Set G}
  {g g' : CompactCoordinate M} {δ : G ≃* G} {γ : M → M}

private theorem opposite {F K : Type} [RCLike F] [RCLike K]
    {φ : SL2.G F →* G} {ψ : SL2.G K →* G}
    (h : RootImages φ A B) (h' : RootImages ψ A' B') (hd : Topology.IsEmbedding δ)
    (hu : δ '' A = A') (hl : δ '' B = B') :
    Nonempty (OppositeImages (δ.toMonoidHom.comp φ) ψ) := by
  have he := h.map δ hd
  exact OppositeImages.of_ranges he.embedding h'.embedding
    (he.upper.trans (hu.trans h'.upper.symm)) (he.lower.trans (hl.trans h'.lower.symm)).le

/-- The two root images determine the sign or the full circle up to inversion. -/
theorem match_of_images (h : ChartCoordinate A B g) (h' : ChartCoordinate A' B' g')
    (hd : Topology.IsEmbedding δ) (hg : ∀ m, (γ m : G) = δ m)
    (hu : δ '' A = A') (hl : δ '' B = B') : g.Matches γ g' := by
  cases h with
  | @real m φ r e =>
    cases h' with
    | @real n ψ r' e' =>
      obtain ⟨p⟩ := opposite r r' hd hu hl
      have hn : n = γ m := by
        apply Subtype.ext
        rw [hg, e, e']
        exact p.neg_one.symm
      rw [hn]
      exact .direct (.real m)
    | complex r' _ =>
      obtain ⟨p⟩ := opposite r r' hd hu hl
      have he := p.same_dimension
      norm_num [Complex.finrank_real_complex] at he
  | @complex f φ r e =>
    cases h' with
    | real r' _ =>
      obtain ⟨p⟩ := opposite r r' hd hu hl
      have he := p.same_dimension
      norm_num [Complex.finrank_real_complex] at he
    | @complex f' ψ r' e' =>
      obtain ⟨p⟩ := opposite r r' hd hu hl
      rcases p.circle with hp | hp
      · have hf : f' = fun x hx => γ (f x hx) := by
          funext x hx
          apply Subtype.ext
          rw [hg, e, e']
          exact (hp x).symm
        rw [hf]
        exact .direct (.complex f)
      · have hf : f' = fun x hx => γ (f x⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one])) := by
          funext x hx
          apply Subtype.ext
          rw [hg, e, e']
          have h := hp x⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one])
          rw [inv_inv] at h
          exact h.symm
        rw [hf]
        exact .reverse f

end ChartCoordinate

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

theorem ChartCoordinate.crossing {a : WeylLift S P} {b : WeylLift S T}
    {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α)
    {g : CompactCoordinate P.zeroLeviSubgroup}
    (hg : ChartCoordinate (R.expSet (a.ratio b).inverseLift.reverseSpace)
      (MulAut.conj (a.ratio b).rep⁻¹ '' R.expSet (a.ratio b).reverseSpace) g) :
    ChartCoordinate (S.rayExp α) (S.rayExp (-α)) (g.map a.levi) := by
  cases hg with
  | @real m φ h e =>
    refine .real (h.crossing a b ha he rfl rfl) ?_
    rw [a.conjM, e]
    change _ = a.rep⁻¹ * _ * (a.rep⁻¹)⁻¹
    rw [inv_inv]
  | @complex f φ h e =>
    refine .complex (h.crossing a b ha he rfl rfl) ?_
    intro x hx
    rw [a.conjM, e]
    change _ = a.rep⁻¹ * _ * (a.rep⁻¹)⁻¹
    rw [inv_inv]

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 1000000 in
theorem SplitWall.chartGrade {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) :
    ∃ g, CompactGrade σ ω g L ∧ ChartCoordinate (R.expSet w.inverseLift.reverseSpace)
      (MulAut.conj w.rep⁻¹ '' R.expSet w.reverseSpace) g := by
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests s η =>
    let x : ℝˣ := -1
    have hx : ‖(x : ℝ)‖ = 1 := by simp [x]
    let g : Q.zeroLeviSubgroup := ⟨_, b.mem x hx⟩
    let e := P.refinementZeroLeviEquiv Q
    refine ⟨.real (e g), .real d hd ?_, .real (p.images s.minimal hw) rfl⟩
    intro v
    change ℓ (σ.action (e.symm (e g)) v) = _ * ℓ v
    rw [MulEquiv.symm_apply_apply]
    have h := b.eigen x hx v
    rw [d.character_eq] at h
    simpa [x, g] using h
  | @complex P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests s η =>
    let g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → Q.zeroLeviSubgroup := fun x hx => ⟨_, b.mem x hx⟩
    let e := P.refinementZeroLeviEquiv Q
    refine ⟨.complex (fun x hx => e (g x hx)), .complex d hd ?_,
      .complex (p.images s.minimal hw) (fun _ _ => rfl)⟩
    intro x hx v
    change ℓ (σ.action (e.symm (e (g x hx))) v) = _ * ℓ v
    rw [MulEquiv.symm_apply_apply]
    have h := b.eigen x hx v
    rw [d.character_eq] at h
    simpa [hx, g] using h

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space}

theorem RealizedAt.chartGrade {α : Dual ℝ S.splitPart} (s : D.RealizedAt q B r σ cells χ ω α) :
    ∃ g, CompactGrade σ ω g (D.blocks α) ∧ ChartCoordinate (S.rayExp α) (S.rayExp (-α)) g := by
  obtain ⟨l,n,ha,he,wall⟩ := s
  obtain ⟨g,h,hg⟩ := wall.chartGrade
  exact ⟨_, l.lift.compactGrade h, hg.crossing ha he⟩

/-- Choose a grade and its root chart together in each direction. -/
theorem SplitWalls.exists_coordinates (s : D.SplitWalls q B r σ cells χ ω) :
    ∃ C : D.CompactCoordinates σ ω, ∀ α ∈ S.rootDirections.roots,
      ChartCoordinate (S.rayExp α) (S.rayExp (-α)) (C.coord α) := by
  classical
  have h := fun α (ha : α ∈ S.rootDirections.roots) => (s.exists_wall ha).chartGrade
  refine ⟨⟨fun α => if ha : α ∈ S.rootDirections.roots then (h α ha).choose else .real 1,
    fun α ha => by rw [dite_eq_left ha]; exact (h α ha).choose_spec.1⟩, ?_⟩
  intro α ha
  simp only [dite_eq_left ha]
  exact (h α ha).choose_spec.2

theorem SplitWalls.match_coordinates (s : D.SplitWalls q B r σ cells χ ω)
    {δ : G ≃* G} {γ : S.zeroLeviSubgroup → S.zeroLeviSubgroup}
    (hd : Topology.IsEmbedding δ) (hg : ∀ m, (γ m : G) = δ m)
    (e : Dual ℝ S.splitPart → Dual ℝ S.splitPart)
    (he : Set.MapsTo e ((labeling S).pos (baseLabel S)) S.rootDirections.roots)
    (hn : ∀ α, e (-α) = -e α)
    (hi : ∀ α ∈ S.rootDirections.roots, δ '' S.rayExp α = S.rayExp (e α)) :
    ∃ C : D.CompactCoordinates σ ω, ∀ α ∈ (labeling S).pos (baseLabel S),
      (C.coord α).Matches γ (C.coord (e α)) := by
  obtain ⟨C,hC⟩ := s.exists_coordinates
  refine ⟨C, fun α hα => ?_⟩
  have ha := ((labeling S).chamber _).subset hα
  have hm : -α ∈ S.rootDirections.roots := by
    obtain ⟨β,hβ,rfl⟩ := ha
    exact ⟨-β,S.isRoot_neg hβ,by simp [ParabolicPair.rootRay]⟩
  apply (hC α ha).match_of_images (hC _ (he hα)) hd hg (hi α ha)
  rw [hi (-α) hm, hn]

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
