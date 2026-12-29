import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactCharacter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagCharts

/-! # Geometric split charts and the scalar action on their norm-one diagonals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier Module
open scoped NNReal
open private scalar_inner from Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagCharts

universe u v b

/-- The norm-one diagonal map and the additive character and measure scales of a chart. -/
inductive PhaseCoordinate (M : Type v) where
  | real (g : ∀ x : ℝˣ, ‖(x : ℝ)‖ = 1 → M) (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c)
  | complex (g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M) (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c)

namespace PhaseCoordinate

variable {M N : Type v}

def map (f : M → N) : PhaseCoordinate M → PhaseCoordinate N
  | .real g a c hc => .real (fun x h => f (g x h)) a c hc
  | .complex g a c hc => .complex (fun x h => f (g x h)) a c hc

private theorem norm_inv_unit {F : Type*} [RCLike F] (x : Fˣ) (h : ‖(x : F)‖ = 1) :
    ‖(↑(x⁻¹) : F)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]

/-- Opposite orientation of the diagonal, keeping both additive scales. -/
def opposite : PhaseCoordinate M → PhaseCoordinate M
  | .real g a c hc => .real (fun x h => g x⁻¹ (norm_inv_unit x h)) a c hc
  | .complex g a c hc => .complex (fun x h => g x⁻¹ (norm_inv_unit x h)) a c hc

variable [Group M] [TopologicalSpace M]

/-- The weight detected by all continuous forms on the inducing space. -/
inductive Weight (σ : HilbertRepresentation.{v,b} M) : PhaseCoordinate M → WallSpectrum → Prop where
  | real {g : ∀ x : ℝˣ, ‖(x : ℝ)‖ = 1 → M} {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c}
      (d : RealCharacterData) (hd : d.exponent = 0)
      (he : ∀ (ℓ : σ.Space →L[ℂ] ℂ) x h u, ℓ (σ.action (g x h) u) = (d.character x : ℂ) * ℓ u) :
      Weight σ (.real g a c hc) ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩
  | complex {g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M} {a : ℂˣ} {c : ℝ≥0} {hc : 0 < c}
      (d : ComplexCharacterData) (hd : d.exponent = 0)
      (he : ∀ (ℓ : σ.Space →L[ℂ] ℂ) x h u, ℓ (σ.action (g x h) u) = (d.character x : ℂ) * ℓ u) :
      Weight σ (.complex g a c hc) ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩

theorem Weight.opposite {σ : HilbertRepresentation.{v,b} M} {g : PhaseCoordinate M} {L : WallSpectrum}
    (h : Weight σ g L) : Weight σ g.opposite L.dual := by
  cases h with
  | real d hd he =>
    refine .real d.inverse (by change -d.exponent = 0; rw [hd,neg_zero]) ?_
    intro ℓ x hx u
    rw [he, map_inv]
    rfl
  | complex d hd he =>
    refine .complex d.inverse (by change -d.exponent = 0; rw [hd,neg_zero]) ?_
    intro ℓ x hx u
    rw [he, map_inv]
    rfl

end PhaseCoordinate

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

theorem WeylLift.phaseWeight_iff (w : WeylLift S T) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (g : PhaseCoordinate S.zeroLeviSubgroup) (L : WallSpectrum) :
    PhaseCoordinate.Weight (w.act σ) (g.map w.levi.symm) L ↔ PhaseCoordinate.Weight σ g L := by
  cases g with
  | real g a c hc =>
    constructor
    · intro h
      cases h with
      | real d hd he =>
        refine .real d hd (fun ℓ x hx u => ?_)
        have e := he ℓ x hx u
        change ℓ (σ.action (w.levi (w.levi.symm (g x hx))) u) = _ at e
        rwa [w.levi.apply_symm_apply] at e
    · intro h
      cases h with
      | real d hd he =>
        refine .real d hd (fun ℓ x hx u => ?_)
        change ℓ (σ.action (w.levi (w.levi.symm (g x hx))) u) = _
        rw [w.levi.apply_symm_apply, he]
  | complex g a c hc =>
    constructor
    · intro h
      cases h with
      | complex d hd he =>
        refine .complex d hd (fun ℓ x hx u => ?_)
        have e := he ℓ x hx u
        change ℓ (σ.action (w.levi (w.levi.symm (g x hx))) u) = _ at e
        rwa [w.levi.apply_symm_apply] at e
    · intro h
      cases h with
      | complex d hd he =>
        refine .complex d hd (fun ℓ x hx u => ?_)
        change ℓ (σ.action (w.levi (w.levi.symm (g x hx))) u) = _
        rw [w.levi.apply_symm_apply, he]

def SplitRadical.refinedDiagonal {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) (x : Fˣ) (hx : ‖(x : F)‖ = 1) :
    (P.refinement Q).zeroLeviSubgroup :=
  P.refinementZeroLeviEquiv Q (p.unitDiagonal h hw x hx)

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

/-- A split wall with its norm-one diagonal map, independent of any inducing representation. -/
inductive PhaseChart (R : RealReductiveGroup 𝔸 G) (χ : U →* ℂˣ) :
    {S T : ParabolicPair R} → WeylLift S T → JacquetCell U → JacquetCell U →
    PhaseCoordinate S.zeroLeviSubgroup → S.splitPart → Prop where
  | real {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
      (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ) :
      PhaseChart R χ w.ambient d' d' (.real (p.refinedDiagonal s.minimal hw) a c hc) (p.ambientAxis 1)
  | complex {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
      (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ) :
      PhaseChart R χ w.ambient d' d' (.complex (p.refinedDiagonal s.minimal hw) a c hc) (p.ambientAxis 2)

variable {w : WeylLift S T} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {i j : JacquetCell U} {g : PhaseCoordinate S.zeroLeviSubgroup} {H : S.splitPart} {L : WallSpectrum}

theorem PhaseChart.rho (s : PhaseChart R χ w i j g H) : w.rhoDifference H = 2 := by
  rw [rhoDifference_apply]
  cases s with
  | real p hw a c hc ha h => exact p.rho_ambientAxis hw (realScaledMeasure c hc) (by simp)
  | complex p hw a c hc ha h =>
    exact p.rho_ambientAxis hw (complexScaledMeasure c hc) (by simp [Complex.finrank_real_complex])

private abbrev innerAction (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (σ : HilbertRepresentation.{v,b} (P.refinement Q).zeroLeviSubgroup) :=
  σ.comap (P.refinementZeroLeviEquiv Q).toMonoidHom
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

set_option maxHeartbeats 1000000 in
theorem PhaseChart.exists_weight (s : PhaseChart R χ w i j g H) (hn : Nontrivial σ.Space)
    (hs : ∀ m, ∃ z : ℂ, σ.action m = z • ContinuousLinearMap.id ℂ _) :
    ∃ L, PhaseCoordinate.Weight σ g L := by
  cases s with
  | @real P Q w ι j d' p hw a c hc ha h =>
    obtain ⟨d,hd,b⟩ := p.real_compact hw h.minimal hn (scalar_inner (ρ := innerAction P Q σ) hs)
    exact ⟨_, .real d hd (fun ℓ => (b ℓ).eigen)⟩
  | @complex P Q w ι j d' p hw a c hc ha h =>
    obtain ⟨d,hd,b⟩ := p.complex_compact hw h.minimal hn (scalar_inner (ρ := innerAction P Q σ) hs)
    exact ⟨_, .complex d hd (fun ℓ => (b ℓ).eigen)⟩

set_option maxHeartbeats 1000000 in
theorem PhaseChart.weighted (s : PhaseChart R χ w i j g H) (hL : PhaseCoordinate.Weight σ g L)
    (ℓ : σ.Space →L[ℂ] ℂ) : SplitWallChart R χ w σ ℓ.toLinearMap i j L H := by
  cases s with
  | @real P Q w ι j d' p hw a c hc ha h =>
    cases hL with
    | real d hd he =>
      exact .real (σ := innerAction P Q σ) p hw d hd ⟨p.diagonal_mem_zero h.minimal hw,he ℓ⟩ a c hc ha h
  | @complex P Q w ι j d' p hw a c hc ha h =>
    cases hL with
    | complex d hd he =>
      exact .complex (σ := innerAction P Q σ) p hw d hd ⟨p.diagonal_mem_zero h.minimal hw,he ℓ⟩ a c hc ha h

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
