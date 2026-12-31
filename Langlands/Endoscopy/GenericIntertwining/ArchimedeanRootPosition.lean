import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterCell
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLocalCharts

/-! # Character restrictions for split wall representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  RootFourier PhaseCoordinate
open scoped NNReal
open private upper_lower from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallImages

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}
  {U : Subgroup G} {χ : U →* ℂˣ} {g g' : G} {a : ℝˣ}

theorem minimal_inner (h : (P.refinement Q).IsMinimal) : Q.IsMinimal := by
  intro X hX hd hc
  obtain ⟨hl,hz⟩ := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hX
  rw [P.zeroLevi_dagger] at hd
  have hs : X ∈ Q.splitPart ⊔ P.splitPart := by
    rw [← P.refinement_splitPart Q]
    refine h _ (P.mem_leviLie.mp hl).1 hd ?_
    rw [P.refinement_splitPart]
    intro Y hY
    obtain ⟨Z,hZ,A,hA,rfl⟩ := Submodule.mem_sup.mp hY
    exact (show Commute Z X from hc Z hZ).add_left ((P.mem_leviLie.mp hl).2 _ hA).symm
  obtain ⟨Z,hZ,A,hA,rfl⟩ := Submodule.mem_sup.mp hs
  rw [map_add,(P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le hZ)).2,
    P.splitProj_of_mem hA,zero_add] at hz
  rwa [hz,add_zero]

/-- Value of the given character on the conjugated negative root in the pinned coordinate. -/
def LowerCharacter {F : Type*} [RCLike F] (ι : SL2.G F →ₜ* P.zeroLeviSubgroup)
    (ψ : UnitaryAdditiveCharacter F) (χ : U →* ℂˣ) (g : G) : Prop :=
  ∀ (x : F) (n : U), (n : G) = g * (ι (sl2Lower x) : G) * g⁻¹ → (χ n : ℂ) = ψ.complex (-x)

/-- A split wall specified by its pinned lift, long representatives and lower root character. -/
inductive RootPosition (R : RealReductiveGroup 𝔸 G) (χ : U →* ℂˣ) (a : ℝˣ) :
    {S T : ParabolicPair R} → WeylLift S T → G → G → Prop where
  | real {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} {g : G}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (hc : LowerCharacter ι (realScaledCharacter a) χ g) : RootPosition R χ a w.ambient g g
  | complex {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} {g : G}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (hc : LowerCharacter ι (complexScaledCharacter (realToComplex a)) χ g) :
      RootPosition R χ a w.ambient g g

variable [MeasurableSpace G] [BorelSpace G]

theorem SplitRadical.minimalCells {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F]
    {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} {w : WeylLift Q Q} {d : JacquetCell U}
    {ψ : UnitaryAdditiveCharacter F} (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (hc : LowerCharacter ι ψ χ d.long) (ν : AdditiveHaarMeasure F) :
    ∃ c, MinimalCells Q (p.cell ν) c d (p.character ψ) χ := by
  refine hd.exists_minimalCells (p.genericCell ψ ν (minimal_inner hd.minimal) hw) ?_
  change ∀ (y : Q.nilradicalSubgroup) (n : U), (n : G) = (d.long * (ι sl2Weyl : G)⁻¹) *
    ((y : P.zeroLeviSubgroup) : G) * (d.long * (ι sl2Weyl : G)⁻¹)⁻¹ → χ n = p.character ψ y
  intro y n hn
  obtain ⟨x,rfl⟩ := p.coord.surjective y
  apply Units.ext
  rw [p.character_coord, ← neg_neg x]
  apply hc
  rw [p.coe_coord] at hn
  have he := congrArg ι (upper_lower (-x))
  rw [map_mul,map_mul,neg_neg] at he
  have he' := congrArg (fun z : P.zeroLeviSubgroup => (z : G)) he
  simp only [Subgroup.coe_mul] at he'
  rw [hn,show (ι (sl2Lower (-x)) : G) = (ι sl2Weyl : G)⁻¹ * (ι (sl2Upper x) : G) *
    (ι sl2Weyl : G) by rw [mul_assoc, ← he', inv_mul_cancel_left]]
  group

theorem RootPosition.phase {w : WeylLift S T} (s : RootPosition R χ a w g g')
    (h : GenericPosition S.oppositePair χ g) (h' : GenericPosition T.oppositePair χ g')
    (μ : Measure U) (hμ : μ.IsHaarMeasure) :
    ∃ f H, Over a f ∧ PhaseChart R χ w (h.full μ hμ) (h'.full μ hμ) f H := by
  cases s with
  | real p hw hc =>
    obtain ⟨c,hc'⟩ := p.minimalCells hw (h.generic_full μ hμ) hc
      (realScaledMeasure (groundScale a) (groundScale_pos a))
    refine ⟨_,_,?_,PhaseChart.real p hw a _ _ (groundScale_sq a) hc'⟩
    rfl
  | complex p hw hc =>
    let z := realToComplex a
    have hz : 0 < ‖(z : ℂ)‖₊ := nnnorm_pos.mpr z.ne_zero
    obtain ⟨c,hc'⟩ := p.minimalCells hw (h.generic_full μ hμ) hc
      (complexScaledMeasure _ hz)
    refine ⟨_,_,?_,PhaseChart.complex p hw z _ hz rfl hc'⟩
    rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
