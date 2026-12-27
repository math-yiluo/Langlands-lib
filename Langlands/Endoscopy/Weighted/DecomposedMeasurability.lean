import Langlands.Endoscopy.Weighted.LocalChamberDifference
import Langlands.Endoscopy.Weighted.DecomposedProduct

/-! # Measurable chamber differences for products of local factors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie InvariantCut
open scoped ValuativeRel
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {D : LeviSpaces ι V} {T : LeviRootRow D ⊤}

/-- Test the density and chamber differences on the full root row of a block. -/
abbrev MeasurableDifferences (B : LeviBlock.{w,x,y} T) : Prop := B.block.MeasurableDifferences T.R

theorem measurableDifferences_point (T : LeviRootRow D ⊤) (z : ℂ) :
    (point.{w,x,y} T z).MeasurableDifferences :=
  ⟨fun _ => measurable_const, fun _ _ _ => measurable_const (a := (0 : D.flat ⊥) - 0)⟩

theorem MeasurableDifferences.product [BorelSpace V] {B : LeviBlock.{w,x,y} T} {C : LeviBlock.{w,u,t} T}
    (hB : B.MeasurableDifferences) (hC : C.MeasurableDifferences) (ht : HasRows T) :
    (B.product C ht).MeasurableDifferences := HeightBlock.MeasurableDifferences.product hB hC
end LeviBlock

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

omit [Finite Γ] in
theorem LocalLieFamily.measurableDifferences_globalBlock [BorelSpace V]
    {Δ : Type v'} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
    (h : InvariantCut σ M) (f : Δ →* Γ) (d : ℕ) {C : LocalLevi δ (σ.comp f) M}
    (U : LocalLieFamily C e) (b : RegularParameter δ (σ.comp f) M) (χ : LeviClasses (U.y b) → ℂ) :
    (U.globalBlock h f d b χ).MeasurableDifferences (relativeRoots e σ Set.univ) :=
  HeightBlock.MeasurableDifferences.restrict (h.decompositionRestriction e f) d
    (U.measurableDifferences_localBlock b χ)

namespace RootInduction.LocalData
variable {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}

namespace Auxiliary
/-- Measurability on the original, induced and proper Levi rows simultaneously. -/
structure MeasurableDifferences (Y : L.Auxiliary.{u,x,y} hw hg hc he) : Prop where
  original : Y.remove.MeasurableDifferences
  induced : ∀ j, (Y.induced j).MeasurableDifferences
  lower : ∀ N hn R hr, (Y.lower N hn R hr).MeasurableDifferences

theorem measurableDifferences_point (z : ℂ) : (point.{u,x,y} L hw hg hc he z).MeasurableDifferences :=
  ⟨LeviBlock.measurableDifferences_point _ z, fun _ => LeviBlock.measurableDifferences_point _ z,
    fun _ _ _ _ => LeviBlock.measurableDifferences_point _ z⟩

variable [BorelSpace V] {X Y : L.Auxiliary.{u,x,y} hw hg hc he}

theorem MeasurableDifferences.product (hX : X.MeasurableDifferences) (hY : Y.MeasurableDifferences) :
    (X.product Y).MeasurableDifferences :=
  ⟨hX.original.product hY.original (L.C.invariantCut.hasRows _ _),
    fun j => (hX.induced j).product (hY.induced j) ((L.Ci j).invariantCut.hasRows _ _),
    fun N hn R hr => (hX.lower N hn R hr).product (hY.lower N hn R hr)
      ((L.lowerModel hw hg hc N R hr).C.invariantCut.hasRows _ _)⟩

theorem measurableDifferences_productList (Ys : List (L.Auxiliary.{u,x,y} hw hg hc he))
    (hs : ∀ Y ∈ X :: Ys, Y.MeasurableDifferences) : (X.productList Ys).MeasurableDifferences := by
  induction Ys generalizing X with
  | nil => exact hs X List.mem_cons_self
  | cons Y Ys ih =>
    exact (hs X List.mem_cons_self).product (ih (X := Y) fun Z hz => hs Z (List.mem_cons_of_mem _ hz))
end Auxiliary

namespace LocalFactor
variable [BorelSpace V] (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)

theorem measurableDifferences_auxiliary : (W.auxiliary he).MeasurableDifferences := by
  have h := W.represents he
  constructor
  · unfold LeviBlock.MeasurableDifferences
    rw [h.original]
    exact LocalLieFamily.measurableDifferences_globalBlock _ _ _ _ _ _
  · intro j
    unfold LeviBlock.MeasurableDifferences
    rw [h.induced j]
    exact LocalLieFamily.measurableDifferences_globalBlock _ _ _ _ _ _
  · intro N hn R hr
    unfold LeviBlock.MeasurableDifferences
    rw [h.lower N hn R hr]
    exact LocalLieFamily.measurableDifferences_globalBlock _ _ _ _ _ _

theorem measurableDifferences_product (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) :
    (product he Ws).MeasurableDifferences := by
  cases Ws with
  | nil => exact Auxiliary.measurableDifferences_point 1
  | cons W Ws =>
    apply Auxiliary.measurableDifferences_productList
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact W.measurableDifferences_auxiliary he
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp hy
    exact X.measurableDifferences_auxiliary he

end LocalFactor
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
