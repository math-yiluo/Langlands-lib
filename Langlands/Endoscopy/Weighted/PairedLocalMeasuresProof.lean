import Langlands.Endoscopy.Weighted.PairedLocalMeasures
import Langlands.Endoscopy.Weighted.PairedAtTransferProof

/-! # Global choices of paired reduction measures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie RootInduction RationalLie
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private theorem extendChoice {α β : Type*} {C : β → Type*} (base : ∀ b, C b)
    {f : α → β} (hf : Function.Injective f) (m : ∀ a, C (f a)) :
    ∃ n : ∀ b, C b, ∀ a, n (f a) = m a := by
  have h (b : β) : ∃ z : C b, ∀ a, f a = b → HEq z (m a) := by
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨m a, fun a' ha => by rw [hf ha]⟩
    · exact ⟨base b, fun a ha => (hb ⟨a, ha⟩).elim⟩
  choose n hn using h
  exact ⟨n, fun a => eq_of_heq (hn _ a rfl)⟩

namespace StableLieFamily

variable {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {σ : Γ →* A.datum.Aut} {S : Set A.I} {h : IsLevi A σ S}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} (U : StableLieFamily h π e)

local notation "K" => SeparableClosure F

theorem withMeasures_unramified (m : U.MeasureSystem) :
    (U.withMeasures m).Unramified ↔ U.Unramified := by
  constructor <;> intro H i <;> exact ⟨⟨(H i).1.pinning, (H i).1.units⟩, (H i).2⟩

private theorem measureAtNode (hw : IsUnit (Nat.card A.datum.weylGroup : K))
    {p : RegularParameter π σ S} {X : ToralPoint A K}
    (hx : toralOrbit S X = p.val) (hr : ToralRegular X) (R : U.Chart p X)
    {dt : pointMeasure R.T} (ht : ReductionHaar (U.coordinates R) R.hm.1 dt)
    (i : (trivial h).Row) :
    ∃ m : (U.data p i).Measures, ∃ f : (U.data p i).TorusIdentifications R.T,
      LieSumData.InducedByTorus f dt m := by
  have hident : Nonempty ((U.data p i).TorusIdentifications R.T) := by
    refine ⟨fun c => Classical.choice ?_⟩
    let t := (U.A i).restrict
    obtain ⟨T, j, d, _, hm, -, hd, hi⟩ := localStabilizerChart (U.Ui i)
      (weylUnitCentralizer _ (U.Ci i).P.toSplitPinning) (t.map p) _ (t.map_rep hx) c
    obtain ⟨f, -, -⟩ := (U.toralChart R).existsUnique_iso hr hw R.hm.1 hm.1 (t.chart hd)
    exact (hi R.T f).nonempty
  obtain ⟨f⟩ := hident
  let := (U.allMeasures p i).1
  let := (U.allMeasures p i).2.1
  let := (U.allMeasures p i).2.2
  obtain ⟨m, hm, -⟩ := (torusLieMeasure (U.data p i) (U.coordinates R) R.hm.1 f).1 dt ht.1
  exact ⟨m, f, hm⟩

/-- Choose one system on a prescribed family of representatives. -/
theorem measureSystem (hw : IsUnit (Nat.card A.datum.weylGroup : K))
    (X : RegularParameter π σ S → ToralPoint A K)
    (hx : ∀ p, toralOrbit S (X p) = p.val) (hr : ∀ p, ToralRegular (X p)) :
    ∃ m : U.MeasureSystem, ∀ p,
      ∃ (R : (U.withMeasures m).Chart p (X p)) (dt : pointMeasure R.T),
        ReductionHaar ((U.withMeasures m).coordinates R) R.hm.1 dt ∧
        (U.withMeasures m).Uses R dt := by
  have charts (p) : Nonempty (U.Chart p (X p)) :=
    LocalLieFamily.OrdinaryChart.nonempty (U.Ui (full h))
      (weylUnitCentralizer _ (U.Ci (full h)).P.toSplitPinning) _ _
      ((U.A (full h)).restrict.map_rep (hx p))
  let R := fun p => Classical.choice (charts p)
  choose dt hdt _ using fun p => (reductionHaar (U.coordinates (R p)) (R p).hm.1).2.1
  choose n hn using fun p i => U.measureAtNode hw (hx p) (hr p) (R p) (hdt p) i
  have extend (i : (trivial h).Row) :
      ∃ m : ∀ b, ((U.Ui i).family.data b).Measures, ∀ p, m (U.parameter p i) = n p i :=
    extendChoice (C := fun b => ((U.Ui i).family.data b).Measures) (U.Ui i).measures
      ((U.A i).restrict.injective (π := π)) (fun p => n p i)
  choose m hm using extend
  refine ⟨m, fun p => ?_⟩
  let Z := R p
  let Z' : (U.withMeasures m).Chart p (X p) :=
    ⟨Z.hx, Z.T, Z.j, Z.hj, Z.hm, Z.g, Z.z, Z.hz, Z.hg, Z.c, Z.conj, Z.d, Z.hd⟩
  refine ⟨Z', dt p, hdt p, fun i => ?_⟩
  change ∃ f : (U.data p i).TorusIdentifications (R p).T,
    LieSumData.InducedByTorus f (dt p) (m i (U.parameter p i))
  rw [hm i p]
  exact hn p i

end StableLieFamily

theorem pairedLocalMeasures {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (ht : ParameterUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second) :
    PairedLocalMeasuresStatement M U W ht j := by
  intro hp hj
  choose X hx hr using fun p : RegularParameter π ρ.first M.first => p.property.1
  let Y := fun r => toralTransport ψ _ ht.1 (X (j.symm r))
  have hy (r) : toralOrbit M.second (Y r) = r.val := by
    unfold Y
    rw [hj _ _ (hx _), j.apply_symm_apply]
  have hs (r) : ToralRegular (Y r) := by
    obtain ⟨σ, hσ⟩ := exists_matching_lines ψ
    intro i
    exact mt (toralTransport_zero_iff ht.1 (X (j.symm r)) (hσ i)).mpr (hr _ (σ i))
  obtain ⟨m, hm⟩ := U.measureSystem ht.2.1 X hx hr
  obtain ⟨n, hn⟩ := W.measureSystem ht.2.2 Y hy hs
  refine ⟨m, n, U.withMeasures_unramified m, W.withMeasures_unramified n,
    fun p => ⟨X p, hx p, hm p⟩, fun r => ⟨Y r, hy r, hn r⟩, fun p => ?_⟩
  have he : Y (j p) = toralTransport ψ _ ht.1 (X p) := by simp only [Y, j.symm_apply_apply]
  obtain ⟨R, dt, hdt, hu⟩ := hm p
  obtain ⟨Z, du, hdu, hw⟩ := hn (j p)
  refine ⟨X p, Y (j p), hx p, hy _, he.symm ▸ PairedPoint.transport ht.1 (X p),
    R, Z, dt, du, ?_, hu, hw⟩
  have hc := (congrArg (fun y => ToralChart M.second ρ.second π.proj y
    ((W.withMeasures n).coordinates Z)) he).mp ((W.withMeasures n).toralChart Z)
  have htori := toralCentralizers ρ M π.proj ht.1 (X p) _ _ ht.2.1 (hr p)
    ((U.withMeasures m).toralChart R) hc
  exact ((pairedReductionHaar ψ _ _ R.hm.1 Z.hm.1 hp htori).2.2.2.2 dt du hdt hdu).1

end Langlands.Endoscopy.Weighted
