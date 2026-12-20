import Langlands.Endoscopy.Weighted.PairedAtTransfer
import Langlands.Endoscopy.Weighted.LocalCompactProof
import Langlands.Endoscopy.Weighted.LocalComparison
import Langlands.Endoscopy.Weighted.PairedMatchingProof
import Langlands.Endoscopy.Weighted.RegularFacetProof
import Langlands.Endoscopy.Weighted.RestrictedChartProof

/-! # Comparison on the local paired graph -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie RootInduction RationalLie
open scoped NNReal CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

section
universe a x y g d u v w

variable {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    {P : LabelField π₀ π} {Q : LabelField π₀ π'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}

namespace StableLieFamily

variable {σ : Γ →* A.datum.Aut} {S : Set A.I} {h : IsLevi A σ S}
    (U : StableLieFamily h π e) {p : RegularParameter π σ S}
    {X : ToralPoint A (SeparableClosure F)} {R : U.Chart p X} {dt : pointMeasure R.T}

theorem toralChart (R : U.Chart p X) : ToralChart S σ π.proj X (U.coordinates R) := by
  let C := U.Ci (full h)
  exact (U.A (full h)).restrict.chart
    (R.chart (conjugateToralChart _ _ π.proj C.P C.L.weight))

/-- Realize a local evaluation by its actual chart and identifications. -/
def regularTower (hx : toralOrbit S X = p.val) (hu : U.Uses R dt) : RegularLieTower p where
  X := X
  orbit := hx
  T := R.T
  hT := R.hm.1
  e := U.coordinates R
  chart := U.toralChart R
  sums := U.asTower hu
  root := full h

theorem regularTower_reduction (hx : toralOrbit S X = p.val) (hu : U.Uses R dt) :
    (U.regularTower hx hu).reductionValue =
      (compactRatio (U.coordinates R) R.hm.1 : ℂ)⁻¹ * U.standardize.stable p := by
  obtain ⟨dn, hn, z, hz, he⟩ := ((U.regularTower hx hu).isReductionValue_iff _).mpr rfl
  exact he.symm.trans ((U.asTower hu).standard_scale (U.coordinates R) R.hm.1 hn
    (U.standardize_standard p) hz (full h))

theorem standardize_stable_eq (U' : StableLieFamily h π' e)
    (hA : U.A = U'.A) (hU : U.Unramified) (hU' : U'.Unramified)
    {N : ℕ} (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ A.X ≤ N)
    (H : WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    {q : RegularParameter π' σ S} (hm : RegularParameter.Matches P Q p q)
    (hp : p.Integral) (hq : q.Integral) : U.standardize.stable p = U'.standardize.stable q := by
  obtain ⟨D, C, T⟩ := U
  obtain ⟨D', C', T'⟩ := U'
  change D = D' at hA
  subst D'
  unfold stable LieSumData.stableValue
  apply congrArg (fun J => (trivial h).tower.stable J (full h))
  funext i
  let R := (D i).restrict
  have hm' := hm.restrict R hg hr
    (regularLabelling P.grading π π₀ _ _) (regularLabelling Q.grading π' π₀ _ _)
  exact (LocalLieFamily.compared_one H hF hL
    (U := (T i).standardize) (U' := (T' i).standardize)
    ⟨(T i).standardize_integral (hU i).1, (T i).standardize_standard, (hU i).2.2,
      weylUnitCentralizer _ (C i).P.toSplitPinning⟩
    ⟨(T' i).standardize_integral (hU' i).1, (T' i).standardize_standard, (hU' i).2.2,
      weylUnitCentralizer _ (C' i).P.toSplitPinning⟩
    hg (R.e.finrank_eq.trans_le hr) hm' ((R.integral_iff p).mpr hp)
    ((R.integral_iff q).mpr hq)).value_eq

theorem regularTower_eq (U' : StableLieFamily h π' e)
    {q : RegularParameter π' σ S} {X' : ToralPoint A (SeparableClosure L)}
    {R' : U'.Chart q X'} {dt' : pointMeasure R'.T}
    (hx : toralOrbit S X = p.val) (hu : U.Uses R dt)
    (hx' : toralOrbit S X' = q.val) (hu' : U'.Uses R' dt')
    (hw : IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k))
    (hm : RegularParameter.Matches P Q p q) (hs : U.standardize.stable p = U'.standardize.stable q) :
    (U.regularTower hx hu).reductionValue = (U'.regularTower hx' hu').reductionValue := by
  have he : compactRatio (U.coordinates R) R.hm.1 = compactRatio (U'.coordinates R') R'.hm.1 :=
    (U.regularTower hx hu).compactRatio_eq_of_matches (U'.regularTower hx' hu') h hw hm
  rw [regularTower_reduction, regularTower_reduction, he, hs]

end StableLieFamily

variable {B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {U : StableLieFamily M.levi₁ π e} {W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
    {p : RegularParameter π ρ.first M.first} {r : RegularParameter π ρ.second M.second}

theorem PairedPoint.eq_transport {K : Type*} [Field K] {X : ToralPoint A K} {Y : ToralPoint B K}
    (hxy : PairedPoint ψ X Y) (hu : ToralUnits ψ K) : toralTransport ψ K hu X = Y := by
  obtain ⟨f, _, hf, _⟩ := clearedCharacterMaps ψ
  have hne := (hu.1.mul hu.2.1).ne_zero
  rw [← Nat.cast_mul] at hne
  ext x
  apply mul_left_cancel₀ hne
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul]
  have hx : ψ.pull (ratMap B.X ((firstIndex ψ * secondIndex ψ) • x)) = ratMap A.X (f x) := by
    rw [map_nsmul, map_nsmul, hf]
  exact (toralTransport_eval hu X hx).trans (hxy _ _ hx).symm

theorem PairedAt.graph (h : PairedAt M U W p r) {hu : ToralUnits ψ (SeparableClosure F)}
    {j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second}
    (hj : MapsRegularParameters M π hu j) : j p = r := by
  obtain ⟨X, Y, hx, hy, hxy, _⟩ := h
  apply Subtype.ext
  rw [← hj p X hx, hxy.eq_transport hu, hy]

theorem PairedPoint.normalization {X : ToralPoint A (SeparableClosure F)}
    {Y : ToralPoint B (SeparableClosure F)} (hxy : PairedPoint ψ X Y)
    (hp : GoodPrime ψ (ringChar 𝓀[F])) (ht : ParameterUnits ψ (SeparableClosure F))
    (hx : toralOrbit M.first X = p.val) (hy : toralOrbit M.second Y = r.val)
    {R : U.Chart p X} {Z : W.Chart r Y} {dt : pointMeasure R.T} {du : pointMeasure Z.T}
    (hh : PairedHaar ψ (U.coordinates R) (W.coordinates Z) dt du)
    (hu : U.Uses R dt) (hw : W.Uses Z du) :
    ∃ a : ℝ≥0, 0 < a ∧ U.stable p = (a : ℂ)⁻¹ * (U.regularTower hx hu).reductionValue ∧
      W.stable r = (a : ℂ)⁻¹ * (W.regularTower hy hw).reductionValue := by
  apply ((U.regularTower hx hu).matchedValues_iff M ht.1 (W.regularTower hy hw) hp ht.2.1
    ((congrArg (toralOrbit M.second) (hxy.eq_transport ht.1)).trans hy) _ _).mp
  exact ⟨1, hxy.eq_transport ht.1, dt, du, hh, ⟨_, U.asTower_evaluates hu, rfl⟩,
    _, W.asTower_evaluates hw, rfl⟩

end

private theorem rescalePairedAt (a d : ℝ≥0) (ha : 0 < a) (z : ℂ) :
    (d : ℂ)⁻¹ * z = ((a / d : ℝ≥0) : ℂ) * ((a : ℂ)⁻¹ * z) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  rw [div_eq_mul_inv, mul_comm (a : ℂ), mul_assoc, ← mul_assoc (a : ℂ),
    mul_inv_cancel₀ ha', one_mul]

theorem pairedAtTransfer.{a,x,y,b,z,t,g,d,u,v,w} {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (U' : StableLieFamily M.levi₁ π' e) (W' : StableLieFamily M.levi₂ π' (e.trans (realPush ψ))) :
    PairedAtTransferStatement M P Q U W U' W' := by
  intro hlt p r q s hpair hpair' hm
  obtain ⟨hp, hp', ht, ht', h⟩ := (pairedMatching M k π L P.frame.card Q.frame.card hlt).2 P Q
  obtain ⟨⟨j, hj, _⟩, ⟨j', hj', _⟩, hgraph⟩ := h ht.1 ht'.1
  obtain ⟨hi, hi', hmatch, hi₂, _⟩ := hgraph j j' hj hj'
  have hr := hpair.graph hj
  have hs := hpair'.graph hj'
  subst r s
  have hh := (hmatch p q).mp hm
  have hint := (hi p).trans ((hi₂ p q hm).trans (hi' q).symm)
  refine ⟨hh, hint, ?_⟩
  intro hA hB hU hW hU' hW' HA HB hF hL hT hT'
  suffices H : ∃ a : ℝ≥0, 0 < a ∧ U'.stable q = (a : ℂ) * U.stable p ∧
      W'.stable (j' q) = (a : ℂ) * W.stable (j p) by
    refine ⟨H, fun C => ?_⟩
    obtain ⟨a, ha, h₁, h₂⟩ := H
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [h₁, h₂, mul_left_comm C (a : ℂ), mul_right_inj' ha']
  by_cases hpi : p.Integral
  · have hqi := hint.mp hpi
    have hg := (pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt).1
    have hu₁ := U.standardize_stable_eq U' hA hU hU' hg (le_max_left _ _) HA hF hL hm hpi hqi
    have hw₁ := W.standardize_stable_eq W' hB hW hW' hg (le_max_right _ _) HB hF hL hh
      ((hi p).mp hpi) ((hi' q).mp hqi)
    obtain ⟨X, Y, hx, hy, hxy, R, Z, dt, du, hd, hu, hw⟩ := hpair
    obtain ⟨X', Y', hx', hy', hxy', R', Z', dt', du', hd', hu', hw'⟩ := hpair'
    obtain ⟨a, ha, h₁, h₂⟩ := hxy.normalization hp ht hx hy hd hu hw
    obtain ⟨d, hd₀, h₁', h₂'⟩ := hxy'.normalization hp' ht' hx' hy' hd' hu' hw'
    have e₁ := U.regularTower_eq U' hx hu hx' hu' (hg.weyl_unit (le_max_left _ _) ρ.first) hm hu₁
    have e₂ := W.regularTower_eq W' hy hw hy' hw' (hg.weyl_unit (le_max_right _ _) ρ.second) hh hw₁
    refine ⟨a / d, div_pos ha hd₀, ?_, ?_⟩
    · rw [h₁', h₁, e₁, rescalePairedAt a d ha]
    · rw [h₂', h₂, e₂, rescalePairedAt a d ha]
  · have hqi := mt hint.mpr hpi
    refine ⟨1, one_pos, ?_, ?_⟩
    · rw [U.stable_zero hT hpi, U'.stable_zero hT' hqi, mul_zero]
    · rw [W.stable_zero hT (mt (hi p).mpr hpi), W'.stable_zero hT' (mt (hi' q).mpr hqi), mul_zero]

end Langlands.Endoscopy.Weighted
