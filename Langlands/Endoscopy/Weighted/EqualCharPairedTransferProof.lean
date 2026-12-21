import Langlands.Endoscopy.Weighted.EqualCharPairedTransfer
import Langlands.Endoscopy.Weighted.PairedLocalMeasuresProof

/-! # Applying the equal-characteristic identity on a single pair of families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie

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

theorem reduced_eq (U' : StableLieFamily h π' e)
    (hA : U.A = U'.A) (hU : U.Unramified) (hU' : U'.Unramified)
    {N : ℕ} (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ A.X ≤ N)
    (H : WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    (hT : ToralIntegralStatement.{u}) (hT' : ToralIntegralStatement.{v})
    {q : RegularParameter π' σ S} (hm : RegularParameter.Matches P Q p q)
    (hi : p.Integral ↔ q.Integral) (hp : U.ReducedAt p) (hq : U'.ReducedAt q) :
    U.stable p = U'.stable q := by
  by_cases hpi : p.Integral
  · have hc := U.standardize_stable_eq U' hA hU hU' hg hr H hF hL hm hpi (hi.mp hpi)
    obtain ⟨X, hx, R, dt, hdt, hu⟩ := hp
    obtain ⟨Y, hy, R', dt', hdt', hu'⟩ := hq
    have he := U.regularTower_eq U' hx hu hy hu' (hg.weyl_unit hr σ) hm hc
    have h₁ := ((U.regularTower hx hu).isReductionValue_iff (U.stable p)).mp
      ⟨dt, hdt, _, U.asTower_evaluates hu, rfl⟩
    have h₂ := ((U'.regularTower hy hu').isReductionValue_iff (U'.stable q)).mp
      ⟨dt', hdt', _, U'.asTower_evaluates hu', rfl⟩
    exact h₁.trans (he.trans h₂.symm)
  · rw [U.stable_zero hT hpi, U'.stable_zero hT' (mt hi.mpr hpi)]

end StableLieFamily
end

theorem equalCharPairedTransfer.{a,x,y,b,z,t,g,d,u,v,w} {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Fact (ringChar k).Prime] [CharP F (ringChar k)]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (U' : StableLieFamily M.levi₁ π' e) (W' : StableLieFamily M.levi₂ π' (e.trans (realPush ψ))) :
    EqualCharPairedTransferStatement M P Q U W U' W' := by
  intro hlt
  obtain ⟨hp, hp', ht, ht', h⟩ := (pairedMatching M k π L P.frame.card Q.frame.card hlt).2 P Q
  obtain ⟨⟨j, hj, _⟩, ⟨j', hj', _⟩, hgraph⟩ := h ht.1 ht'.1
  have hg := (pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt).1
  have good : ρ.GoodAt (ringChar k) := by
    refine ⟨(padicComparison ψ _).mp ?_, hg.groupGoodAt (le_max_left _ _) ρ.first,
      hg.groupGoodAt (le_max_right _ _) ρ.second⟩
    rw [← P.frame.residue_char]
    exact hp
  obtain ⟨m, n, hu, hw, hr, hs, he⟩ := pairedLocalMeasures M U W ht j hp hj
  obtain ⟨m', n', hu', hw', hr', hs', he'⟩ := pairedLocalMeasures M U' W' ht' j' hp' hj'
  have hm := hgraph j j' hj hj'
  refine ⟨good, ht, ht', j, j', m, n, m', n', hj, hj', hm, he, he', hr, hs, hr', hs', ?_⟩
  intro hA hB hU hW hU' hW' HA HB hF hL hT hT'
  obtain ⟨hi, hi', hmatch, hi₂, _, cover⟩ := hm
  have comp (p q) (hpq : RegularParameter.Matches P Q p q) :
      (U.withMeasures m).stable p = (U'.withMeasures m').stable q ∧
      (W.withMeasures n).stable (j p) = (W'.withMeasures n').stable (j' q) := by
    have h₁ := (hi p).trans ((hi₂ p q hpq).trans (hi' q).symm)
    exact ⟨(U.withMeasures m).reduced_eq (U'.withMeasures m') hA (hu.mpr hU) (hu'.mpr hU')
      hg (le_max_left _ _) HA hF hL hT hT' hpq h₁ (hr p) (hr' q),
      (W.withMeasures n).reduced_eq (W'.withMeasures n') hB (hw.mpr hW) (hw'.mpr hW')
        hg (le_max_right _ _) HB hF hL hT hT' ((hmatch p q).mp hpq) (hi₂ p q hpq)
        (hs (j p)) (hs' (j' q))⟩
  refine ⟨comp, fun hV H => ?_⟩
  have hid := H.regular good hV (hu.mpr hU) (hw.mpr hW) hT j hi (fun p => he p.val)
  constructor
  · intro q
    obtain ⟨p, hpq, _⟩ := cover q
    obtain ⟨h₁, h₂⟩ := comp p q hpq
    rw [← h₁, ← h₂, hid p]
  · intro q s hqs
    obtain ⟨p, hpq, _⟩ := cover q
    have hv := (pairedAtTransfer M P Q (U.withMeasures m) (W.withMeasures n) U' W'
      hlt p (j p) q s (he p) hqs hpq).2.2 hA hB (hu.mpr hU) (hw.mpr hW) hU' hW'
      HA HB hF hL hT hT'
    exact (hv.2 (ρ.coefficient M : ℂ)).mp (hid p)

end Langlands.Endoscopy.Weighted
