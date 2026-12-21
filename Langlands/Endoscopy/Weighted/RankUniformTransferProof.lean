import Langlands.Endoscopy.Weighted.RankUniformTransfer
import Langlands.Endoscopy.Weighted.EqualCharPairedTransferProof
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof
import Langlands.Endoscopy.Weighted.ToralIntegralProof

/-! # Local normalization on the paired graph at bounded rank -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

section

universe u
variable {A B : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {k : Type*} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {P : LabelField π₀ π}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- A reduction value can be computed with any reduced measure system,
even if its witness uses a different toral chart. -/
theorem StableLieFamily.regularTower_withMeasures
    {σ : Γ →* A.datum.Aut} {S : Set A.I} {h : IsLevi A σ S}
    (U : StableLieFamily h π e) {p : RegularParameter π σ S}
    {X : ToralPoint A (SeparableClosure F)} {R : U.Chart p X} {dt : pointMeasure R.T}
    (hx : toralOrbit S X = p.val) (hu : U.Uses R dt)
    (hw : IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k))
    (hm : RegularParameter.Matches P P p p)
    {m : U.MeasureSystem} (hr : (U.withMeasures m).ReducedAt p) :
    (U.regularTower hx hu).reductionValue = (U.withMeasures m).stable p := by
  obtain ⟨Y, hy, Q, du, hd, hv⟩ := hr
  have he := U.regularTower_eq (U.withMeasures m) hx hu hy hv hw hm rfl
  exact he.trans (((U.withMeasures m).regularTower hy hv).isReductionValue_iff _ |>.mp
    ⟨du, hd, _, (U.withMeasures m).asTower_evaluates hv, rfl⟩).symm

variable {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

/-- At odd residual characteristic the rank tests and lattice compatibility
already exclude every prime dividing the parameter modulus. -/
theorem not_dvd_parameterModulus {N p : ℕ} [Fact p.Prime]
    (ρ : CommonAction ψ Γ) (ha : Module.finrank ℤ A.X ≤ N) (hb : Module.finrank ℤ B.X ≤ N)
    (h2 : 2 < p) (hg : WaldspurgerGood N p) (hc : ψ.LatticeCompatible p) :
    ¬ p ∣ parameterModulus ψ := by
  obtain ⟨hp, hf, hs⟩ := (padicComparison ψ p).mpr hc
  simp only [parameterModulus, hp.dvd_mul, not_or]
  exact ⟨⟨fun hd => h2.not_ge (Nat.le_of_dvd (by decide : 0 < 2) hd), hf, hs⟩,
    fun hd => hg.groupGoodAt ha ρ.first (dvd_mul_of_dvd_left hd _),
    fun hd => hg.groupGoodAt hb ρ.second (dvd_mul_of_dvd_left hd _)⟩

theorem PairedLabelling.rescaling
    (D : PairedLabelling M π₀ P.grading π)
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (hp : GoodPrime ψ (ringChar (LocalField.ResidueField F)))
    (ht : ParameterUnits ψ (SeparableClosure F))
    (ha : IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k))
    (hb : IsUnit (Nat.card B.datum.weylGroup : AlgebraicClosure k))
    (hi : ∀ p, p.Integral ↔ (D.transport p).Integral)
    {m : U.MeasureSystem} {n : W.MeasureSystem}
    (hr : ∀ p, (U.withMeasures m).ReducedAt p) (hs : ∀ r, (W.withMeasures n).ReducedAt r) :
    PairedRescaling M U W D.transport m n := by
  have localScale (p : RegularParameter π ρ.first M.first) :
      ∃ a : ℝ≥0, 0 < a ∧ ((p.Integral → PairedAt M U W p (D.transport p)) →
        U.stable p = (a : ℂ) * (U.withMeasures m).stable p ∧
        W.stable (D.transport p) = (a : ℂ) * (W.withMeasures n).stable (D.transport p)) := by
    by_cases hpi : p.Integral
    · by_cases h : PairedAt M U W p (D.transport p)
      · obtain ⟨X, Y, hx, hy, hxy, R, Z, dt, du, hd, hu, hw⟩ := h
        obtain ⟨a, ha₀, h₁, h₂⟩ := hxy.normalization hp ht hx hy hd hu hw
        have e₁ := U.regularTower_withMeasures hx hu ha
          ((IsRegularLabelling.matches_iff (P := P) (Q := P)
            D.first_graph D.first_graph p p).mpr rfl) (hr p)
        have e₂ := W.regularTower_withMeasures hy hw hb
          ((IsRegularLabelling.matches_iff (P := P) (Q := P)
            D.second_graph D.second_graph _ _).mpr rfl) (hs _)
        refine ⟨a⁻¹, inv_pos.mpr ha₀, fun _ => ?_⟩
        rw [h₁, h₂, e₁, e₂, NNReal.coe_inv]
        simp
      · exact ⟨1, one_pos, fun h' => (h (h' hpi)).elim⟩
    · have hqi := mt (hi p).mpr hpi
      have hT := ToralIntegral.toralIntegralStatement.{u}
      refine ⟨1, one_pos, fun _ => ?_⟩
      rw [U.stable_zero hT hpi, W.stable_zero hT hqi, (U.withMeasures m).stable_zero hT hpi,
        (W.withMeasures n).stable_zero hT hqi, mul_zero]
      exact ⟨rfl, rfl⟩
  choose a ha' he using localScale
  exact ⟨a, ha', he⟩

variable
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π' : UnramifiedQuotient L Γ}
    {U : StableLieFamily M.levi₁ π e} {W : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
    {X : StableLieFamily M.levi₁ π' e} {Y : StableLieFamily M.levi₂ π' (e.trans (realPush ψ))}
    {j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second}
    {j' : RegularParameter π' ρ.first M.first ≃ RegularParameter π' ρ.second M.second}
    {m : U.MeasureSystem} {n : W.MeasureSystem} {μ : X.MeasureSystem} {ν : Y.MeasureSystem}

/-- Comparing the two local multipliers gives a single multiplier on a
matched pair. Only the two parameters under consideration need paired
measures, and only if integral. -/
theorem PairedRescaling.compare
    (h : PairedRescaling M U W j m n) (h' : PairedRescaling M X Y j' μ ν)
    {p : RegularParameter π ρ.first M.first} {q : RegularParameter π' ρ.first M.first}
    (hp : p.Integral → PairedAt M U W p (j p)) (hq : q.Integral → PairedAt M X Y q (j' q))
    (he : (U.withMeasures m).stable p = (X.withMeasures μ).stable q ∧
      (W.withMeasures n).stable (j p) = (Y.withMeasures ν).stable (j' q)) :
    ∃ c : ℝ≥0, 0 < c ∧ X.stable q = (c : ℂ) * U.stable p ∧
      Y.stable (j' q) = (c : ℂ) * W.stable (j p) := by
  obtain ⟨a, ha, hu⟩ := h
  obtain ⟨b, hb, hx⟩ := h'
  have hc : ((b q / a p : ℝ≥0) : ℂ) * (a p : ℂ) = (b q : ℂ) := by
    have hn : (a p : ℂ) ≠ 0 := by exact_mod_cast (ha p).ne'
    push_cast
    exact div_mul_cancel₀ _ hn
  refine ⟨b q / a p, div_pos (hb q) (ha p), ?_, ?_⟩
  · rw [(hx q hq).1, (hu p hp).1, he.1, ← mul_assoc, hc]
  · rw [(hx q hq).2, (hu p hp).2, he.2, ← mul_assoc, hc]

/-- Only lifts in both directions and the two reduced equalities are needed
for transfer of the regular identity with the original paired measures. -/
theorem PairedRescaling.transfer {Q : LabelField π₀ π'}
    (hmn : PairedRescaling M U W j m n) (hμν : PairedRescaling M X Y j' μ ν)
    (hm : PairedMatching M P Q j j')
    (hred : ∀ p q, RegularParameter.Matches P Q p q →
      (U.withMeasures m).stable p = (X.withMeasures μ).stable q ∧
      (W.withMeasures n).stable (j p) = (Y.withMeasures ν).stable (j' q))
    (hUW : ∀ p : IntegralRegularParameter π ρ.first M.first, PairedAt M U W p.val (j p.val))
    (hXY : ∀ q : IntegralRegularParameter π' ρ.first M.first, PairedAt M X Y q.val (j' q.val)) :
    (∀ p q, RegularParameter.Matches P Q p q →
      ∃ c : ℝ≥0, 0 < c ∧ X.stable q = (c : ℂ) * U.stable p ∧
        Y.stable (j' q) = (c : ℂ) * W.stable (j p)) ∧
    (PairedRegularIdentity M π j U.stable W.stable ↔
      PairedRegularIdentity M π' j' X.stable Y.stable) := by
  obtain ⟨_, _, _, _, forward, back⟩ := hm
  have common (p q) (hpq : RegularParameter.Matches P Q p q) :
      ∃ c : ℝ≥0, 0 < c ∧ X.stable q = (c : ℂ) * U.stable p ∧
        Y.stable (j' q) = (c : ℂ) * W.stable (j p) :=
    hmn.compare hμν (fun hp => hUW ⟨p, hp⟩) (fun hq => hXY ⟨q, hq⟩) (hred p q hpq)
  have equiv (p q) (hpq : RegularParameter.Matches P Q p q) :
      U.stable p = (ρ.coefficient M : ℂ) * W.stable (j p) ↔
      X.stable q = (ρ.coefficient M : ℂ) * Y.stable (j' q) := by
    obtain ⟨c, hc, h₁, h₂⟩ := common p q hpq
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [h₁, h₂, mul_left_comm (ρ.coefficient M : ℂ), mul_right_inj' hc']
  refine ⟨common, ?_, ?_⟩
  · intro he q
    obtain ⟨p, hpq, -⟩ := back q
    exact (equiv p q hpq).mp (he p)
  · intro he p
    obtain ⟨q, hpq, -⟩ := forward p
    exact (equiv p q hpq).mpr (he q)

end

theorem rankUniformTransfer.{a,x,y,b,z,t,g,d,u,v,w}
    {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (N : ℕ) (k : Type d) [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ)
    (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    RankUniformTransferStatement.{a,x,y,b,z,t,g,d,u,v,w} M N k π L := by
  intro hF hL ha hb h2 hg hc
  have hd := not_dvd_parameterModulus ρ ha hb h2 hg hc
  refine ⟨ComparisonFields.nonempty_iff.mpr ⟨hF, hL⟩,
    ⟨hc, hg.groupGoodAt ha ρ.first, hg.groupGoodAt hb ρ.second⟩, fun R => ?_⟩
  obtain ⟨hp, _, _, _, _, ht, _⟩ := (parameterPrime ψ R.first.tame).2 hd
  obtain ⟨hp', _, _, _, _, ht', _⟩ := (parameterPrime ψ R.second.tame).2 hd
  obtain ⟨hk, ⟨D⟩⟩ := (labellingInputs M k F).paired R.first.grading
    R.first.matches_quotient ha hb hg hd
  obtain ⟨_, ⟨D'⟩⟩ := (labellingInputs M k L).paired R.second.grading
    R.second.matches_quotient ha hb hg hd
  have hm := PairedLabelling.matching (P := R.first) (Q := R.second) D D' hk
  refine ⟨ht, ht', D.transport, D'.transport, D.maps, D'.maps, hm, ?_⟩
  intro V _ _ _ e U W X Y
  obtain ⟨hi, hi', hmatch, hi₂, _⟩ := hm
  obtain ⟨m, n, hu, hw, hr, hs, he⟩ := pairedLocalMeasures M U W ht D.transport hp D.maps
  obtain ⟨μ, ν, hx, hy, hr', hs', he'⟩ := pairedLocalMeasures M X Y ht' D'.transport hp' D'.maps
  have hwa := hg.weyl_unit ha ρ.first
  have hwb := hg.weyl_unit hb ρ.second
  refine ⟨m, n, μ, ν, he, he', hr, hs, hr', hs',
    D.rescaling (P := R.first) U W hp ht hwa hwb hi hr hs,
    D'.rescaling (P := R.second) X Y hp' ht' hwa hwb hi' hr' hs', ?_⟩
  intro hA hB hU hW hX hY HA HB p q hpq
  have hT := ToralIntegral.toralIntegralStatement.{u}
  have hT' := ToralIntegral.toralIntegralStatement.{v}
  have hint := (hi p).trans ((hi₂ p q hpq).trans (hi' q).symm)
  exact ⟨(U.withMeasures m).reduced_eq (X.withMeasures μ) hA (hu.mpr hU) (hx.mpr hX)
    hg ha HA ordinaryKernel ordinaryKernel hT hT' hpq hint (hr p) (hr' q),
    (W.withMeasures n).reduced_eq (Y.withMeasures ν) hB (hw.mpr hW) (hy.mpr hY)
      hg hb HB ordinaryKernel ordinaryKernel hT hT' ((hmatch p q).mp hpq)
      (hi₂ p q hpq) (hs (D.transport p)) (hs' (D'.transport q))⟩

end Langlands.Endoscopy.Weighted
