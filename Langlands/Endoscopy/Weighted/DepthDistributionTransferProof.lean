import Langlands.Endoscopy.Weighted.DepthDistributionTransfer
import Langlands.Endoscopy.Weighted.RankUniformTransferProof
import Langlands.Endoscopy.Weighted.LaurentDistributionTransferProof

/-! # Simultaneous lifts and the transpose at each rational depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard SimultaneousTransfer OrbitalGerm RegularParameter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

section Depth

variable {A B : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {k : Type*} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    {σ : Γ →* A.datum.Aut} {S : Set A.I} {p : RegularParameter π σ S}
    {q : RegularParameter π' σ S} {P : LabelField π₀ π} {Q : LabelField π₀ π'}

/-- Check depth on any given representative. -/
theorem RegularParameter.mem_depthSet_iff {X : ToralPoint A (SeparableClosure F)}
    (hx : toralOrbit S X = p.val) (r : ℚ) :
    p ∈ depthSet π σ S r ↔ ∀ χ, ((r : ℝ) : WithTop ℝ) ≤
      LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ) := by
  refine ⟨?_, fun h => ⟨X, hx, h⟩⟩
  rintro ⟨Y, hy, h⟩
  obtain ⟨w, _, rfl⟩ := toralOrbit_eq_iff.mp (hy.trans hx.symm)
  exact fun χ => h (w.symm χ)

/-- Use a Weyl translate of the tame lift whose flag is admissible. -/
theorem RegularParameter.HasLabel.mem_depthSet_iff {C : FieldFrame k F} {E : TameFrame C}
    {G : TameGrading E} {z : StableLabelSpace π₀ σ S} (hz : p.HasLabel G z) (r : ℚ) :
    p ∈ depthSet π σ S r ↔ z.val.InPiece r := by
  obtain ⟨a, ha, X, l, hx, hl, h⟩ := hz
  obtain ⟨l', hl', had⟩ := z.property.1
  obtain ⟨w, hw, rfl⟩ := labelOrbit_eq_iff.mp (hl.trans hl'.symm)
  have he : toralOrbit S (weylPoint w X) = a.val :=
    (toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm.trans hx
  have hy : toralOrbit S (E.geometricPoint (weylPoint w X)) = p.val :=
    (congrArg E.geometricOrbit he).trans ha
  rw [RegularParameter.mem_depthSet_iff hy, ← hl', labelOrbit_inPiece_iff,
    ← (h.weyl hw).inPiece_iff had r]
  apply forall_congr'
  intro χ
  change ((r : ℝ) : WithTop ℝ) ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
    (weylPoint w X χ).val ↔ _
  rw [← G.val_eq, G.graded.mem_piece]
  cases G.graded.val (weylPoint w X χ) <;> simp

/-- No comparison of ordinary classes is required for the depth test. -/
theorem RegularParameter.Matches.mem_depthSet_iff (hm : Matches P Q p q) (r : ℚ) :
    p ∈ depthSet π σ S r ↔ q ∈ depthSet π' σ S r := by
  obtain ⟨z, h, h'⟩ := hm
  exact (h.mem_depthSet_iff r).trans (h'.mem_depthSet_iff r).symm

variable {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

/-- The same graph carries every rational depth set onto its partner. -/
theorem MapsRegularParameters.image_depthSet {h : ToralUnits ψ (SeparableClosure F)}
    {j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second}
    (hj : MapsRegularParameters M π h j) (P : LabelField π₀ π) {N : ℕ}
    (ha : Module.finrank ℤ A.X ≤ N) (hb : Module.finrank ℤ B.X ≤ N)
    (hg : WaldspurgerGood N (ringChar k)) (hd : ¬ ringChar k ∣ parameterModulus ψ) (r : ℚ) :
    j '' depthSet π ρ.first M.first r = depthSet π ρ.second M.second r := by
  obtain ⟨hk, ⟨D⟩⟩ := (labellingInputs M k F).paired P.grading P.matches_quotient ha hb hg hd
  have he : j = D.transport := (mapsRegularParameters_unique M π h).unique hj D.maps
  obtain ⟨_, ⟨J, _, hJ, hcomm, _⟩, _⟩ := pairedLabelling ρ M π₀ hk D D
  have hiff (p : RegularParameter π ρ.first M.first) :
      p ∈ depthSet π ρ.first M.first r ↔ j p ∈ depthSet π ρ.second M.second r := by
    rw [he, ((D.first_graph.2.1 p _).mpr rfl).mem_depthSet_iff,
      ((D.second_graph.2.1 (D.transport p) _).mpr rfl).mem_depthSet_iff, hcomm]
    exact hJ _ r
  ext q
  obtain ⟨p, rfl⟩ := j.surjective q
  refine ⟨?_, fun hp => ⟨p, (hiff p).mpr hp, rfl⟩⟩
  rintro ⟨q, hq, heq⟩
  exact heq ▸ (hiff q).mp hq

end Depth

/-- Restrict both the field comparison and the regular distribution equation
using one choice of graphs and one matching of test quotients. -/
theorem depthDistributionTransfer.{a,x,y,b,z,t,g,u,v,w,o,d,i,f,l,s}
    {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (N : ℕ) {k : Type s} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [CharZero L] {π : UnramifiedQuotient F Γ} (R : ComparisonFields k π L)
    {Ω : Type o} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    (D : Tests.{d,i}) (E : Tests.{f,l}) (ι : RegularParameter R.other ρ.first M.first → D.Index)
    (κ : RegularParameter R.other ρ.second M.second → E.Index) :
    DepthDistributionTransferStatement.{a,x,y,b,z,t,g,u,v,w,o,d,i,f,l,s} M N R m D E ι κ := by
  intro ha hb hlt hlat
  obtain ⟨h2, hbound⟩ := max_lt_iff.mp hlt
  have hg : WaldspurgerGood N (ringChar k) := by
    refine ⟨CharP.char_is_prime k _, ?_, fun _ _ hn A => rootPrimeTests_of_lt hn hbound A⟩
    unfold eventualBound at hbound
    omega
  have hd := not_dvd_parameterModulus ρ ha hb h2 hg hlat
  obtain ⟨-, -, ht⟩ := rankUniformTransfer.{a,x,y,b,z,t,g,s,u,v,w} M N k π L
    R.first.frame.card R.second.frame.card ha hb h2 hg hlat
  obtain ⟨h, h', j, j', hj, hj', hm, hf⟩ := ht R
  have hc (C : (matchedCenter m).Clearing) : C.coefficient = ρ.coefficient M :=
    (DualCenterData.latticeComparison (matchedCenter m) C ρ M (fixedOrbitIndex m)).1
  have image' := hj'.image_depthSet R.second ha hb hg hd
  refine ⟨exists_center_clearing _, hc, h, h', j, j', hj, hj', hm, fun r =>
    ⟨hj.image_depthSet R.first ha hb hg hd r, image' r, fun _ _ h => h.mem_depthSet_iff r⟩, ?_⟩
  intro hD hE h₁ h₂
  have hE' (f : E.Test) (hh : ∀ q, E.orbital (κ (j' q)) f = 0) : f ∈ E.kernel := by
    apply hE
    intro s
    obtain ⟨q, rfl⟩ := j'.surjective s
    exact hh q
  obtain ⟨T, ht, -⟩ := OrbitalGerm.matchingEquiv D E ι (fun q => κ (j' q)) hD hE' h₁ h₂
  refine ⟨T, ht, fun r => ⟨?_, ?_⟩⟩
  · unfold regularSpan
    rw [Submodule.map_span, ← image' r]
    simp only [Set.image_image, ht]
  intro V _ _ _ e U W X Y hA hB hU hW hX hY HA HB hUW hXY hsrc
  obtain ⟨m₁, m₂, n₁, n₂, -, -, -, -, -, -, hsc, hsc', hcmp⟩ := hf U W X Y
  have hred := hcmp hA hB hU hW hX hY HA HB
  have horig (q) (hq : q ∈ depthSet R.other ρ.first M.first r) :
      X.stable q = (ρ.coefficient M : ℂ) * Y.stable (j' q) := by
    obtain ⟨p, hpq, -⟩ := hm.2.2.2.2.2 q
    have hp := (hpq.mem_depthSet_iff r).mpr hq
    obtain ⟨c, -, hx, hy⟩ := hsc.compare hsc' (hUW p hp) (hXY q hq) (hred p q hpq)
    rw [hx, hy, hsrc p hp, mul_left_comm]
  refine ⟨horig, ?_⟩
  intro C S S' hS hS' δ hδ
  refine LinearMap.eqOn_span (f := S) (g := (C.coefficient : ℂ) • S'.comp T.toLinearMap.dualMap) ?_ hδ
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hq' : j' q ∈ depthSet R.other ρ.second M.second r := by
    rw [← image' r]
    exact Set.mem_image_of_mem _ hq
  change S (D.eval (ι q)) = (C.coefficient : ℂ) * S' (T.toLinearMap.dualMap (D.eval (ι q)))
  rw [hS q hq, ht, hS' _ hq', hc, horig q hq]

end Langlands.Endoscopy.Weighted
