import Langlands.Endoscopy.Weighted.DiagonalInduction
import Langlands.Endoscopy.Weighted.GeneratorEquation

/-! # Descent from local equations at interpolating sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField Filter
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r]

local notation "Ω" => SeparableClosure F

namespace DiagonalModel
variable (B : E.DiagonalModel π r) {X : ToralPoint D (SeparableClosure F)} {N : ℕ}

/-- The local parameter is represented by the twisted expansion of the sections. -/
def Represents (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair)
    (c : RegularParameter π ρ S) : Prop :=
  E.endoscopicChart.Represents (B.twist.P.localPoint B.twist.E B.data.T x) c

/-- The prescribed sections exist in every sufficiently large degree, and
all admissible tuples represent integral parameters. -/
structure Liftable (J : B.Jet X N) : Prop where
  sections : ∀ᶠ m : ℕ in atTop, ∃ x, J.Sections m x
  lift (m : ℕ) (x) : J.Sections m x → ∃ c, B.Represents x c ∧ c.Integral

/-- A single choice of sections giving the local equation at their expansion. -/
def SectionEquation (J : B.Jet X N) (L : E.LocalData A π e) : Prop :=
  ∃ m x, J.Sections m x ∧ ∃ c, B.Represents x c ∧ c.Integral ∧ L.Equation c

theorem sectionEquation_of_eventually (J : B.Jet X N) (h : B.Liftable J) (L : E.LocalData A π e)
    (he : ∀ᶠ m : ℕ in atTop, ∀ x, J.Sections m x → ∀ c, B.Represents x c → c.Integral →
      L.Equation c) : B.SectionEquation J L := by
  obtain ⟨m, ⟨x, hs⟩, hm⟩ := (h.sections.and he).exists
  obtain ⟨c, hc, hi⟩ := h.lift m x hs
  exact ⟨m, x, hs, c, hc, hi, hm x hs c hc hi⟩

end DiagonalModel

namespace LocalData
variable {L : E.LocalData A π e} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)} {n : ℕ}
    {Q : UnramifiedStage F} [Algebra F (SeparableClosure Q.K)]
    [IsScalarTower F Q.K (SeparableClosure Q.K)] {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    {B : E.DiagonalModel (Q.quotient π hn) r}
    {J : B.Jet (Q.values.comp X) (leviJetOrder S n)}
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F)) (hb : b.Integral)
    (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n)

include hw hb hx hd in
theorem liftable : B.Liftable J := by
  refine ⟨J.eventually_sections E.endoscopic_matches B.exponent B.large, ?_⟩
  intro m x hs
  obtain ⟨c, ⟨hc, hi, _, _⟩, _⟩ :=
    J.existsUnique_lift E.endoscopic_matches hw hb hx hd.jet hs
  exact ⟨c, hc, hi⟩

include hw hb hx hd in
theorem ScalarDiagram.nearby_of_sectionEquation (R : L.ScalarDiagram b Q (Q.parameter hn b))
    (h : B.SectionEquation J R.data) : R.NearbySolution X n := by
  obtain ⟨m, x, hs, c, hc, _, he⟩ := h
  obtain ⟨ha, hj⟩ := J.rational_approx hs
  exact R.nearbySolution_of_tameJet E.endoscopic_matches hw hb hx hd ha hj hc he

/-- For each prescribed depth one may impose a residue bound. It suffices to
solve the equation at one section tuple for each liftable prescription over
large unramified fields. -/
theorem standard_of_sections (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (large : (¬ p ∣ Nat.card D.datum.weylGroup) → (¬ p ∣ Nat.card Γ) →
      E.HasChamber → InvariantFrame σ e →
      ∀ r : ℕ, ∀ [NeZero r], 1 < r → (¬ p ∣ r) → Nat.card Γ ∣ r →
      ∀ N : ℕ, ∃ q : ℕ, ∀ (Q : UnramifiedStage F) [CharP Q.K p],
        q < residueCardinality Q.K → InfinityCartan D (ResidueField Q.K) →
        ∀ {π' : UnramifiedQuotient Q.K Γ} (R : E.LocalData A π' e),
        R.U.Normalized → (∀ i, (R.Ui i).Normalized) →
        ∀ (B : E.DiagonalModel π' r) (Z : ToralPoint D (SeparableClosure Q.K)) (J : B.Jet Z N),
        B.Liftable J → B.SectionEquation J R) : StandardLocalIdentity L p := by
  apply L.standard_of_nearby_stages p
  intro hw hg hc hf hu hi b hb X hx n _ hd
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  let r := (p + 1) * Nat.card Γ
  obtain ⟨hr, hp, hΓ⟩ := DiagonalTwist.degree_choice p hg
  let : NeZero r := ⟨ne_of_gt (Nat.zero_lt_of_lt hr)⟩
  obtain ⟨q, hq⟩ := large hw hg hc hf r hr hp hΓ (leviJetOrder S n)
  refine ⟨max q (r * Nat.card D.I), 1, one_pos, ?_⟩
  intro Q _ _ _ hn hperiod _ hsize hinfty
  obtain ⟨hq', hsize'⟩ := max_lt_iff.mp hsize
  obtain ⟨R⟩ := L.scalarDiagram_nonempty b Q hu hi hW hn hperiod
  obtain ⟨B⟩ := DiagonalModel.nonempty E (Q.quotient π hn) p hw hr hp hΓ hsize'
  obtain ⟨J⟩ := B.jet_nonempty ((Q.parameter_integral_iff hn b).mpr hb) (Q.parameter_rep hn hx)
    (leviJetOrder S n)
  have hJ : B.Liftable J := liftable hW hb hx hd
  exact ⟨R, R.nearby_of_sectionEquation hW hb hx hd
    (hq Q hq' hinfty R.data R.normalized R.normalized_rows B _ J hJ)⟩

end LocalData
end Langlands.Endoscopy.Weighted.RootInduction
