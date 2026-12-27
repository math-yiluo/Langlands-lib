import Langlands.Endoscopy.Weighted.PairedBranchTables
import Langlands.Endoscopy.Weighted.DiagonalRetainedOrder

/-! # Reduction of the paired identity to the places of a diagonal model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates RootInduction
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {p : ℕ} [Fact p.Prime] [CharP F p]
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  (hw₁ : ¬ p ∣ Nat.card A.datum.weylGroup) (hw₂ : ¬ p ∣ Nat.card B.datum.weylGroup)
  (hg : ¬ p ∣ Nat.card Γ)

local notation "E" => trivial M.levi₁

/-- Comparison of the retained positive table together with the normalized
auxiliary tables at the places of a transverse section. -/
def PlaceComparison {r : ℕ} [NeZero r] (D : (E).DiagonalModel π r)
    (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized) (a m : ℕ) : Prop :=
  ∀ {Z : ToralPoint A (SeparableClosure F)} {J : D.Jet Z a}
    (R : TameResultant D.k A.datum (E).endoscopicDatum) {x} (hx : J.Sections m x)
    (ht : DiagonalModel.Transverse.{u,v,u} D R x),
    D.retainedOrder hx ≤ Nat.card A.I • ((a : ℝ) : WithTop ℝ) →
    ∀ (T : D.BranchList p hx) (U : BranchTables R ht T e)
      (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second),
    D.Represents x b → b.Integral → c.Integral →
    ∀ (X : ToralPoint A (SeparableClosure F)) (Y : ToralPoint B (SeparableClosure F)),
    toralOrbit M.first X = b.val → toralOrbit M.second Y = c.val → PairedPoint ψ X Y →
    U.Whole hd (Table.positive hd hw₁ hw₂ hg L N hl hn b c)

/-- The degree is chosen after the bound on the order of the jet. The field
size threshold may depend on both. -/
def LargeComparison (e : V ≃ₗ[ℝ] RealCocharacters A) (π : UnramifiedQuotient F Γ) : Prop :=
  ∀ r : ℕ, ∀ [NeZero r], 1 < r → (¬ p ∣ r) → Nat.card Γ ∣ r →
    ∀ a m₀ : ℕ, ∃ m ≥ m₀, ∃ q : ℕ, ∀ (P : UnramifiedStage F) [CharP P.K p]
      (d : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]), q < residueCardinality P.K →
    ∀ (Z : InfinityCartan A (ResidueField P.K)) (W : InfinityCartan B (ResidueField P.K)),
    PairedPoint ψ Z.point W.point →
    ∀ (L : StableLieFamily M.levi₁ (P.quotient π d) e)
      (N : StableLieFamily M.levi₂ (P.quotient π d) (e.trans (realPush ψ)))
      (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized)
      (D : (E).DiagonalModel (P.quotient π d) r),
      Module.finrank D.k D.K = DiagonalTwist.splittingDegree r →
      PlaceComparison hd hw₁ hw₂ hg D L N hl hn a m

include he in
theorem LargeComparison.nearby (hp : ψ.LatticeCompatible p)
    (large : LargeComparison hd hw₁ hw₂ hg e π)
    {b : RegularParameter π ρ.first M.first} (hb : b.Integral)
    {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
    (hx : toralOrbit M.first X = b.val) (hxy : PairedPoint ψ X Y) {n : ℕ}
    (dx : LeviJetDepth M.first (algebraicExtensionAddValuation F (SeparableClosure F)) X n)
    (dy : LeviJetDepth M.second (algebraicExtensionAddValuation F (SeparableClosure F)) Y n) :
    NearbyComparison hd hw₁ hw₂ hg e π X Y n := by
  have : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  have hW : IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  let r := (p + 1) * Nat.card Γ
  obtain ⟨hr, hrp, hΓ⟩ := DiagonalTwist.degree_choice p hg
  let : NeZero r := ⟨ne_of_gt (Nat.zero_lt_of_lt hr)⟩
  let a := leviJetOrder M.first n
  obtain ⟨m, hm, q, hq⟩ := large r hr hrp hΓ a
    (max (DiagonalTwist.splittingDegree r * (r-1) + (a+1) + 1) (a+1+1+r))
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  obtain ⟨s, hs⟩ := DiagonalModel.exists_transverse.{u,v,u} (E) r a m hm₁ hm₂
  refine ⟨max (max q s) (r * Nat.card A.I), ?_⟩
  intro P _ _ _ d hsize Z W hzw L N hl hn
  obtain ⟨hqs, hsize'⟩ := max_lt_iff.mp hsize
  obtain ⟨hq', hs'⟩ := max_lt_iff.mp hqs
  obtain ⟨D, hD⟩ := DiagonalModel.exists_fixedDegree (E) (P.quotient π d) p hw₁ hr hrp hΓ hsize'
  obtain ⟨J⟩ := D.jet_nonempty ((P.parameter_integral_iff d b).mpr hb) (P.parameter_rep d hx) a
  have hJ : D.Liftable J := by
    refine ⟨J.eventually_sections (E).endoscopic_matches D.exponent D.large, ?_⟩
    intro m x hsec
    obtain ⟨b', ⟨hrep, hint, _, _⟩, _⟩ :=
      J.existsUnique_lift (E).endoscopic_matches hW hb hx dx hsec
    exact ⟨b', hrep, hint⟩
  have : CharP D.k p := (algebraMap D.k P.K).charP (algebraMap D.k P.K).injective p
  have hW' : IsUnit (Nat.card A.datum.weylGroup : D.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff D.k p]
  obtain ⟨R⟩ := (E).exists_resultant hW'
  obtain ⟨x, hsec, htr⟩ := hs D hs' hD R J hJ
  obtain ⟨b', ⟨hrep, hint, _, ⟨X', ⟨hx', hmatch⟩, _⟩⟩, _⟩ :=
    J.existsUnique_lift (E).endoscopic_matches hW hb hx dx hsec
  obtain ⟨c', Y', hpair⟩ := hmatch.exists_paired (M := M) hp hxy dy.roots hint hx'
  have hbound := DiagonalModel.retainedOrder_le hsec hrep hx' hmatch.upperDepth
    (le_leviJetOrder M.first n)
  obtain ⟨T⟩ := DiagonalModel.branchList_nonempty p hsec hJ
  obtain ⟨U⟩ := BranchTables.nonempty hd hp hw₁ R htr T e
  have hwhole := hq P d hq' Z W hzw L N hl hn D hD R hsec htr hbound T U b' c'
    hrep hint hpair.integral X' Y' hx' hpair.rep hpair.pair
  exact ⟨b', c', X', Y', hx', hpair.rep, hmatch, hpair.nearby, hwhole.compared hd he⟩

/-- It suffices to match the full convolution for transverse sections in
large degree and over sufficiently large residue fields. -/
theorem pairedLocalIdentity_of_placeComparison (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) (p : ℕ) [Fact p.Prime] [CharP F p]
    (large : ∀ {Δ : Type v} [Group Δ] [Finite Δ] {τ : CommonAction ψ Δ}
      (J : LeviPair τ) (π' : UnramifiedQuotient F Δ) (hp : τ.GoodAt p)
      (hg' : ¬ p ∣ Nat.card Δ) (hd' : LeviDirections τ.first J.first),
      InvariantFrame τ.first e → LargeComparison hd' (fun h => hp.2.1 (dvd_mul_of_dvd_left h _))
        (fun h => hp.2.2 (dvd_mul_of_dvd_left h _)) hg' e π') :
    PairedLocalIdentity M L N p := by
  apply pairedLocalIdentity_of_nearby L N p
  intro Δ _ _ τ J π' hp hg' hd' he' b c X Y hx hy hxy n dx dy
  exact (large J π' hp hg' hd' he').nearby hd' he' _ _ hg' hp.1 b.property hx hxy dx dy

end Langlands.Endoscopy.Weighted.PairedCut
