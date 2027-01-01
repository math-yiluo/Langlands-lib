import Langlands.Endoscopy.Weighted.DiagonalOrbitMatches
import Langlands.Endoscopy.Weighted.LocalFaceModelExistenceProof

/-! # Descent using a single orbit comparison for each jet -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 18000
universe u v a b c w z t s

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace DiagonalModel
variable {r : ℕ} [NeZero r] (B : E.DiagonalModel π r) (L : E.LocalData A π e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (hc : E.HasChamber) (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    {N : ℕ} {Z : ToralPoint D (SeparableClosure F)} (J : B.Jet Z N)

omit [CharP F p] [Fact p.Prime] in
/-- The jet controls the discriminant at the retained place for all interpolating sections. -/
def BoundedJet : Prop :=
  B.Liftable J ∧ ∀ (m : ℕ) (x) (hx : J.Sections m x),
    B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ)

/-- A choice of even degree, transverse section, branch list and finite lift
with compatible orbit expansions for the original and induced terms. -/
def OrbitSection : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  ∃ (m : ℕ), Even m ∧ ∃ (R : TameResultant B.k D.datum E.endoscopicDatum)
    (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair)
    (hx : J.Sections m x) (ht : Transverse.{u,v,u} B R x)
    (T : B.BranchList p hx) (b : RegularParameter π ρ S) (hb : B.Represents x b),
    b.Integral ∧ ∃ U : B.FiniteLift (B.twist.P.functionFields true).F (B.twist.P.functionFields true).E x,
      U.OrbitMatches.{u,v,a,b,c,w,z,t,s} L hw hg hc he H R T ht h hi hb

variable {B L hw hg hc he H h hi J}

theorem OrbitSection.sectionEquation (hJ : B.BoundedJet J)
    (ho : B.OrbitSection.{u,v,a,b,c,w,z,t,s} L hw hg hc he H h hi J) : B.SectionEquation J L := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨m, hm, R, x, hx, ht, T, b, hb, hi', U, hu⟩ := ho
  have htr := U.traceMatches_of_orbits L hw hg hc he H R T ht h hi hb (hJ.2 m x hx) hm hu
  have counts := U.traceCounts_of_matches L hw hg hc he H R T ht h hi hb _ htr
    (branchPartition T.places.length)
  have whole := LocalData.PeelBlocks.whole_of_traceCounts _ _ _ Nat.card_pos.ne' counts
  exact ⟨m, x, hx, b, hb, hi', LocalData.LocalFactor.equation he _ h hi b _
    (localFaceModelStatement_holds π p) whole⟩

end DiagonalModel

namespace LocalData

/-- At a sufficiently deep retained parameter, both liftability and the order
bound persist for every section with the prescribed jet. -/
theorem boundedJet {L : E.LocalData A π e} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)} {n r : ℕ} [NeZero r]
    {Q : UnramifiedStage F} [Algebra F (SeparableClosure Q.K)]
    [IsScalarTower F Q.K (SeparableClosure Q.K)] {hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]}
    {B : E.DiagonalModel (Q.quotient π hn) r}
    {J : B.Jet (Q.values.comp X) (leviJetOrder S n)}
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F)) (hb : b.Integral)
    (hx : toralOrbit S X = b.val) (hd : L.DiagramDepth b X n) : B.BoundedJet J := by
  refine ⟨liftable hw hb hx hd, fun _ _ hsec => ?_⟩
  obtain ⟨c, ⟨hrep, _, _, ⟨Y, ⟨hy, hmatch⟩, _⟩⟩, _⟩ :=
    J.existsUnique_lift E.endoscopic_matches hw hb hx hd.jet hsec
  exact DiagonalModel.retainedOrder_le hsec hrep hy hmatch.upperDepth (le_leviJetOrder S n)

/-- It suffices to find one orbit comparison for each bounded jet at large
unramified stages. The model can depend on the stage, the degree and the
lift on the jet. An extra congruence on the stage degree is allowed. -/
theorem standard_of_orbitSections (L : E.LocalData A π e) (p : ℕ) [Fact p.Prime] [CharP F p]
    (simple : ∀ {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [CharP K p] {Δ : Type u} [Group Δ] [Finite Δ]
      (δ : UnramifiedQuotient K Δ), SimpleBaseTransferStatement.{u,u,v,a,b,c,w} δ p)
    (large : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e) (N : ℕ),
      ∃ q d : ℕ, 0 < d ∧ ∀ (Q : UnramifiedStage F) [CharP Q.K p]
        [Algebra F (SeparableClosure Q.K)] [IsScalarTower F Q.K (SeparableClosure Q.K)]
        (hn : Module.finrank F Q.K ≡ 1 [MOD Nat.card Γ]),
        Module.finrank F Q.K ≡ 1 [MOD d] → q < residueCardinality Q.K →
        InfinityCartan D (ResidueField Q.K) →
        ∀ (T : E.LocalData A (Q.quotient π hn) e) (h : T.U.Normalized)
          (hi : ∀ i, (T.Ui i).Normalized),
        ∃ (r : ℕ) (_ : NeZero r) (B : E.DiagonalModel (Q.quotient π hn) r),
          ∀ (H : DiagonalModel.AuxiliaryInputs.{u,v,a,b,c,w} p)
          (Z : ToralPoint D (SeparableClosure Q.K)) (J : B.Jet Z N), B.BoundedJet J →
          B.OrbitSection.{u,v,a,b,c,w,z,t,s} T hw hg hc he H h hi J) :
    StandardLocalIdentity L p := by
  have H : DiagonalModel.AuxiliaryInputs.{u,v,a,b,c,w} p := by
    intro K _ _ _ _ _ Δ _ _ δ
    exact ⟨localFaceModelStatement_holds δ p, simple δ, transverseMoment δ p⟩
  apply L.standard_of_nearby_stages p
  intro hw hg hc he hu hi b hb X hx n _ hd
  have : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  obtain ⟨q, d, hd', hq⟩ := large hw hg hc he (leviJetOrder S n)
  refine ⟨q, d, hd', ?_⟩
  intro Q _ _ _ hn hperiod hmod hsize hinfty
  obtain ⟨T⟩ := L.scalarDiagram_nonempty b Q hu hi hW hn hperiod
  obtain ⟨r, hr, B, hB⟩ := hq Q hn hmod hsize hinfty T.data T.normalized T.normalized_rows
  obtain ⟨J⟩ := B.jet_nonempty ((Q.parameter_integral_iff hn b).mpr hb)
    (X := Q.values.comp X) (Q.parameter_rep hn hx)
    (leviJetOrder S n)
  have hJ := boundedJet (Q := Q) (hn := hn) (B := B) (J := J) hW hb hx hd
  exact ⟨T, T.nearby_of_sectionEquation hW hb hx hd (Q := Q) (hn := hn) (B := B) (J := J)
    ((hB H _ J hJ).sectionEquation hJ)⟩

end LocalData
end Langlands.Endoscopy.Weighted.RootInduction
