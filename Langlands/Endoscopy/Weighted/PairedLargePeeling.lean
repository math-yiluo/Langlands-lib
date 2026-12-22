import Langlands.Endoscopy.Weighted.ScalarPositiveRows
import Langlands.Endoscopy.Weighted.PairedPrimePeeling
import Langlands.Endoscopy.Weighted.FullPairedInterval
import Langlands.Endoscopy.Weighted.InfinityCartan

/-! # Reduction to peeling with a regular pair at infinity -/

noncomputable section
universe z u v w
open Filter

namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction PrimeDescent LocalField
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- The splitting on the full interval of invariant Levi cuts uses the fixed
flats on the first side and the two adapted systems of cuts. -/
def PairedCut.splitting (M : LeviPair ρ) (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e) : (PairedCut.interval M hd).Splitting e where
  invariant := he
  spaces := hd.cut.spaces e
  flats _ := rfl
  first := ((PairedCut.interval M hd).adapted hd).1
  second := ((PairedCut.interval M hd).adapted hd).2

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι] [Fintype ι]
  {I : PairedInterval M ι} (S : I.Splitting e)

/-- Block comparison input at a single field. It concerns normalized rows at
paired regular integral parameters and assumes the existence of a matching
pair of regular split Cartan values over the residue field. -/
def PairedInterval.Splitting.PeelingAt (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ (Z : InfinityCartan A (ResidueField F)) (W : InfinityCartan B (ResidueField F)),
    PairedPoint ψ Z.point W.point →
    ∀ {π : UnramifiedQuotient F Γ} (U : StableLieFamily M.levi₁ π e)
      (U' : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
    (∀ i, (U.Ui i).Normalized) → (∀ i, (U'.Ui i).Normalized) →
    ∀ (b : IntegralRegularParameter π ρ.first M.first)
      (c : IntegralRegularParameter π ρ.second M.second)
      (X : ToralPoint A (SeparableClosure F)) (Y : ToralPoint B (SeparableClosure F)),
    toralOrbit M.first X = b.val.val → toralOrbit M.second Y = c.val.val → PairedPoint ψ X Y →
    S.Peels.{z} (U.positiveRow b.val) (U'.positiveRow c.val)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
  {L : StableLieFamily M.levi₁ π e} {N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
  (p : ℕ) [Fact p.Prime] [CharP F p]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fact p.Prime] in
private theorem weyl_unit {D : BasedDatum} {σ : Γ →* D.datum.Aut} (hp : GroupGoodAt D σ p) :
    IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
  have h : IsUnit (Nat.card D.datum.weylGroup : F) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff F p]
    exact fun hd => hp (dvd_mul_of_dvd_left hd _)
  simpa only [map_natCast] using h.map (algebraMap F (SeparableClosure F))

/-- It suffices to peel over the large unramified stages. No comparison
of the chosen upper Haar measures across the two families is needed. -/
theorem PairedAt.of_large_peeling (hp : ρ.GoodAt p) (hl : L.Unramified) (hn : N.Unramified)
    (b : IntegralRegularParameter π ρ.first M.first) (c : IntegralRegularParameter π ρ.second M.second)
    (H : PairedAt M L N b.val c.val) (r : ℕ)
    (large : ∀ (P : UnramifiedStage F) [CharP P.K p], r < residueCardinality P.K →
      S.PeelingAt.{z} P.K) :
    L.stable b.val = (ρ.coefficient M : ℂ) * N.stable c.val := by
  let m := Nat.card Γ * (L.rowPeriod b.val * N.rowPeriod c.val)
  have hm : 0 < m := Nat.mul_pos Nat.card_pos (Nat.mul_pos (L.rowPeriod_pos _) (N.rowPeriod_pos _))
  have hd : L.rowPeriod b.val * N.rowPeriod c.val ∣ m := dvd_mul_left _ _
  have dl := (dvd_mul_right _ _).trans hd
  have dn := (dvd_mul_left _ _).trans hd
  let P := UnramifiedStage.atIndex F m
  let : ∀ ℓ, Algebra F (SeparableClosure (P ℓ).K) := fun ℓ =>
    Algebra.compHom _ (algebraMap F (P ℓ).K)
  let : ∀ ℓ, IsScalarTower F (P ℓ).K (SeparableClosure (P ℓ).K) := fun _ =>
    IsScalarTower.of_algebraMap_eq' rfl
  have hdeg (ℓ : ℕ) : Module.finrank F (P ℓ).K ≡ 1 [MOD Nat.card Γ] :=
    (UnramifiedStage.congruence F m ℓ).of_dvd (dvd_mul_right _ _)
  let b' := fun ℓ => (P ℓ).parameter (hdeg ℓ) b.val
  let c' := fun ℓ => (P ℓ).parameter (hdeg ℓ) c.val
  let R (ℓ : ℕ) : L.ScalarRows b.val (P ℓ) (b' ℓ) :=
    (L.scalarRows_nonempty b.val (P ℓ) hl (weyl_unit p hp.2.1) (hdeg ℓ)
      ((UnramifiedStage.congruence F m ℓ).of_dvd dl)).some
  let Q (ℓ : ℕ) : N.ScalarRows c.val (P ℓ) (c' ℓ) :=
    (N.scalarRows_nonempty c.val (P ℓ) hn (weyl_unit p hp.2.2) (hdeg ℓ)
      ((UnramifiedStage.congruence F m ℓ).of_dvd dn)).some
  have hr := UnramifiedStage.eventual_finrank F hm
  refine H.of_prime_peeling p hp.1 S (fun ℓ => (R ℓ).upper.positiveRow (b' ℓ))
    (fun ℓ => (Q ℓ).upper.positiveRow (c' ℓ))
    (L.positiveRow_descent b.val hm dl hr R) (N.positiveRow_descent c.val hm dn hr Q) ?_
  obtain ⟨X, Y, hx, hy, hxy, -⟩ := H
  filter_upwards [UnramifiedStage.eventual_residue F hm,
    degree_large hm (residueCardinality_gt_one F) (max r (Nat.card A.I))] with ℓ hq ht hℓ
  have hb : max r (Nat.card A.I) < residueCardinality (P ℓ).K := by rwa [hq hℓ]
  have : CharP (P ℓ).K p := charP_of_injective_algebraMap (algebraMap F (P ℓ).K).injective p
  have : CharP (ResidueField (P ℓ).K) p := by
    have hv : (p : ↥𝒪[(P ℓ).K]) = 0 := by apply Subtype.ext; simp
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (IsLocalRing.residue ↥𝒪[(P ℓ).K]), hv, map_zero])
  obtain ⟨Z, W, hzw⟩ := InfinityCartan.paired ρ (ResidueField (P ℓ).K) p hp (max_lt_iff.mp hb).2
  exact large (P ℓ) (max_lt_iff.mp hb).1 Z W hzw (R ℓ).upper (Q ℓ).upper
    (R ℓ).normalized (Q ℓ).normalized
    ⟨b' ℓ, ((P ℓ).parameter_integral_iff (hdeg ℓ) b.val).mpr b.property⟩
    ⟨c' ℓ, ((P ℓ).parameter_integral_iff (hdeg ℓ) c.val).mpr c.property⟩
    _ _ ((P ℓ).parameter_rep (hdeg ℓ) hx) ((P ℓ).parameter_rep (hdeg ℓ) hy)
    (fun x y h => congrArg (P ℓ).values (hxy x y h))

end Langlands.Endoscopy.Weighted
