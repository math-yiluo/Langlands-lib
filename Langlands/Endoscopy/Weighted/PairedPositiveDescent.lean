import Langlands.Endoscopy.Weighted.PairedPrimePeeling
import Langlands.Endoscopy.Weighted.PositiveDescent

/-! # Descent from comparisons of ordinary rows over large residue fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Filter Nonstandard RootInduction
open Langlands.Ngo.Nonstandard LieSumData
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type*} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace StableLieFamily
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  {v : V ≃ₗ[ℝ] RealCocharacters D} (L : StableLieFamily h π v) (b : RegularParameter π σ S)

/-- The ordinary rows over another field, in the original induced diagram. -/
abbrev Rows (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :=
  ∀ i : (trivial h).Row, PositiveRow K (L.A i).η (L.A i).T ((L.A i).frame v)

/-- A common torus on a closed-orbit family, together with the charts used to
transport the measure to every row. -/
structure TorusRows where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine T.X.left]
  torus : IsTorus T.toGrp
  dt : pointMeasure T
  f (i : (trivial h).Row) : (L.data b i).TorusIdentifications T
  induced (i : (trivial h).Row) : InducedByTorus (f i) dt (L.measures b i)
  closed (i : (trivial h).Row) (c : (L.data b i).C) : (L.Ui i).ClosedOrbit (L.parameter b i) c

variable {L b}

def TorusRows.rows (R : L.TorusRows b) : L.Rows F := fun i =>
  { π := π
    C := L.Ci i
    U := L.Ui i
    b := L.parameter b i
    closed := R.closed i
    T := R.T
    affine := R.affine
    torus := R.torus
    f := R.f i
    dt := R.dt
    induced := R.induced i }

/-- The torus identifications supplied by a compatible stable family suffice. -/
def torusRowsOfUses {X : ToralPoint D (SeparableClosure F)} {R : L.Chart b X}
    {dt : pointMeasure R.T} (hu : L.Uses R dt)
    (hc : ∀ i c, (L.Ui i).ClosedOrbit (L.parameter b i) c) : L.TorusRows b where
  T := R.T
  torus := R.hm.1
  dt := dt
  f i := (hu i).choose
  induced i := (hu i).choose_spec
  closed := hc

end StableLieFamily

variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A}
  {L : StableLieFamily M.levi₁ π e} {N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
  {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
  {Idx : Type*} [PartialOrder Idx] [OrderBot Idx] [OrderTop Idx] [Fintype Idx] {I : PairedInterval M Idx}

/-- Both sets of ordinary rows over a common extension field. -/
structure PairedRows (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) where
  K : Type u
  [field : Field K]
  [valuation : ValuativeRel K]
  [topology : TopologicalSpace K]
  [localField : IsNonarchimedeanLocalField K]
  first : L.Rows K
  second : N.Rows K

attribute [instance] PairedRows.field PairedRows.valuation PairedRows.topology PairedRows.localField

/-- The row comparisons and the global and auxiliary block data may all be
chosen separately at each sufficiently large prime. -/
theorem PairedAt.of_extensions (H : PairedAt M L N b c) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : ψ.LatticeCompatible p) (R : L.TorusRows b) (Q : N.TorusRows c) (S : I.Splitting e) (m : ℕ)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ X : PairedRows L N,
      (∀ i, Nonempty ((R.rows i).Extension (X.first i) (PrimeDescent.degree m ℓ))) ∧
      (∀ i, Nonempty ((Q.rows i).Extension (X.second i) (PrimeDescent.degree m ℓ))) ∧
      S.Peels (fun i => (X.first i).value) (fun i => (X.second i).value)) :
    L.stable b = (ρ.coefficient M : ℂ) * N.stable c := by
  have : Nonempty (PairedRows L N) := ⟨{ K := F, first := R.rows, second := Q.rows }⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  choose! X hX using hn
  refine H.of_prime_peeling p hp S (fun ℓ i => ((X ℓ).first i).value)
    (fun ℓ i => ((X ℓ).second i).value) ?_ ?_ ?_
  · intro i
    exact (R.rows i).primeDescent m (K := fun ℓ => (X ℓ).K) (fun ℓ => (X ℓ).first i)
      ((eventually_ge_atTop n).mono fun ℓ hl hp => (hX ℓ hl hp).1 i)
  · intro i
    exact (Q.rows i).primeDescent m (K := fun ℓ => (X ℓ).K) (fun ℓ => (X ℓ).second i)
      ((eventually_ge_atTop n).mono fun ℓ hl hp => (hX ℓ hl hp).2.1 i)
  · exact (eventually_ge_atTop n).mono fun ℓ hl hp => (hX ℓ hl hp).2.2

end Langlands.Endoscopy.Weighted
