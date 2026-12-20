import Langlands.Endoscopy.CoTempered.AlmostSupercuspidal
import Langlands.Endoscopy.CoTempered.NeighborSign
import Langlands.Representation.Classification.Segments

/-! # Positive derivatives in the almost supercuspidal case

Detect the first derivative in an actual normalized Jacquet module. The packet inputs
concern the full and penultimate derivatives and the compatibility of the first
derivative with Aubert duality.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u g r w v a

/-- An occurrence in a maximal proper parabolic of the supplied group, with
GL factor a real determinant twist of an irreducible unitary supercuspidal. -/
def JacquetTwistOccurs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (Y : F.TopologicalData)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π : SmoothRep.{0,g,r} ℂ G) (m : ℕ) (s : ℝ) : Prop :=
  letI := Y.topology
  ∃ (P : Subgroup G) (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    let L := C.levi P h
    L.k = m ∧ ∃ (ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := L.k))
      (τ : SmoothRep.{0,g,r} ℂ L.H), IsUnitarizable ρ.obj.representation ∧
        L.Occurs π (Y.segmentFactor ρ.obj s) τ

/-- `q₀` represents the tempered member `σ` and `p₀` represents its Aubert dual `π₀`.
`A` acts by unsigned duality and `D`, `D'` take first derivatives at conjugate
contragredient GL representations. The last two clauses use nonvanishing at
order one less than the multiplicity and detection in the actual Jacquet module. -/
def InitialJacquetInputs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (Y : F.TopologicalData)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π₀ : SmoothRep.{0,g,r} ℂ G)
    {W : Type w} [DecidableEq W] (dim : W → ℕ) (S : DerivativeSystem.{w,v} W)
    (σ : S.Rep) {U : Type a} (q₀ p₀ : U) (A : Module.End ℕ (U →₀ ℕ))
    (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) : Prop :=
  let v := Finsupp.single q₀ 1
  Function.Injective A ∧ A v = Finsupp.single p₀ 1 ∧
    ∀ c d, 2 ≤ d → (c, d) ∈ S.param σ →
      let k := (S.param σ).count (c, d)
      A (D c d v) = D' c d (A v) ∧
      (S.deriv c d σ = none ↔ (D c d ^ k) v = 0) ∧
      (2 ≤ k → (D c d ^ k) v = 0 → (D c d ^ (k - 1)) v ≠ 0) ∧
      (D' c d (Finsupp.single p₀ 1) ≠ 0 →
        JacquetTwistOccurs Y C π₀ (dim c) (-(((d : ℝ) - 1) / 2)))

/-- The block conditions needed for Lemma 7.2.2(1), conditional on the
Jacquet realizations of the derivative formulas in Appendix C. -/
def InitialJacquetStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Y : F.TopologicalData)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G],
    letI := Y.topology
    ∀ (C : ClassicalParabolics F.Carrier G) (π₀ : SmoothRep.{0,g,r} ℂ G),
      IsAlmostSupercuspidal C π₀ →
      ∀ {W : Type w} [DecidableEq W] (dim : W → ℕ) (S : DerivativeSystem.{w,v} W)
        (σ : S.Rep) {U : Type a} (q₀ p₀ : U) (A : Module.End ℕ (U →₀ ℕ))
        (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)),
        InitialJacquetInputs Y C π₀ dim S σ q₀ p₀ A D D' →
        ∀ c d, 2 ≤ d → (c, d) ∈ S.param σ →
          (S.param σ).count (c, d) ≤ 1 ∧ S.deriv c d σ = none

end Langlands.Endoscopy.CoTempered
