import Langlands.Endoscopy.Weighted.PrimeCount
import Langlands.Endoscopy.Weighted.InducedPeeling

/-! # Descent of the standard local identity along prime power extensions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Filter

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {K : ℕ → Type v} [∀ ℓ, Field (K ℓ)] [∀ ℓ, ValuativeRel (K ℓ)]
  [∀ ℓ, TopologicalSpace (K ℓ)] [∀ ℓ, IsNonarchimedeanLocalField (K ℓ)]

namespace LieSumData
variable {D : LieSumData F} {A : ∀ ℓ, LieSumData (K ℓ)}

/-- Comparisons of a Lie sum with the sums over the extension fields.
The translation groups and the bounds on weights can vary by rational class. -/
structure PrimeFamily (m : ℕ) (μ : D.Measures) (w : D.C → ℂ)
    (ν : ∀ ℓ, (A ℓ).Measures) (w' : ∀ ℓ, (A ℓ).C → ℂ) where
  classes : ∀ ℓ, D.C ≃ (A ℓ).C
  coeff : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∀ c, w c = w' ℓ (classes ℓ c)
  cosets : ∀ c, D.UnitCosets c
  normalized (c) : (cosets c).Normalized μ
  Λ : D.C → Type u
  [group : ∀ c, Group (Λ c)]
  B : D.C → Submodule ℤ ℂ
  fg (c) : (B c).FG
  order (c) : ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
    FML.ord (K ℓ) (lieDiscriminant (K ℓ) ((A ℓ).point (classes ℓ c))) =
      FML.ord F (lieDiscriminant F (D.point c))
  compare (c) : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ Q : (A ℓ).UnitCosets (classes ℓ c),
    Q.Normalized (ν ℓ) ∧ Nonempty ((cosets c).Comparison Q (PrimeDescent.degree m ℓ) (B c) (Λ c))

attribute [instance] PrimeFamily.group

theorem PrimeFamily.descent {m : ℕ} {μ : D.Measures} {w : D.C → ℂ}
    {ν : ∀ ℓ, (A ℓ).Measures} {w' : ∀ ℓ, (A ℓ).C → ℂ}
    (P : PrimeFamily (A := A) m μ w ν w')
    (hq : ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
      LocalField.residueCardinality (K ℓ) = LocalField.residueCardinality F ^ PrimeDescent.degree m ℓ) :
    PrimeDescent (fun ℓ => (A ℓ).value (ν ℓ) (w' ℓ)) (D.value μ w) := by
  refine PrimeDescent.value (A := A) (ν := ν) P.classes P.coeff fun c => ?_
  refine PrimeDescent.unitTerm (A := A) (ν := ν) (a := fun ℓ => P.classes ℓ c)
    (P.normalized c) (P.fg c) ?_ (P.compare c)
  filter_upwards [hq, P.order c] with ℓ hq hd hp using ⟨hq hp, hd hp⟩

end LieSumData

namespace RootInduction
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M}

theorem expansion_descent {f : ℕ → E.Row → ℂ} {x : E.Row → ℂ}
    (h : ∀ i, PrimeDescent (fun ℓ => f ℓ i) (x i)) :
    PrimeDescent (fun ℓ => E.expansion (f ℓ)) (E.expansion x) := by
  unfold expansion
  apply PrimeDescent.mul_left
  refine PrimeDescent.sum (f := fun ℓ q => (E.lifts.ambientIndex q : ℂ)⁻¹ *
      E.tower.stable (f ℓ) (E.entry q))
    (x := fun q => (E.lifts.ambientIndex q : ℂ)⁻¹ * E.tower.stable x (E.entry q)) ?_
  exact fun q => (PrimeDescent.stable E.tower (f := f) (x := x) h (E.entry q)).mul_left _

namespace LocalData
variable [Finite Γ] {π : UnramifiedQuotient F Γ} {π' : ∀ ℓ, UnramifiedQuotient (K ℓ) Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {A : InducedDiagram E}
  {L : E.LocalData A π e} {b : RegularParameter π ρ S}
  {R : ∀ ℓ, E.LocalData A (π' ℓ) e} {a : ∀ ℓ, RegularParameter (π' ℓ) ρ S}

theorem equation_of_prime_descent
    (ho : PrimeDescent (fun ℓ => (R ℓ).U.family.value (E.image (a ℓ)) ((R ℓ).character (a ℓ)))
      (L.U.family.value (E.image b) (L.character b)))
    (hi : ∀ i : E.Row, PrimeDescent
      (fun ℓ => ((R ℓ).Ui i).family.value ((A i).restrict.map (a ℓ)) (fun _ => 1))
      ((L.Ui i).family.value ((A i).restrict.map b) (fun _ => 1)))
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → (R ℓ).Equation (a ℓ)) : L.Equation b := by
  let f (ℓ : ℕ) (i : E.Row) := ((R ℓ).Ui i).family.value ((A i).restrict.map (a ℓ)) (fun _ => 1)
  let x (i : E.Row) := (L.Ui i).family.value ((A i).restrict.map b) (fun _ => 1)
  exact ho.unique (expansion_descent (E := E) (f := f) (x := x) hi) h

/-- Coset and rational class comparisons for the ordinary family and all
reachable rows, keeping the root induction and frame fixed. -/
structure PrimeExtensions (L : E.LocalData A π e) (b : RegularParameter π ρ S)
    (R : ∀ ℓ, E.LocalData A (π' ℓ) e) (a : ∀ ℓ, RegularParameter (π' ℓ) ρ S) where
  m : ℕ
  positive : 0 < m
  residue : ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
    LocalField.residueCardinality (K ℓ) = LocalField.residueCardinality F ^ PrimeDescent.degree m ℓ
  ordinary : LieSumData.PrimeFamily (D := L.U.family.data (E.image b))
    (A := fun ℓ => (R ℓ).U.family.data (E.image (a ℓ))) m
    (L.U.family.measures (E.image b)) (L.character b)
    (fun ℓ => (R ℓ).U.family.measures (E.image (a ℓ))) (fun ℓ => (R ℓ).character (a ℓ))
  induced (i : E.Row) : LieSumData.PrimeFamily (D := (L.Ui i).family.data ((A i).restrict.map b))
    (A := fun ℓ => ((R ℓ).Ui i).family.data ((A i).restrict.map (a ℓ))) m
    ((L.Ui i).family.measures ((A i).restrict.map b)) (fun _ => 1)
    (fun ℓ => ((R ℓ).Ui i).family.measures ((A i).restrict.map (a ℓ))) (fun _ _ => 1)

/-- An arbitrary fixed lower bound for the residue size suffices on the
extension side. -/
theorem PrimeExtensions.equation (P : L.PrimeExtensions b R a) (N : ℕ)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → N < LocalField.residueCardinality (K ℓ) →
      (R ℓ).Equation (a ℓ)) : L.Equation b := by
  refine equation_of_prime_descent (R := R) (a := a) (P.ordinary.descent P.residue)
    (fun i => (P.induced i).descent P.residue) ?_
  filter_upwards [P.residue, h,
    PrimeDescent.degree_large P.positive (LocalField.residueCardinality_gt_one F) N]
    with ℓ hq he hn hp
  exact he hp (by rwa [hq hp])

end LocalData
end RootInduction
end Langlands.Endoscopy.Weighted
