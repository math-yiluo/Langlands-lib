import Langlands.BaseChange.HoweFactorizationCompositumArithmetic

/-! # The coefficient involution in a Howe factorization compositum -/

noncomputable section

namespace Langlands.BaseChange

open ClassFieldTheory.Local IntermediateField Weil.Local

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

/-- In odd compositum degree the coefficient involution moves an element of
the intersection. In even degree it lifts to an involution, and the residue
degree over the coefficient field is odd. -/
def HoweFactorizationCompositumInvolutionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (E D : IntermediateField F.Carrier K.Carrier)
    [IsGalois F.Carrier E],
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    ∀ σ : Gal(E/F.Carrier), orderOf σ = 2 →
      let r' := Module.finrank D ↥(E ⊔ D)
      let f' := extensionResidueDegree (intermediatePadicField F K E)
        (intermediatePadicField F K (E ⊔ D))
        ((inclusion (le_sup_left : E ≤ E ⊔ D)).restrictScalars (Padic p))
      (Odd r' → ∃ x : E, (x : K.Carrier) ∈ D ∧ σ x ≠ x) ∧
        (Even r' → Odd f' ∧
          ∃ τ : Gal(↥(E ⊔ D)/D), howeCompositumRestriction E D τ = σ ∧ orderOf τ = 2)

/-- Proof of `HoweFactorizationCompositumInvolutionStatement`. -/
theorem howeFactorizationCompositumInvolution :
    HoweFactorizationCompositumInvolutionStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ he σ hσ r' f'
  obtain ⟨χ, -, -⟩ := ArithmeticCoordinate.coordinate_exists F (intermediatePadicField F K E) he
  let : IsCyclic Gal(E/F.Carrier) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨cyclicCoordinateGenerator χ, eq_top_iff.mpr fun g _ => cyclicCoordinateGenerator_generates χ g⟩
  let : IsGalois D ↥(E ⊔ D) := howeCompositum_isGalois E D
  let R := howeCompositumRestriction E D
  obtain ⟨hinj, hfix⟩ := howeFactorizationCompositumRestriction F.Carrier K.Carrier E D
  have hcard : Nat.card R.range = r' :=
    (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm.trans
      (IsGalois.card_aut_eq_finrank D ↥(E ⊔ D))
  have hmem : σ ∈ R.range ↔ Even r' := by
    rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers,
      hσ, hcard, even_iff_two_dvd]
  constructor
  · intro hodd
    by_contra h
    apply (Nat.not_even_iff_odd.mpr hodd) ∘ hmem.mp
    refine (hfix σ).mpr fun x hx => ?_
    by_contra hne
    exact h ⟨x, hx, hne⟩
  · intro heven
    obtain ⟨τ, hτ⟩ := hmem.mpr heven
    refine ⟨?_, τ, hτ, ?_⟩
    · obtain ⟨hr, hf⟩ := howeFactorizationCompositumArithmetic p F K E D he
      change r' = _ at hr
      change f' = _ at hf
      have hcop : Nat.Coprime r' f' := by
        rw [hr, hf]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ Module.finrank_pos)
      exact Nat.coprime_two_left.mp (hcop.coprime_dvd_left heven.two_dvd)
    · rw [← orderOf_injective R hinj τ, hτ, hσ]

end Langlands.BaseChange
