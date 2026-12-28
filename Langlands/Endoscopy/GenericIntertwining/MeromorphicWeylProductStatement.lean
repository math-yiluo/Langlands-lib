import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Meromorphic continuation of the product of normalized Weyl operators

Passage from the product of regular values in AGIKMS v3, §1.7, Proposition 1.7.2,
to the corresponding meromorphic identity, using the compact picture.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- For meromorphic same-Levi families, meromorphic inverse normalizers and
analytic Weyl scalars, the product
identity at the chosen regular imaginary values extends to the quotient operators
on a dense open set of complex parameters. The exceptional divisor `e` allows the
imaginary-axis calculation itself to omit a proper analytic zero set. -/
def MeromorphicWeylProductStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ι : Type w} [Fintype ι]
    {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {x : Lift D F}
    (p : LiftProduct a b x) (K : Subgroup G)
    (S : Set (LeviParabolic D.M)) (T : Set (LeviParabolic E.M))
    (σ : (ι → ℂ) → Representation ℂ D.M V)
    (J : ∀ s, SameLeviFamily D.M (σ s)) (J' : ∀ s, SameLeviFamily E.M (a.act (σ s)))
    (r : (ι → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (r' : (ι → ℂ) → LeviParabolic E.M → LeviParabolic E.M → ℂ)
    (κ₁ κ₂ κ e : (ι → ℂ) → ℂ),
    D.toLevi ∈ S → a.pullback ∈ S → x.pullback ∈ S → E.toLevi ∈ T → b.pullback ∈ T →
    a.rep ∈ K → b.rep ∈ K → x.rep ∈ K →
    D.toLevi.HasFlatExtensions K σ → E.toLevi.HasFlatExtensions K (fun s => a.act (σ s)) →
    (∀ g : G, ∃ y ∈ E.P, ∃ k ∈ K, g = y * k) →
    (∀ g : G, ∃ y ∈ F.P, ∃ k ∈ K, g = y * k) →
    AnalyticOnNhd ℂ κ₁ Set.univ → AnalyticOnNhd ℂ κ₂ Set.univ → AnalyticOnNhd ℂ κ Set.univ →
    AnalyticOnNhd ℂ e Set.univ → (∃ s, e s ≠ 0) →
    let τ := fun s => a.act (σ s)
    let R : ∀ s, SameLeviFamily D.M (σ s) := fun s Q Q' => (r s Q Q')⁻¹ • J s Q Q'
    let R' : ∀ s, SameLeviFamily E.M (τ s) := fun s Q Q' => (r' s Q Q')⁻¹ • J' s Q Q'
    let product := fun s (A : SameLeviFamily D.M (σ s)) (B : SameLeviFamily E.M (τ s)) =>
      x.normalizedOperator (σ s) A (κ s) = (F.map (p.cast (σ s))).comp
        ((b.normalizedOperator (τ s) B (κ₂ s)).comp (a.normalizedOperator (σ s) A (κ₁ s)))
    let clears := fun c : (ι → ℂ) → ℂ =>
      ∃ d n : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ s, d s ≠ 0) ∧
        AnalyticOnNhd ℂ n Set.univ ∧ ∀ s, d s ≠ 0 → d s * c s = n s
    SameLeviFamily.MeromorphicOn K S σ J → SameLeviFamily.MeromorphicOn K T τ J' →
    clears (fun s => (r s D.toLevi a.pullback)⁻¹) →
    clears (fun s => (r' s E.toLevi b.pullback)⁻¹) →
    clears (fun s => (r s D.toLevi x.pullback)⁻¹) →
    (∀ s, (∀ i, (s i).re = 0) → e s ≠ 0 →
      (∃ A, SameLeviFamily.IsNormalizedValue K S σ J r s A) ∧
      (∃ B, SameLeviFamily.IsNormalizedValue K T τ J' r' s B) ∧
      product s (SameLeviFamily.normalizedValue K S σ J r s)
        (SameLeviFamily.normalizedValue K T τ J' r' s)) →
    ∃ O : Set (ι → ℂ), IsOpen O ∧ Dense O ∧ ∀ s ∈ O, product s (R s) (R' s)

end Langlands.Endoscopy.GenericIntertwining
