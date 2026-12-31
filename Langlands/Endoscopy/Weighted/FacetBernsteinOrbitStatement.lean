import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Representation.Hecke.NormalizedIndicator

/-! # A criterion for a level Hecke action to realize the Bernstein quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard MeasureTheory Shimura Shimura.LevelHecke

universe i x y r w u

/-- The spanning, parabolic cell and dominant translation properties give a realization
of the quotient as the whole induced space at the specified level. -/
def BernsteinOrbitStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]
    {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Finite (t.Spherical v₀)] (dg : Measure G) [dg.IsHaarMeasure]
    (K : CompactOpenLevel G) (P U : Subgroup G)
    (Lifts : t.iwahoriWeyl v₀ → G → Prop)
    (φ : t.Hecke v₀ c₀ (t.Heights e T) →ₐ[t.Heights e T] LevelHeckeAlgebra (t.Heights e T) K.subgroup)
    (_hφ : ∀ n g, Lifts n g → φ (t.heckeBasis v₀ c₀ _ n) = doubleCoset K g)
    (χ : G → t.Heights e T) (_hχ : (∀ g, ∀ z ∈ K.subgroup, χ (g * z) = χ g) ∧
      ∀ p ∈ P, ∀ g, χ (p * g) = χ p * χ g) (_hχU : ∀ u ∈ U, χ u = 1)
    (_hk : K.subgroup ≤ U) (_hp : P ⊓ U ≤ K.subgroup)
    (g₀ : t.Spherical v₀ → G) (_hg₁ : g₀ ⟨1, rfl⟩ = 1)
    (_hg : ∀ w, Lifts w.val (g₀ w)) (_hgU : ∀ w, g₀ w ∈ U)
    (_hinj : ∀ i j, g₀ j ∈ DoubleCoset.doubleCoset (g₀ i) K.subgroup K.subgroup → i = j)
    (_hcov : ∀ x, ∃ p ∈ P, ∃ j, ∃ z ∈ K.subgroup, x = p * (g₀ j)⁻¹ * z)
    (_htrans : ∀ (l : ToralPoint D ℚ) (n : t.iwahoriWeyl v₀),
      t.IsTranslation n l → Dominant R v₀ c₀ l → ∃ a, Lifts n a ∧ a ∈ P ∧
        χ a = AddMonoidAlgebra.single (t.flatHeight e T l) 1 ∧
        ∀ u ∈ U, (∃ p ∈ P, ∃ z ∈ K.subgroup, u * a = p * z) →
          u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup)
    (_hspan : ∀ h : t.Hecke v₀ c₀ (t.Heights e T),
      Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h ∈
        Submodule.span (t.Heights e T) (Set.range fun w : t.Spherical v₀ =>
          Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) (t.heckeBasis v₀ c₀ _ w.val))),
    ∃ Ψ : t.Hecke v₀ c₀ (t.Heights e T) →ₗ[t.Heights e T] (G → t.Heights e T),
      (∀ h, Ψ h = 0 ↔ h ∈ t.bernsteinIdeal v₀ c₀ e T) ∧
      (∀ h g, ∀ z ∈ K.subgroup, Ψ h (g * z) = Ψ h g) ∧
      (∀ n g₁, Lifts n g₁ → ∀ h g (H : t.flat e T),
        (Ψ (t.heckeBasis v₀ c₀ _ n * h) g).coeff H =
          (dg.real (K.subgroup : Set G))⁻¹ *
            ∫ z in DoubleCoset.doubleCoset g₁ K.subgroup K.subgroup, (Ψ h (g * z)).coeff H ∂dg) ∧
      Ψ (t.sphericalSum v₀ c₀ e T) = χ ∧
      (∀ h, Ψ h 1 = t.bernsteinForm v₀ c₀ e T h) ∧
      (∀ h : t.Hecke v₀ c₀ (t.Heights e T), ∃! c : t.Spherical v₀ →₀ t.Heights e T,
        Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h =
          c.sum (fun n a => a • Submodule.Quotient.mk (t.heckeBasis v₀ c₀ _ n.1))) ∧
      Ψ 1 1 = 1 ∧ (∀ g, Ψ 1 g ≠ 0 → ∃ p ∈ P, ∃ z ∈ K.subgroup, g = p * z) ∧
      Set.range Ψ = {f | (∀ g, ∀ z ∈ K.subgroup, f (g * z) = f g) ∧
        ∀ p ∈ P, ∀ g, f (p * g) = χ p * f g}

end Langlands.Endoscopy.Weighted.Facet
