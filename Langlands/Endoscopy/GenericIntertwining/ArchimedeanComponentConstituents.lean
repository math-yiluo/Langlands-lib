import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentExponent

/-! Reflection on the split exponents of the inducing constituents. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {c : Component H G}
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  {P : ParabolicPair S}

theorem SplitAction.unique {σ : HilbertRepresentation.{v,d} P.leviSubgroup}
    {ξ η : P.ComplexDual} (hξ : SplitAction σ ξ) (hη : SplitAction σ η)
    (hn : Nontrivial σ.Space) : ξ = η := by
  obtain ⟨v,hv⟩ := exists_ne (0 : σ.Space)
  apply LinearMap.ext
  intro X
  have he : (fun t : ℝ => Complex.exp (t • ξ X)) = fun t : ℝ => Complex.exp (t • η X) := by
    funext t
    have he' := smul_left_injective ℂ hv ((hξ (t • X) v).symm.trans (hη (t • X) v))
    rw [map_smul, map_smul] at he'
    exact he'
  have hd (a : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp
  exact (hd (ξ X)).unique (he.symm ▸ hd (η X))

/-- Irreducible tempered coefficient and exponent ready for smooth induction. -/
structure InducingDatum [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
    (σ : HilbertRepresentation.{v,d} P.leviSubgroup) (ξ : P.ComplexDual)
    (μ : Measure P.zeroLevi.zeroGroup) : Prop where
  scalar : SplitAction σ ξ
  imaginary : ∀ X, (ξ X).re = 0
  unitary : (onZero σ).IsUnitary
  irreducible : (onZero σ).IsIrreducible
  tempered : IsTempered P.zeroLevi (onZero σ) μ

namespace Realized
variable (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (π : HilbertRepresentation.{w,d} (r.fullLevi P hp))
local notation "C" => leviCharts r P hp
local notation "e" => selfOuter r P hp
local notation "D" => HilbertRepresentation.action π (Component.ε (leviCharts r P hp))

theorem reflect_split (X : P.splitPart) :
    (C).τ (P.splitPartExp X) = P.splitPartExp ((e).split X) := by
  apply Subtype.ext
  have he := (e).conjA X
  rw [P.coverA_id, P.coverA_id] at he
  exact he.symm

theorem reflect_scalar {ξ : P.ComplexDual} {x : π.Space}
    (hx : ∀ X, ((C).onSubgroup π).action (P.splitPartExp X) x = Complex.exp (ξ X) • x)
    (X : P.splitPart) : ((C).onSubgroup π).action (P.splitPartExp X) ((D) x) =
      Complex.exp ((e).parameter ξ X) • (D) x := by
  change (π.action ((C).inc (P.splitPartExp X)) * π.action (C).ε) x = _
  rw [← map_mul, (C).mul_ε, r.reflect_split P hp, map_mul]
  change (D) (((C).onSubgroup π).action (P.splitPartExp ((e).split X)) x) = _
  rw [hx, map_smul]; rfl

theorem fixed_exponent {ξ : P.ComplexDual} (hξ : SplitAction ((C).onSubgroup π) ξ)
    (hn : Nontrivial π.Space) : (e).parameter ξ = ξ := by
  refine SplitAction.unique ?_ hξ hn
  intro X v
  have he : (D) ((D) v) = v := by
    change (π.action (C).ε * π.action (C).ε) v = _
    rw [← map_mul, (C).square,map_one]; rfl
  have h := r.reflect_scalar P hp π (ξ := ξ) (x := (D) v) (fun Y => hξ Y _) X
  rwa [he] at h

theorem paired_exponent {V W : Submodule ℂ π.Space} (hV : (C).Constituent π V)
    (hW : (C).Constituent π W) (hex : V.map (D).toLinearMap = W)
    {ξ : P.ComplexDual} (hξ : SplitAction ((C).part π hV) ξ) :
    SplitAction ((C).part π hW) ((e).parameter ξ) := by
  intro X w
  have hw : W.subtype w ∈ V.map (D).toLinearMap := by rw [hex]; exact w.property
  obtain ⟨x,hx,he⟩ := hw
  have hs (Y) : ((C).onSubgroup π).action (P.splitPartExp Y) x = Complex.exp (ξ Y) • x :=
    congrArg V.subtype (hξ Y ⟨x,hx⟩)
  apply W.subtype_injective
  change ((C).onSubgroup π).action (P.splitPartExp X) (W.subtype w) =
    Complex.exp ((e).parameter ξ X) • W.subtype w
  rw [← he]
  exact r.reflect_scalar P hp π hs X

variable [MeasurableSpace P.leviGroup.zeroGroup] [BorelSpace P.leviGroup.zeroGroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace (r.fullLevi P hp)] [BorelSpace (r.fullLevi P hp)]
  {μ : Measure P.leviGroup.zeroGroup}

/-- The one-constituent case has fixed exponent. In the two-constituent case
reflection exchanges the summands and pulls one exponent back to the other. -/
theorem inducing_cases (h : (C).Tempered π P.leviGroup μ
    (R.maximalCompact.subgroupOf (r.fullLevi P hp))) (hi : π.IsIrreducible) :
    (∃ ξ, InducingDatum ((C).onSubgroup π) ξ (μ.map (zeroEquiv P)) ∧ (e).parameter ξ = ξ) ∨
    ∃ (V : Submodule ℂ π.Space) (hV : (C).Constituent π V) (hW : (C).Constituent π Vᗮ)
      (ξ : P.ComplexDual), V.map (D).toLinearMap = Vᗮ ∧ Vᗮ.map (D).toLinearMap = V ∧
      InducingDatum ((C).part π hV) ξ (μ.map (zeroEquiv P)) ∧
      InducingDatum ((C).part π hW) ((e).parameter ξ) (μ.map (zeroEquiv P)) := by
  rcases h.cases hi r.compact (r.levi_compact P hp) with hirr | ⟨V,hV,hW,h₁,h₂,iV,tV,iW,tW⟩
  · have hu : ((C).onSubgroup π).IsUnitary := fun g => h.1 ((C).inc g)
    obtain ⟨ξ,hξ,hre⟩ := exists_splitAction _ hu hirr.1
    exact Or.inl ⟨ξ,⟨hξ,hre,fun m => hu ⟨m,m.property.1⟩,hξ.irreducible hirr.1,
      tempered_onZero hirr.2⟩,r.fixed_exponent P hp π hξ hi.1⟩
  · have hu : ((C).part π hV).IsUnitary := fun g x y => h.1 ((C).inc g) (V.subtype x) (V.subtype y)
    have hw : ((C).part π hW).IsUnitary := fun g x y => h.1 ((C).inc g) (Vᗮ.subtype x) (Vᗮ.subtype y)
    obtain ⟨ξ,hξ,hre⟩ := exists_splitAction _ hu iV
    have hη := r.paired_exponent P hp π hV hW h₁ hξ
    exact Or.inr ⟨V,hV,hW,ξ,h₁,h₂,
      ⟨hξ,hre,fun m => hu ⟨m,m.property.1⟩,hξ.irreducible iV,tempered_onZero tV⟩,
      ⟨hη,fun X => hre ((e).split X),fun m => hw ⟨m,m.property.1⟩,
        hη.irreducible iW,tempered_onZero tW⟩⟩

end Realized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
