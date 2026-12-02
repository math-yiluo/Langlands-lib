import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent
import Langlands.Cohomology.Profinite.CrossedHomomorphisms

/-! # Fixed classes of the minimal congruent filtration come from the base field

For a torus `T` over a nonarchimedean local field `F` with maximal unramified extension `K`,
write `T(K)_r` for the minimal congruent filtration of `T_K`. If `H¹(Gal(K/F), T(K)_s) = 0`,
every element `g ∈ T(K)_r` whose class in `T(K)_r / T(K)_s` is fixed by `Gal(K/F)` becomes
rational after multiplication by an element of `T(K)_s`. This is the point half of the descent
step at the end of the proof of KP Theorem 13.5.1 (printed p. 476).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.ProfiniteCohomology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

section Generic

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommGroup M]
  {A B : Subgroup M} (act : Γ → M →* M)
  (αA : Γ →* Monoid.End A) (αB : Γ →* Monoid.End B)

/-- **Fixed classes have fixed representatives.** Let `Γ` act on a commutative group `M` by
`act`, and let `A`, `B` be subgroups of `M` on which this action restricts to `αA` and `αB`,
smooth as discrete modules. If `H¹(Γ, B) = 0` and `g ∈ A` satisfies `g⁻¹ · σ(g) ∈ B` for all
`σ`, then `g · h` is fixed by `Γ` for some `h ∈ B`. -/
theorem exists_mem_mul_fixed_of_subsingleton_cohomology
    (hαA : ∀ σ x, ((αA σ x : A) : M) = act σ x) (hαB : ∀ σ x, ((αB σ x : B) : M) = act σ x)
    [IsSmoothRep (Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αA))]
    [IsSmoothRep (Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αB))]
    [Subsingleton (cohomology (Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αB)) 1)]
    (g : M) (hg : g ∈ A) (hfix : ∀ σ, g⁻¹ * act σ g ∈ B) :
    ∃ h ∈ B, ∀ σ, act σ (g * h) = g * h := by
  classical
  let RA := Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αA)
  let RB := Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αB)
  -- The composition law of `act` on `A`.
  have hcomp : ∀ σ τ (x : M), x ∈ A → act (σ * τ) x = act σ (act τ x) := by
    intro σ τ x hx
    have h1 := hαA (σ * τ) ⟨x, hx⟩
    rw [map_mul, Monoid.End.coe_mul, Function.comp_apply, hαA σ, hαA τ] at h1
    exact h1.symm
  -- The crossed homomorphism `σ ↦ g⁻¹ σ(g)` with values in `B`.
  let f : Γ → Additive B := fun σ => Additive.ofMul ⟨g⁻¹ * act σ g, hfix σ⟩
  have hmul : ∀ σ τ, f (σ * τ) = f σ + Additive.ofMul (αB σ (f τ).toMul) := by
    intro σ τ
    apply Additive.toMul.injective
    apply Subtype.ext
    change g⁻¹ * act (σ * τ) g = (g⁻¹ * act σ g) * ((αB σ ⟨g⁻¹ * act τ g, hfix τ⟩ : B) : M)
    rw [hαB, hcomp σ τ g hg, map_mul, map_inv]
    group
  -- Local constancy through the orbit map of `g` in the smooth module `A`.
  have hlcA : IsLocallyConstant fun σ : Γ => (Additive.ofMul (αA σ ⟨g, hg⟩) : Additive A) :=
    isLocallyConstant_apply RA (Additive.ofMul (⟨g, hg⟩ : A))
  let Φ : Additive A → Additive B := fun x =>
    if h : g⁻¹ * ((x.toMul : A) : M) ∈ B then Additive.ofMul ⟨_, h⟩ else 0
  have hfΦ : f = fun σ => Φ (Additive.ofMul (αA σ ⟨g, hg⟩)) := by
    funext σ
    have hmem : g⁻¹ * (((Additive.ofMul (αA σ ⟨g, hg⟩)).toMul : A) : M) ∈ B := by
      rw [toMul_ofMul, hαA]
      exact hfix σ
    simp only [Φ, hmem, ↓reduceDIte]
    apply Additive.toMul.injective
    apply Subtype.ext
    change g⁻¹ * act σ g = g⁻¹ * ((αA σ ⟨g, hg⟩ : A) : M)
    rw [hαA]
  have hlc : IsLocallyConstant f := by
    rw [hfΦ]
    exact hlcA.comp Φ
  have key : ∃ a : Additive B, ∀ σ, f σ = Additive.ofMul (αB σ a.toMul) - a :=
    exists_eq_sub_of_crossedHom RB f hlc hmul
  obtain ⟨a, ha⟩ := key
  refine ⟨((a.toMul : B) : M)⁻¹, B.inv_mem (a.toMul : B).property, fun σ => ?_⟩
  have e : g⁻¹ * act σ g = act σ ((a.toMul : B) : M) / ((a.toMul : B) : M) := by
    have e0 := congrArg (fun x : Additive B => ((x.toMul : B) : M)) (ha σ)
    change g⁻¹ * act σ g = ((αB σ a.toMul : B) : M) / ((a.toMul : B) : M) at e0
    rw [e0, hαB]
  -- `e : g⁻¹ σ(g) = σ(a) / a`, so `σ (g a⁻¹) = g a⁻¹`.
  have e' : act σ g = g * (act σ ((a.toMul : B) : M) / ((a.toMul : B) : M)) := by
    rw [← e]
    group
  rw [map_mul, map_inv, e', div_eq_mul_inv, mul_comm (act σ ((a.toMul : B) : M)), mul_assoc g,
    mul_inv_cancel_right]

end Generic

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  [IsAffine (torusUnramifiedBaseChange F T).X.left] (hT : IsTorus T.toGrp)

/-- The action of `σ ∈ Gal(K/F)` on the rational points of `T_K`, as an endomorphism of the
group of rational points of `T_K`. -/
def torusUnramifiedConjugate (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
    rationalPoints (torusUnramifiedBaseChange F T).toGrp →*
      rationalPoints (torusUnramifiedBaseChange F T).toGrp :=
  (rationalConjugate F (inertiaFixedField F) T.toGrp σ).toMonoidHom

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
theorem torusUnramifiedConjugate_apply (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (x : rationalPoints (torusUnramifiedBaseChange F T).toGrp) :
    torusUnramifiedConjugate F T σ x = rationalConjugate F (inertiaFixedField F) T.toGrp σ x :=
  rfl

/-- Extension of scalars from `T(F)` to `T(K)`, with values in the rational points of `T_K`. -/
def torusUnramifiedExtend :
    rationalPoints T.toGrp →* rationalPoints (torusUnramifiedBaseChange F T).toGrp :=
  rationalExtend F (inertiaFixedField F) T.toGrp

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
theorem torusUnramifiedExtend_apply (x : rationalPoints T.toGrp) :
    torusUnramifiedExtend F T x = rationalExtend F (inertiaFixedField F) T.toGrp x :=
  rfl

/-- **Rational representatives of fixed classes.** Assume the cohomology statement for
the minimal congruent filtration (corrected KP Corollary B.10.14). Let `0 < s`, and let
`g ∈ T(K)_r` with `g⁻¹ · σ(g) ∈ T(K)_s` for every `σ ∈ Gal(K/F)`. Then `g · h` is the
extension of a rational point of `T` for some `h ∈ T(K)_s`. -/
theorem exists_mem_minimalCongruentPoints_mul_mem_range
    (hcoh : MinimalCongruentCohomologyStatement.{u}) {r s : ℝ≥0} (hs : 0 < s)
    (g : rationalPoints (torusUnramifiedBaseChange F T).toGrp)
    (hg : g ∈ minimalCongruentPoints F (torusUnramifiedBaseChange F T) (IsTorus.baseChange hT) r)
    (hfix : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      g⁻¹ * torusUnramifiedConjugate F T σ g ∈
        minimalCongruentPoints F (torusUnramifiedBaseChange F T) (IsTorus.baseChange hT) s) :
    ∃ h ∈ minimalCongruentPoints F (torusUnramifiedBaseChange F T) (IsTorus.baseChange hT) s,
      g * h ∈ (torusUnramifiedExtend F T).range := by
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  obtain ⟨hst, hsub⟩ := hcoh F T hT s (Or.inl hs)
  have hrt := minimalCongruentGaloisStable F T hT r
  let αA := minimalCongruentGaloisAction F T hT r hrt
  let αB := minimalCongruentGaloisAction F T hT s hst
  have : IsSmoothRep (Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αA)) :=
    minimalCongruentGaloisModule_isSmooth F T hT r hrt
  have : IsSmoothRep (Rep.of (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αB)) :=
    minimalCongruentGaloisModule_isSmooth F T hT s hst
  have : Subsingleton (cohomology (Rep.of
      (Langlands.GaloisCohomology.intRepOfMonoidEnd.{u} αB)) 1) := hsub 1 one_pos
  obtain ⟨h, hh, hfixed⟩ := exists_mem_mul_fixed_of_subsingleton_cohomology
    (torusUnramifiedConjugate F T) αA αB (fun _ _ => rfl) (fun _ _ => rfl) g hg hfix
  obtain ⟨g₀, hg₀⟩ := exists_rationalExtend_eq_of_fixed_of_isGalois F (inertiaFixedField F)
    (G := T.toGrp) (g := g * h) fun σ => hfixed σ
  exact ⟨h, hh, g₀, hg₀⟩

end Local

end Langlands.Geometry.Building
