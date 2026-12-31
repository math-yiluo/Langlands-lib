import Langlands.Endoscopy.Rigid.TorusPointFactorization
import Langlands.Endoscopy.TransferFactor.Invariant

/-! # Connected families of multipliers for local duality -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Rigid Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- A continuous family of fixed characters starting at one is neutral in the component group. -/
theorem neutral {Γ M : Type*} [Group Γ] [AddCommGroup M] (ρ : Representation ℤ Γ M)
    (χ : X → Multiplicative M →* ℂˣ) (h : ∀ x, χ x ∈ fixedDual ρ)
    (hc : ∀ m, Continuous fun x => χ x (ofAdd m)) (x₀ x : X) (h₀ : χ x₀ = 1) :
    component ρ ⟨χ x, h x⟩ = 1 := by
  let f : X → fixedDual ρ := fun z => ⟨χ z, h z⟩
  have hf : Continuous f := (continuous_induced_rng (f := coordinates ρ)).mpr (continuous_pi hc)
  have he : f x₀ = 1 := Subtype.ext h₀
  apply (QuotientGroup.eq_one_iff (N := Subgroup.connectedComponentOfOne (fixedDual ρ)) (f x)).mpr
  exact (isPreconnected_range hf).subset_connectedComponent ⟨x₀, he⟩ ⟨x, rfl⟩

private theorem eq_of_pow (f g : X → ℂˣ) (hf : Continuous f) (hg : Continuous g)
    (n : ℕ) (hn : 0 < n) (hp : ∀ x, f x ^ n = g x ^ n) (x₀ x : X) (he : f x₀ = g x₀) :
    f x = g x := by
  let : NeZero n := ⟨hn.ne'⟩
  have hfin : (Set.range (fun z => f z / g z)).Finite := by
    refine (show (rootsOfUnity n ℂ : Set ℂˣ).Finite from inferInstanceAs (Finite (rootsOfUnity n ℂ))).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, mem_rootsOfUnity, div_pow, hp, div_self']
  have hsub := (isPreconnected_range (hf.div' hg)).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  exact div_eq_one.mp (hsub ⟨x, rfl⟩ ⟨x₀, div_eq_one.mpr he⟩)

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

omit [IsSepClosure F K] in
theorem sc_fixed (a : AlgebraicFundamentalGroup.Choice F G)
    (t : Multiplicative (a.lattice K) →* ℂˣ) (ht : t ∈ fixedDual (torusAction F K a.torus)) :
    scRestriction F K a t ∈ fixedDual (torusAction F K a.scTorus) := by
  intro σ y
  change t (ofAdd (latticeMap a.scToTorus (torusAction F K a.scTorus σ y))) = _
  rw [← torusAction_latticeMap]
  exact ht σ _

/-- A continuous family on the quotient, fixed on both restrictions and
starting at one, is fixed everywhere. -/
theorem quotient_fixed [CharZero F] {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp) (hU : IsTorus U.toGrp)
    (l : T ⟶ U) (r : T' ⟶ U)
    (honto : ∀ u : affinePoints U.toGrp (CommAlgCat.of F K), ∃ a b,
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom l) (CommAlgCat.of F K) a *
        affinePointsTarget T'.toGrp (CommGroupScheme.groupHom r) (CommAlgCat.of F K) b = u)
    (χ : X → Multiplicative (Ylat F K U) →* ℂˣ)
    (hc : ∀ m, Continuous fun x => χ x (ofAdd m)) (x₀ : X) (h₀ : χ x₀ = 1)
    (hl : ∀ x, (χ x).comp (latticeMap l).toAddMonoidHom.toMultiplicative ∈
      fixedDual (torusAction F K T))
    (hr : ∀ x, (χ x).comp (latticeMap r).toAddMonoidHom.toMultiplicative ∈
      fixedDual (torusAction F K T')) : ∀ x, χ x ∈ fixedDual (torusAction F K U) := by
  obtain ⟨n, hn, s₁, s₂, hP⟩ := exists_section_nsmul_of_onto hT hT' hU l r honto
  intro x σ m
  refine eq_of_pow _ _ (hc _) (hc _) n hn (fun z => ?_) x₀ x (by rw [h₀]; rfl)
  rw [← map_pow (χ z), ← map_pow (χ z), ← ofAdd_nsmul, ← ofAdd_nsmul, ← map_nsmul, ← natCast_zsmul,
    ← hP, map_add, torusAction_latticeMap, torusAction_latticeMap, ofAdd_add, ofAdd_add,
    map_mul (χ z), map_mul (χ z)]
  exact congrArg₂ (· * ·) (hl z σ (s₁ m)) (hr z σ (s₂ m))

end Langlands.Endoscopy.TransferFactor.Weil.LS
