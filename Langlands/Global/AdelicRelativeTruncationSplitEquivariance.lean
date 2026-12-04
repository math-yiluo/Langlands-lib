import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.Global.AdelicConstantTermSplitComponent

/-! # Relative truncation of forms with a central exponent

Let `R ⊆ Q` be standard parabolic subgroups, `φ` a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` and `a` a positive point of the split component `A_Q` on which `φ` is an
eigenfunction for left translation: `φ(a g) = c φ(g)`. Then the relative truncation `Λ^{T,R} φ`
has the same property: `Λ^{T,R} φ(a g) = c Λ^{T,R} φ(g)`
(`ArthurTruncation.relativeTruncation_splitComponent_mul_of_eigen`).

This is used for the factorization of Lapid's integral `I_Q` through the Levi integral (Lapid
2011, §7, p.324), where `φ` has a central exponent along `A_Q`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- **Relative truncation of an eigenfunction of a point of the split component.** Let `R ⊆ Q`
be standard parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ` a continuous function on
`U_Q(𝔸) M_Q(F) \ G(𝔸)`, and `a` a point of the positive split component `A_Q` such that
`φ(a g) = c φ(g)` for all `g`. Then `Λ^{T,R} φ(a y) = c Λ^{T,R} φ(y)` for all `y`.

Proof: `a` is the image of a point of `A_R`, so in each term of `Λ^{T,R} φ(a y)` the point `a`
moves to the left of the rational point (`relativeTruncation_term_splitComponent`); the constant
terms of `φ` along `S ⊆ R` are eigenfunctions of `a` for the same scalar, because the constant
term commutes with translation by `a`
(`StandardParabolicFamily.constantTerm_unnormalizedAction_of_radicalInvariant`). -/
theorem relativeTruncation_splitComponent_mul_of_eigen [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    {φ : Points → ℂ} (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SQ))
      ((𝓕).iU ((𝓕).finsetIndex SQ)) ((𝓕).l ((𝓕).finsetIndex SQ))) φ)
    (a : (𝓕).positiveSplitComponent ((𝓕).finsetIndex SQ)) {c : ℂ}
    (hφ : ∀ g : Points, φ (map F ((𝓕).P ((𝓕).finsetIndex SQ)) G ((𝓕).p ((𝓕).finsetIndex SQ))
      a.val * g) = c * φ g) (y : Points) :
    relativeTruncation hG hi D hK hρ SR Tp φ
        (map F ((𝓕).P ((𝓕).finsetIndex SQ)) G ((𝓕).p ((𝓕).finsetIndex SQ)) a.val * y) =
      c * relativeTruncation hG hi D hK hρ SR Tp φ y := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hle (A B : Finset Roots) (h : A ⊆ B) : (𝓕).finsetIndex A ≤ (𝓕).finsetIndex B := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  -- the point `a`, lifted to the split component of `R`
  obtain ⟨b, hb⟩ := (𝓕).exists_positiveSplitComponent_lift (hle SR SQ hRQ) a
  have hbG : map F ((𝓕).P ((𝓕).finsetIndex SR)) G ((𝓕).p ((𝓕).finsetIndex SR)) b.val =
      map F ((𝓕).P ((𝓕).finsetIndex SQ)) G ((𝓕).p ((𝓕).finsetIndex SQ)) a.val := by
    rw [← hb, ← map_comp_apply_of_hom, (𝓕).nestedParabolicHom_comp]
  -- `φ` is invariant under the adelic radical of `Q`
  have hrad : (𝓕).IsRadicalInvariant ((𝓕).finsetIndex SQ) φ := by
    intro u g
    apply hinv
    apply Subgroup.mem_sup_left
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp u.2
    exact ⟨v, by simpa [AdelicGroupPoints.map_apply] using hv⟩
  -- the constant terms are eigenfunctions
  have hCT : ∀ S : Finset Roots, S ⊆ SR → ∀ w : Points,
      (𝓕).constantTerm ((𝓕).finsetIndex S) φ
        (map F ((𝓕).P ((𝓕).finsetIndex SQ)) G ((𝓕).p ((𝓕).finsetIndex SQ)) a.val * w) =
      c * (𝓕).constantTerm ((𝓕).finsetIndex S) φ w := by
    intro S hS w
    have h := congrFun ((𝓕).constantTerm_unnormalizedAction_of_radicalInvariant
      (hle S SQ (hS.trans hRQ)) a hrad) w
    have hact : (𝓕).unnormalizedAction ((𝓕).finsetIndex SQ) a φ = c • φ := by
      funext g
      exact hφ g
    rw [hact, (𝓕).constantTerm_const_smul] at h
    exact h.symm
  unfold relativeTruncation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ SR := Finset.mem_powerset.mp hS
  have hSS : S ⊆ simpleFinset ν hG hi := hS'.trans hSR
  rw [mul_left_comm]
  congr 1
  refine (tsum_congr fun q => ?_).trans tsum_mul_left
  rw [← hbG, relativeTruncation_term_splitComponent hG hi hν D hK hρ hS' hRQ hSQ Tp hc hinv _
    (Quotient.out q).2 b y, hbG, hCT S hS', constantTerm_eq_familyConstantTerm hG hi hν hSS,
    mul_assoc]

end Langlands.Global.ArthurTruncation
