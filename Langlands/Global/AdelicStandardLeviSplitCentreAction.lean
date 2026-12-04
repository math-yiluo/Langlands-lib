import Langlands.Global.AdelicTwistedPairingLeviSplitting
import Langlands.Global.AdelicRelativeTruncationSplitEquivariance

/-! # The split centre of a standard Levi subgroup acting on truncated forms

Let `Q` be the standard parabolic subgroup with `Δ_0^Q = SQ`, `M_Q` its Levi component and
`A_Q` the positive points of its split centre (`RestrictionSplitCentre.canonicalSubgroup`). For
`a ∈ A_Q`, read in `G(𝔸)`, the height is additive, `H_0(a g) = v + H_0(g)` with `v ∈ 𝔞_Q`, and the
relative truncations `Λ^{T,R}`, `R ⊆ Q`, preserve the eigenfunctions of left translation by `a`.
The module states these facts for the standard Levi and parabolic subgroups of a set `J` of
characters equal to the index set of `Q` in the canonical standard parabolic family, the form in
which the Levi integrals of Lapid 2011, §5.2 (p.320) and §7 (p.324), are written in the
Library. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions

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
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))

/-! ### In the canonical family -/

/-- A point of the split centre `A_Q` of `M_Q(𝔸)` is a positive point of the split component of
the canonical family. -/
theorem exists_positivePointMap_eq_of_mem_canonicalSubgroup [IsAffine G.X.left]
    (SQ : Finset Roots) {a : AdelicGroupPoints F M[SQ]}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ]) :
    ∃ b : intrinsicSubgroup F ((𝓕).A Q[SQ]),
      positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b = a := by
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
    ((𝓕).isCompatible Q[SQ]).splitComponent] at ha
  obtain ⟨x, hx, hxa⟩ := ha
  exact ⟨⟨x, hx⟩, hxa⟩

/-- **Heights of points of `A_Q`.** For `a ∈ A_Q` there is `v ∈ 𝔞_Q` with
`H_0(a g) = v + H_0(g)` for all `g ∈ G(𝔸)`. -/
theorem exists_height_canonical_mul_family [IsAffine G.X.left] {SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) {a : AdelicGroupPoints F M[SQ]}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ]) :
    ∃ v : V T, v ∈ rootAnnihilator T (SQ : Set Roots) ∧
      ∀ g : Points, height hi hK hρ (map F M[SQ] G ι[SQ] a * g) = v + height hi hK hρ g := by
  obtain ⟨b, rfl⟩ := exists_positivePointMap_eq_of_mem_canonicalSubgroup hG hi hν SQ ha
  obtain ⟨t, v, hv, hat, htv⟩ := (𝓕).exists_torus_of_positivePointMap Q[SQ] b
  have hv' : v ∈ rootAnnihilator T (SQ : Set Roots) := by
    have h : v ∈ rootAnnihilator T ((SQ : Set Roots) ∩ Δ) := hv
    rwa [Set.inter_eq_left.mpr fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)] at h
  have hat' : map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) =
      map F T.toGrp G i t := hat
  refine ⟨v, hv', fun g => ?_⟩
  rw [hat', height_torus_mul hi hK hρ t g, height_torus_eq hi hK hρ t htv]

/-- **Relative truncation and the split centre.** Let `R ⊆ Q` be standard parabolic subgroups,
`φ` a continuous function on `U_Q(𝔸) M_Q(F) \ G(𝔸)` and `a ∈ A_Q` with `φ(a g) = c φ(g)` for all
`g`. Then `Λ^{T,R} φ(a y) = c Λ^{T,R} φ(y)` for all `y`. -/
theorem relativeTruncation_canonical_mul_family [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) {φ : Points → ℂ}
    (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    {a : AdelicGroupPoints F M[SQ]}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ]) {c : ℂ}
    (hφ : ∀ g : Points, φ (map F M[SQ] G ι[SQ] a * g) = c * φ g) (y : Points) :
    relativeTruncation hG hi D hK hρ SR Tp φ (map F M[SQ] G ι[SQ] a * y) =
      c * relativeTruncation hG hi D hK hρ SR Tp φ y := by
  obtain ⟨b, rfl⟩ := exists_positivePointMap_eq_of_mem_canonicalSubgroup hG hi hν SQ ha
  have hmem : map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
      (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) ∈
        (𝓕).positiveSplitComponent Q[SQ] := by
    refine ⟨b.val, b.property, ?_⟩
    change map F ((𝓕).A Q[SQ]).toGrp ((𝓕).P Q[SQ]) ((𝓕).a Q[SQ] ≫ (𝓕).l Q[SQ]) b.val =
      map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
        (map F ((𝓕).A Q[SQ]).toGrp M[SQ] ((𝓕).a Q[SQ]) b.val)
    exact InducedInnerProductIntegrable.map_comp_apply _ _ _
  have hz : map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
      (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b)) =
      map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) :=
    (InducedInnerProductIntegrable.map_comp_apply _ _ _).symm
  have h := relativeTruncation_splitComponent_mul_of_eigen hG hi hν D hK hρ hRQ hSQ Tp hc hinv
    ⟨_, hmem⟩ (c := c) (fun g => by
      change φ (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
        (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b)) * g) = _
      rw [hz]
      exact hφ g) y
  change relativeTruncation hG hi D hK hρ SR Tp φ
    (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
      (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b)) * y) = _ at h
  rw [hz] at h
  exact h

/-! ### For the standard Levi subgroup of a set of characters -/

/-- **Heights of points of `A_Q`**, for the standard Levi subgroup of a set `J` of characters
equal to the index set of `Q` in the canonical family. -/
theorem exists_height_canonical_mul [IsAffine G.X.left] {SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (J : Set Roots) (hJ : J = (Q[SQ]).val)
    {a : AdelicGroupPoints F (Standard.leviScheme i ν J)}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J)) :
    ∃ v : V T, v ∈ rootAnnihilator T (SQ : Set Roots) ∧
      ∀ g : Points, height hi hK hρ (map F _ G (Standard.parabolicHom i ν J)
        (map F _ _ (Standard.leviToParabolic i ν J) a) * g) = v + height hi hK hρ g := by
  subst hJ
  obtain ⟨v, hv, h⟩ := exists_height_canonical_mul_family hG hi hν hK hρ hSQ ha
  refine ⟨v, hv, fun g => ?_⟩
  have hz : map F _ G (Standard.parabolicHom i ν (Q[SQ]).val)
      (map F _ _ (Standard.leviToParabolic i ν (Q[SQ]).val) a) = map F M[SQ] G ι[SQ] a :=
    (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ]) a).symm
  rw [hz]
  exact h g

/-- **Relative truncation and the split centre**, for the standard Levi subgroup of a set `J`
of characters equal to the index set of `Q` in the canonical family. -/
theorem relativeTruncation_canonical_mul [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) {φ : Points → ℂ}
    (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (J : Set Roots) (hJ : J = (Q[SQ]).val)
    {a : AdelicGroupPoints F (Standard.leviScheme i ν J)}
    (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J)) {c : ℂ}
    (hφ : ∀ g : Points, φ (map F _ G (Standard.parabolicHom i ν J)
      (map F _ _ (Standard.leviToParabolic i ν J) a) * g) = c * φ g) (y : Points) :
    relativeTruncation hG hi D hK hρ SR Tp φ (map F _ G (Standard.parabolicHom i ν J)
        (map F _ _ (Standard.leviToParabolic i ν J) a) * y) =
      c * relativeTruncation hG hi D hK hρ SR Tp φ y := by
  subst hJ
  have hz : map F _ G (Standard.parabolicHom i ν (Q[SQ]).val)
      (map F _ _ (Standard.leviToParabolic i ν (Q[SQ]).val) a) = map F M[SQ] G ι[SQ] a :=
    (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ]) a).symm
  rw [hz]
  exact relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRQ hSQ Tp hc hinv ha
    (fun g => by
      rw [← hz]
      exact hφ g) y

end Langlands.Global.ArthurTruncation
