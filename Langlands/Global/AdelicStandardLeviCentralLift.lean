import Langlands.Global.AdelicTruncationCentralCovariance
import Langlands.Global.AdelicStandardLeviSplitCentreAction
import Langlands.Global.AdelicTwistedPairingIntegrand

/-! # Central points in the split centre of a standard Levi subgroup

Let `Q = M_Q U_Q` be a standard parabolic subgroup. The split centre `A_G` of `G(𝔸)`
(`RestrictionSplitCentre.canonicalSubgroup F G`) is contained in the split centre `A_Q` of
`M_Q(𝔸)`, and the modulus character `δ_Q` is trivial on it. The module proves this in the form
needed for the factorization of Lapid's integral `I_Q` through the Levi integral (Lapid 2011, §7,
p.324): every `z ∈ A_G` is the image of some `a ∈ A_Q` with `a^{ρ_Q} = 1`
(`exists_canonical_lift_of_central`). It also records that the integrand of `I_Q` is left
invariant under `U_Q(𝔸)` (`twistedPairingIntegrand_standardRadical_mul`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus
  ArthurTruncation Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

omit [NumberField F] in
/-- The split component of the top parabolic subgroup of a standard parabolic family is a split
component of `G`. (This reproduces a private lemma of
`Langlands.Global.AdelicTruncationCentralCovariance`.) -/
theorem isSplitComponent_topSplitComponent :
    IsSplitComponent (fam.a fam.top ≫ (fam.l fam.top ≫ fam.p fam.top)) := by
  let : IsIso (fam.l fam.top ≫ fam.p fam.top) := fam.isIso_topLevi
  let e := asIso (fam.l fam.top ≫ fam.p fam.top)
  let a := fam.a fam.top
  have ha : IsSplitComponent a := (fam.isCompatible fam.top).splitComponent
  change IsSplitComponent (a ≫ e.hom)
  refine ⟨⟨(IsSplitSubtorus.comp_iso_iff a e).mpr ha.1.1, ha.1.2.comp_iso e⟩, ?_⟩
  intro B b hb s hs
  apply ha.2 B (b ≫ e.inv)
    ⟨(IsSplitSubtorus.comp_iso_iff b e.symm).mpr hb.1, hb.2.comp_iso e.symm⟩ s
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun x => x ≫ e.inv) hs

/-- **Central points lie in the split centre of every standard Levi subgroup, where the modulus
is trivial.** For a standard parabolic family, an index `J` and `z` in the split centre of
`G(𝔸)`, there is `a` in the split centre of `M_J(𝔸)` with image `z` in `G(𝔸)` and
`a^{ρ_J} = 1`. The point `z` is a positive point of the split component of the top parabolic
subgroup; it lifts to the positive split component of `P_J` (`splitLift`), where the half
modulus is that of the top parabolic subgroup
(`standardNestedHalfModulusCompatibility`), which is trivial because that subgroup is `G`. -/
theorem exists_canonical_lift_of_central (J : StandardIndex F G fam.i fam.ν)
    {z : AdelicGroupPoints F G} (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) :
    ∃ a ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J),
      map F (fam.M J) G (fam.l J ≫ fam.p J) a = z ∧
      parameterPower F (fam.P J) (halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) a) = 1 := by
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
    fam.isSplitComponent_topSplitComponent] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  have hxz' : map F (fam.A fam.top).toGrp G
      (fam.a fam.top ≫ (fam.l fam.top ≫ fam.p fam.top)) x = z := hxz
  let zt : fam.positiveSplitComponent fam.top :=
    ⟨map F (fam.A fam.top).toGrp (fam.P fam.top) (fam.a fam.top ≫ fam.l fam.top) x,
      ⟨x, hx, rfl⟩⟩
  have hzt : map F (fam.P fam.top) G (fam.p fam.top) zt.val = z := by
    rw [← hxz', ← Category.assoc, map_comp_apply_of_hom]
  have hJ : J ≤ fam.top := J.property
  let b := fam.splitLift hJ zt
  have hb : map F (fam.P J) G (fam.p J) b.val = z := (fam.map_splitLift hJ zt).trans hzt
  obtain ⟨x₁, hx₁, hx₁b⟩ := b.property
  have hx₁b' : map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) x₁ = b.val := hx₁b
  have hl : map F (fam.M J) (fam.P J) (fam.l J)
      (map F (fam.A J).toGrp (fam.M J) (fam.a J) x₁) = b.val := by
    rw [← hx₁b']
    exact (InducedInnerProductIntegrable.map_comp_apply _ _ _).symm
  refine ⟨map F (fam.A J).toGrp (fam.M J) (fam.a J) x₁, ?_, ?_, ?_⟩
  · rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      (fam.isCompatible J).splitComponent]
    exact ⟨x₁, hx₁, rfl⟩
  · rw [InducedInnerProductIntegrable.map_comp_apply, hl, hb]
  · rw [hl]
    have h := standardNestedHalfModulusCompatibility F G fam J fam.top hJ zt b
      (fam.map_splitLift hJ zt)
    let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
    have hred : IsConnectedReductive (fam.P fam.top) :=
      fam.connectedReductive.of_iso (asIso (fam.p fam.top))
    have hδ : halfModulusParameter F (fam.P fam.top) = 0 := by
      rw [halfModulusParameter, Lie.connectedReductiveAdjointDeterminant F _ hred,
        TensorProduct.tmul_zero]
    change fam.halfModulus J b.val = 1
    rw [h, halfModulus, hδ, InducedInnerProductIntegrable.parameterPower_zero]

end Langlands.Global.StandardParabolicFamily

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

/-- **Central points lie in the split centre of a standard Levi subgroup, where the modulus is
trivial**, for the standard Levi and parabolic subgroups of a set `J` of characters equal to the
index set of `Q` in the canonical family. -/
theorem exists_canonical_lift_of_central [IsAffine G.X.left] (SQ : Finset Roots)
    (J : Set Roots) (hJ : J = (Q[SQ]).val) {z : Points}
    (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) :
    ∃ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J),
      map F _ G (Standard.parabolicHom i ν J) (map F _ _ (Standard.leviToParabolic i ν J) a) =
        z ∧
      parameterPower F _ (halfModulusParameter F (Standard.parabolicScheme i ν J))
        (map F _ _ (Standard.leviToParabolic i ν J) a) = 1 := by
  subst hJ
  obtain ⟨a, ha, haz, hρa⟩ := (𝓕).exists_canonical_lift_of_central Q[SQ] hz
  exact ⟨a, ha, (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ])
    a).symm.trans haz, hρa⟩

/-- **The integrand of `I_Q` is left invariant under `U_Q(𝔸)`**, in the canonical family. -/
theorem twistedPairingIntegrand_familyRadical_mul [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SQ] ≫ (𝓕).p Q[SQ]))) (g : Points) :
    twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ ((u : Points) * g) =
      twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g := by
  have hle : Q[SR] ≤ Q[SQ] := by
    change (SR : Set Roots) ∩ Δ ⊆ (SQ : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  let u' : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR])) :=
    ⟨u.val, (𝓕).radical_le_of_le hle _ u.2⟩
  have h1 : relativeTruncation hG hi D hK hρ SR Tp φ ((u : Points) * g) =
      relativeTruncation hG hi D hK hρ SR Tp φ g :=
    relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφ u' g
  have h2 : relativeTruncation hG hi D hK hρ SR Tp ψ ((u : Points) * g) =
      relativeTruncation hG hi D hK hρ SR Tp ψ g :=
    relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hψc hψ u' g
  have h3 : height hi hK hρ ((u : Points) * g) = height hi hK hρ g :=
    height_familyRadical_mul hG hi hν hK hρ u g
  unfold twistedPairingIntegrand
  rw [h3, h1, h2]

/-- **The integrand of `I_Q` is left invariant under `U_Q(𝔸)`**, for the unipotent radical of the
standard parabolic subgroup of a set `J` of characters equal to the index set of `Q` in the
canonical family. -/
theorem twistedPairingIntegrand_standardRadical_mul [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (u : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
      (Standard.unipotentToParabolic i ν J ≫ Standard.parabolicHom i ν J))) (g : Points) :
    twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ ((u : Points) * g) =
      twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g := by
  subst hJ
  exact twistedPairingIntegrand_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφc hψc hφ hψ u g

end Langlands.Global.ArthurTruncation
