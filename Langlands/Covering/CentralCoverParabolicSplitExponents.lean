import Langlands.Covering.CentralCoverAutomorphicTranslateSpan
import Langlands.Covering.CentralCoverConstantTermSplitFiniteness
import Langlands.Covering.CentralCoverLeviTestExponent
import Langlands.Covering.CentralCoverConstantTermIdentitySummand
import Langlands.Covering.CentralCoverStandardCosetShift

/-! Automorphic exponent components for the lifted split action on a parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
  StandardParabolicFamily.affineU StandardParabolicFamily.affineP

local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "U" => fam.U J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "rad" => (fam.iU J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G qL)
local notation "D" => RealCharacterDual F P
local notation "Λ" => ComplexCharacterParameter F P

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The projection of a lifted positive split point is a positive point of the ambient split torus. -/
theorem coverPositiveSplit_exists_torusPoint {b : E} (hb : b ∈ coverPositiveSplitSubgroup fam π J) :
    ∃ t : intrinsicSubgroup F fam.T, map F fam.T.toGrp G fam.i t.val = π b := by
  obtain ⟨x, ⟨t, ht, rfl⟩, hbx⟩ := hb
  let k := CommGroupScheme.groupHom (fam.f J)
  refine ⟨⟨map F (fam.A J).toGrp fam.T.toGrp k t,
    map_intrinsicSubgroup_le F (fam.A J) fam.T (fam.f J) ⟨t, ht, rfl⟩⟩, ?_⟩
  rw [← hbx]
  change map F fam.T.toGrp G fam.i (map F (fam.A J).toGrp fam.T.toGrp k t) =
    map F P G (fam.p J) (map F (fam.A J).toGrp P (fam.a J ≫ fam.l J) t)
  rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, Category.assoc]
  exact congrArg (fun q => map F (fam.A J).toGrp G q t) (fam.isCompatible J).factor_comp

include hπ in
/-- A positive split lift normalizes the radical and commutes with the full lifted Levi. -/
theorem coverPositiveSplit_isLiftedLeviNormalizingPoint {b : E}
    (hb : b ∈ coverPositiveSplitSubgroup fam π J) :
    CoverStandardRadicalLifts.IsLiftedLeviNormalizingPoint (π := π) J b := by
  have hC (x : E) (hx : π x ∈ AdelicSubgroupPoints.adelicPoints F G
      (standardLevi fam.i fam.ν J.val)) : Commute b x := by
    rw [← (fam.isCompatible J).levi_eq] at hx
    obtain ⟨m, hm⟩ := hx
    let y : CoverPullback π iL := ⟨(x, m), hm.symm⟩
    exact coverPositiveSplit_commute_levi fam J hπ hb y
  refine ⟨?_, hC⟩
  obtain ⟨t, ht⟩ := coverPositiveSplit_exists_torusPoint fam J hb
  rw [← ht]
  apply fam.isLeviNormalizingPoint_torus t.val
  intro x hx
  obtain ⟨y, rfl⟩ := hπ.surjective x
  simpa only [map_mul, ht] using congrArg π (hC y hx).eq

variable {jU : parabolicUnipotentImage F (fam.p J) (fam.iU J) →* E}
  (hjU : IsUnipotentLift π σ _ jU)

local notation "Γ" => parabolicCoverSubgroup σ (fam.iU J) (fam.l J) jU

include hπ hσ hjU in
/-- A positive split lift preserves the lifted radical and rational Levi invariances. -/
theorem coverPositiveSplit_conj_mem_parabolic {b : E} (hb : b ∈ coverPositiveSplitSubgroup fam π J)
    {x : E} (hx : x ∈ Γ) : b * x * b⁻¹ ∈ Γ := by
  let c := (MulAut.conj b).toMonoidHom
  have hNorm := coverPositiveSplit_isLiftedLeviNormalizingPoint fam J hπ hb
  have hU := fam.isUnipotentRadical J
  let : LocallyOfFiniteType (fam.U J).X.hom := (show IsClosedSubgroup rad from fam.closedU J).locallyOfFiniteType
  have hRad : ∀ a : parabolicUnipotentImage F (fam.p J) (fam.iU J),
      (MulAut.conj (π b)).toMonoidHom a.val ∈ parabolicUnipotentImage F (fam.p J) (fam.iU J) := by
    intro a
    have ha : a.val ∈ AdelicSubgroupPoints.adelicPoints F G (standardUnipotent fam.i fam.ν J.val) := by
      rw [← fam.range_radical_eq_standardUnipotent J]
      exact a.property
    have h := hNorm.1.2.1 a.val ha
    rw [← fam.range_radical_eq_standardUnipotent J] at h
    exact h
  apply (show Γ ≤ (Γ).comap c from ?_) hx
  apply sup_le
  · rintro _ ⟨a, rfl⟩
    have he := coverUnipotentConjugation F G U rad hU.1.isUnipotent inferInstance E π hπ
      _ jU jU hjU.lift hjU.lift b hRad a
    exact Subgroup.mem_sup_left ⟨_, he.symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    have hLevi : π (σ a) ∈ AdelicSubgroupPoints.adelicPoints F G (standardLevi fam.i fam.ν J.val) := by
      rw [hσ, ← (fam.isCompatible J).levi_eq]
      obtain ⟨m, hm⟩ := ha
      exact ⟨rational F M m, hm⟩
    have he : b * σ a * b⁻¹ = σ a := by rw [(hNorm.2 _ hLevi).eq, mul_inv_cancel_right]
    change b * σ a * b⁻¹ ∈ Γ
    rw [he]
    exact Subgroup.mem_sup_right ⟨a, ha, rfl⟩

variable {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)

set_option quotPrecheck false in
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "spanOf" => fun f : E → ℂ => Submodule.span ℂ
  (Set.range fun a : Multiplicative D => fun e : E => f (s a * e))

set_option maxHeartbeats 1500000 in
/-- An automorphic function on a covering parabolic decomposes into finitely many
unnormalized exponents for its lifted split section. The components remain automorphic
and lie in the span of the section translates of the original function. -/
def CoverParabolicSplitExponentsStatement : Prop :=
  have := hπ
  have := hσ
  have := hjU
  have := hK
  have := hN
  have := ‹IsTopologicalGroup E›
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → Continuous s →
  (∀ a, s a ∈ coverPositiveSplitSubgroup fam π J) →
  ∀ f : E → ℂ, Auto f → ∃ (S : Finset Λ) (parts : Λ → E → ℂ),
    f = ∑ nu ∈ S, parts nu ∧ ∀ nu ∈ S, parts nu ∈ spanOf f ∧
      Auto (parts nu) ∧ HasCoverSplitExponent s nu (parts nu)

set_option maxHeartbeats 2700000 in
theorem coverParabolicSplitExponents : CoverParabolicSplitExponentsStatement
    fam J hπ hσ hjU hK rho hN hsmooth hcalc s := by
  intro hKmax hrho hs hmem f hf
  let j := coverRepresentedRadicalLift (fam.iU J) jU
  have hj := isUnipotentLift_coverRepresentedRadicalLift (fam.iU J) jU hjU
  have hP := (fam.isCompatible J).parabolic
  have hU := fam.isUnipotentRadical J
  have hL := (fam.isCompatible J).levi
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range rad)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F rad hU.1.smooth
      hU.1.connectedSpace hU.1.isUnipotent
  have hCT : coverSubgroupConstantTerm rad j f = f := by
    apply coverSubgroupConstantTerm_eq_self
    intro n e
    exact hf.1 _ (Subgroup.mem_sup_left ⟨_, rfl⟩) e
  let B := (positiveCentralTorusPoints fam.T fam.i qL).comap π
  let V := Submodule.span ℂ (Set.range fun b : B => fun e => f (b.val * e))
  have hV : FiniteDimensional ℂ V := by
    have h := coverConstantTermSplitComponentFiniteness F G P M U P M U fam.T
      (fam.p J) (fam.iU J) (fam.l J) (fam.p J) (fam.iU J) (fam.l J) fam.i (fam.torus J)
      fam.connectedReductive hP hU hL hP hU hL fam.maximalSplit (fam.torus_comp J) le_rfl
      E π σ hπ hσ jU j hjU hj K hKmax hK rho hsmooth hcalc f hrho hf
    rw [hCT] at h
    exact h
  let : FiniteDimensional ℂ V := hV
  have hW : FiniteDimensional ℂ (spanOf f) := by
    apply Submodule.finiteDimensional_of_le (S₂ := V)
    apply Submodule.span_mono
    rintro g ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := coverPositiveSplit_exists_torusPoint fam J (hmem a)
    have hB : s a ∈ B := by
      refine ⟨⟨t.val, t.property, ht⟩, ?_⟩
      rintro _ ⟨m, rfl⟩
      obtain ⟨x, hx⟩ := hπ.surjective (map F M G qL m)
      have h := coverPositiveSplit_commute_levi fam J hπ (hmem a) (⟨(x, m), hx⟩ : CoverPullback π iL)
      change Commute (s a) x at h
      rw [← hx]
      exact (h.map π).eq.symm
    exact ⟨⟨s a, hB⟩, rfl⟩
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  obtain ⟨hFree, hFin⟩ := r.rationalCharacters_free_finite fam.connectedReductive
  obtain ⟨S, parts, hsum, hParts⟩ := coverSplitExponentDecomposition s f hFree hFin hs hf.2.1.1 hW
  refine ⟨S, parts, hsum, fun nu hn => ⟨(hParts nu hn).1, ?_, (hParts nu hn).2⟩⟩
  have hPart : parts nu ∈ Submodule.span ℂ ((fun b e => f (b * e)) '' Set.range s) := by
    rw [← Set.range_comp]
    exact (hParts nu hn).1
  exact coverAutomorphicTranslateSpan hπ rho hN hsmooth hcalc Γ _ (Set.range s) f hf
    (fun b ⟨a, ha⟩ _ hx => coverPositiveSplit_conj_mem_parabolic fam J hπ hσ hjU (ha ▸ hmem a) hx) hPart

end Langlands.Covering.CentralCover
