import Langlands.Representation.RealReductive.CompactCartanIntersectingSubmodules
import Langlands.Representation.RealReductive.CompactVermaUpperVanishing
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.ZuckermanFundamentalSeries
import Langlands.Representation.Archimedean.RealGKFiniteHermitianDual

/-! # Irreducibility of unitarizable middle Verma cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean RealReductiveGroup KFiniteDual

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

set_option maxHeartbeats 600000 in
/-- The orthogonal complement of a nonzero submodule vanishes by intersection.
Admissibility then upgrades separation by its functionals to equality. -/
theorem GKModule.isIrreducible_of_intersecting {X : GKModule.{u,v,w} R} (hn : Nontrivial X.Space)
    (ha : X.IsAdmissible) (hu : R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction)
    (hi : R.HasIntersectingSubmodules X) : X.IsIrreducible := by
  obtain ⟨B, hB⟩ := hu
  refine ⟨hn, ?_⟩
  intro S hk hl
  by_cases hs : S = ⊥
  · exact Or.inl hs
  right
  let T := ⨅ x : S, LinearMap.ker (B.rightFunctional x.val)
  have hmem (v : X.Space) : v ∈ T ↔ ∀ x ∈ S, B.inner x v = 0 := by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall,
      InvariantPositiveForm.rightFunctional_apply]
  have ht : IsGKSubmodule X.compactAction X.lieAction T := by
    constructor
    · intro k v hv
      refine (hmem _).mpr fun x hx => ?_
      rw [← B.invariant k⁻¹ x (X.compactAction k v), Representation.inv_self_apply]
      exact (hmem _).mp hv _ (hk _ _ hx)
    · intro Z v hv
      have hm : Z ∈ Submodule.span ℂ R.harishChandraPair.realForm := by
        rw [R.harishChandraPair_isCompatible.span_realForm]; exact Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem Y hY =>
        refine (hmem _).mpr fun x hx => ?_
        have h := hB Y hY x v
        rwa [(hmem _).mp hv _ (hl Y x hx), zero_add] at h
      | zero => simp
      | add U V _ _ hU hV => simpa only [map_add, LinearMap.add_apply] using T.add_mem hU hV
      | smul a U _ hU => simpa only [map_smul, LinearMap.smul_apply] using T.smul_mem a hU
  have ht0 : T = ⊥ := by
    by_contra ht'
    obtain ⟨x, ⟨hx, hx'⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hi S T ⟨hk, hl⟩ ht hs ht')
    exact hx0 (B.definite x ((hmem _).mp hx' x hx))
  let D : X.Space →ₗ⋆[ℂ] Module.Dual ℂ X.Space :=
    ⟨⟨B.rightFunctional, B.rightFunctional_add⟩, B.rightFunctional_smul⟩
  let U : Subrepresentation X.compactAction.dual :=
    { toSubmodule := S.map D
      apply_mem_toSubmodule := by
        rintro k _ ⟨v, hv, rfl⟩
        exact ⟨_, hk k v hv, (B.dual_rightFunctional k v).symm⟩ }
  have hsep : ∀ v, (∀ ℓ ∈ U, ℓ v = 0) → v = 0 := by
    intro v hv
    have hvT := (hmem v).mpr fun x hx => hv (D x) ⟨x, hx, rfl⟩
    rwa [ht0, Submodule.mem_bot] at hvT
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hfin := X.compatible.1
  have hc := X.compatible.2.1
  have : IsSemisimpleModule (MonoidAlgebra ℂ R.maximalCompact) X.compactAction.asModule :=
    KFiniteDual.isSemisimpleModule hfin hc
  have hD (x : X.Space) : FiniteVectors.IsFiniteVector X.compactAction.dual (D x) :=
    (B.toKFiniteDual hfin x).property
  apply top_unique
  intro x _
  obtain ⟨v, hv, he⟩ := mem_of_separating (finiteDimensional_block hfin hc ha) U
    (by rintro _ ⟨y, _, rfl⟩; exact hD y) hsep (hD x)
  exact (B.toKFiniteDual_injective hfin (show B.toKFiniteDual hfin v = B.toKFiniteDual hfin x
    from Subtype.ext he)) ▸ hv

namespace Zuckerman

variable [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "hd" => (Exists.intro X₀ (And.intro hX hΔ) : R.IsPositiveSystem 𝔱 Δ)
local notation "M" => middleVermaModule R ht hX hΔ
local notation "P" => R.compactPositiveRoots Δ
local notation "b" => R.compactCartanLowestKTypeWeight Δ

private theorem middleVermaModule_bottom (hr : R.IsRegularParameter 𝔱 lam)
    (hp : Δ = R.positiveRootsOfForm 𝔱 lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    R.HasLowestCompactCartanHighestWeight P Δ (b lam) (M lam).lieAction := by
  have hdom : R.IsDominant 𝔱 Δ lam := by rw [hp]; exact fun _ h => h.2.le
  have hb := blattnerBottomWeight R 𝔱 ht lam ⟨Δ, hd, hdom, hint⟩ hr _ (M lam).lieAction
    (middleVermaModule_blattner R ht hX hΔ lam hp.symm hint)
  have hrho : (2 : ℝ) • rho P = 2 • rho P := by rw [two_smul, two_smul]
  dsimp only at hb
  rw [← hp, hrho] at hb
  exact hb

set_option maxHeartbeats 800000 in
/-- The nonzero submodules of middle cohomology meet, without a positivity
assumption on the invariant form. -/
theorem middleVermaModule_intersecting (hp : Δ = R.positiveRootsOfForm 𝔱 lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) : R.HasIntersectingSubmodules (M lam) := by
  have hpos : ∀ a ∈ Δ, 0 < (a X₀).im := fun a ha => (hΔ ▸ ha).2
  have hstrict : R.IsStrictlyDominant 𝔱 Δ lam := by rw [hp]; exact fun _ h => h.2
  have hdom : R.IsDominant 𝔱 Δ lam := fun a ha => (hstrict a ha).le
  let δ := 2 • rho Δ
  have hδ : R.IsStrictlyDominant 𝔱 Δ δ := R.isStrictlyDominant_two_rho ht hd
  have hδi : R.IsAnalyticallyIntegral 𝔱 δ := R.isAnalyticallyIntegral_two_rho ht hd
  apply intersectingSubmodules_of_shifts.{u,v,max u v,max u v,max u v} R ht hd hpos lam
  intro H
  obtain ⟨n, hn⟩ := (eventually_forcesBottomWeight.{u,v,max u v} R ht hd hpos H
    hdom hint hδi hδ).exists
  let μ := (n + 1) • δ
  have hμ : R.IsAnalyticallyIntegral 𝔱 μ := (R.analyticallyIntegralForms 𝔱).nsmul_mem hδi _
  have hμd : R.IsDominant 𝔱 Δ μ := by
    intro a ha
    rw [← R.rootPairingLeft_apply, show μ = (n + 1) • δ from rfl, map_nsmul,
      R.rootPairingLeft_apply]
    exact nsmul_nonneg (hδ a ha).le _
  obtain ⟨hr, hp'⟩ := R.regular_shift_of_isDominant ht hd hμd hstrict
  rw [add_comm μ lam] at hr hp'
  have hint' : R.IsAnalyticallyIntegral 𝔱 (lam + μ - rho Δ) := by
    rw [add_sub_right_comm]
    exact (R.analyticallyIntegralForms 𝔱).add_mem hint hμ
  obtain ⟨F, hF, ⟨f, hf⟩, _⟩ := R.exists_compactCartanTranslationFactor ht hd hμd hμ
  have : FiniteDimensional ℂ F.Space := hF.1
  refine ⟨μ, F, M (lam + μ), hF.1, ⟨f, hf⟩, ?_, hn,
    middleVermaModule_admissible R ht hX hΔ _,
    middleVermaModule_central R ht hX hΔ _ R.isInnerType_of_connectedSpace,
    middleVermaModule_bottom R ht hX hΔ _ hr hp'.symm hint'⟩
  exact detectingTensorProjection_lowestVermaGKModule R (R.complexCartanInK ht)
    (R.compactPositiveRootsFinset ht hd).card ht hd hX hΔ hp hint hμ (F := F) (f := f) hf

/-- Positive invariant forms at the dominant integral bottom weights in the
chamber, in the middle degree of lowest Verma cohomology. -/
def HasUnitaryMiddleFamily (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (hc : R.IsCompactCartan 𝔱)
    (D : Set (𝔱 →ₗ[ℝ] ℂ)) (Z : 𝔱) (hr : R.IsRegularElement 𝔱 Z)
    (he : D = R.positiveRootsOf 𝔱 Z) : Prop :=
  ∀ lam₀ : 𝔱 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔱 lam₀ → D = R.positiveRootsOfForm 𝔱 lam₀ →
    R.IsAnalyticallyIntegral 𝔱 (lam₀ - rho D) →
    R.IsCompactCartanDominantIntegralWeight 𝔱 D (R.compactCartanLowestKTypeWeight D lam₀) →
    let V := middleVermaModule R hc hr he lam₀
    R.harishChandraPair.IsUnitarizable V.compactAction V.lieAction

/-- Positivity is enough to complete the family, since the nonzero submodules
intersect and the entire compact spectrum is known. -/
theorem fundamentalSeriesFamily_of_unitaryMiddle (hu : HasUnitaryMiddleFamily R 𝔱 ht Δ X₀ hX hΔ) :
    IsFundamentalSeriesFamily R Δ X₀ (R.complexCartanInK ht)
      (R.compactPositiveRootsFinset ht hd).card := by
  intro lam₀ hr hp hi hk
  have hb := middleVermaModule_bottom R ht hX hΔ lam₀ hr hp hi
  have hn : Nontrivial (M lam₀).Space := by
    by_contra! h
    have h1 := hb.1
    have h0 : R.compactCartanHighestWeightSpace P (M lam₀).lieAction (b lam₀) = ⊥ :=
      eq_bot_iff.mpr fun x _ => Subsingleton.elim x 0
    rw [h0, finrank_bot] at h1
    exact zero_ne_one h1
  have ha := middleVermaModule_admissible R ht hX hΔ lam₀
  have hunit := hu lam₀ hr hp hi hk
  have hirr := GKModule.isIrreducible_of_intersecting R (X := M lam₀) hn ha hunit
    (middleVermaModule_intersecting R ht hX hΔ lam₀ hp hi)
  exact ⟨⟨hirr, ha, hunit⟩, middleVermaModule_blattner R ht hX hΔ lam₀ hp.symm hi⟩

end Zuckerman
end Langlands.RealReductive
