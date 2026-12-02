import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomStatement
import Langlands.Covering.KazhdanPatterson.CoverBorelJacquetHom
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # The bound on intertwiners of genuine principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Borel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The Borel decomposition, with the canonical unipotent splitting, of the cocycle cover. -/
def kpBorelCoverDatum : @BorelCoverDatum F _ _ r n σ.Extension _ D.topology := by
  let : TopologicalSpace σ.Extension := D.topology
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  exact {
    q := projection σ
    continuous_q := D.continuous_projection
    s := kpRadicalSection σ hn (BlockShape.singletons r)
    continuous_s := continuous_kpRadicalSection σ D hn (BlockShape.singletons r)
    q_s := projection_kpRadicalSection σ hn (BlockShape.singletons r)
    n_ne_zero := hn
    pow_eq_one := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
    P := T.P
    M := T.M
    U := T.U
    decomposition := T.isSemidirectDecomposition
    mem_P := fun _ => Iff.rfl
    mem_M := fun _ => Iff.rfl
    mem_U := fun _ => Iff.rfl
    isClosed_U := T.closed_U
    continuous_projection := by
      rw [T.isSemidirectDecomposition_projection T.isSemidirectDecomposition]
      exact continuous_kpParabolicTriple_projection σ D hn (BlockShape.singletons r)
    isLimit_U := kpBorelRadical_isLimitOfCompactSubgroups σ D hn }

end Borel

section Twists

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- Distinct permutations give distinct twists of a regular central character. -/
theorem eq_of_kpWeylTwist_eq_kpWeylTwist
    {ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ}
    (hreg : IsKPRegular σ ω) {w w' : Equiv.Perm (Fin r)} {x y : σ.Extension}
    (hx : projection σ x = permutation r F w) (hy : projection σ y = permutation r F w')
    (h : kpWeylTwist σ hx ω = kpWeylTwist σ hy ω) : w = w' := by
  by_contra hne
  have hg : projection σ (y⁻¹ * x) = permutation r F (w'⁻¹ * w) := by
    rw [map_mul, map_inv, hx, hy, map_mul, map_inv]
  apply hreg (w'⁻¹ * w) (y⁻¹ * x) hg (fun he => hne (inv_mul_eq_one.mp he).symm)
  refine MonoidHom.ext fun z => ?_
  let ey := Subgroup.centerCongr (torusPermutationConj σ hy)
  have hz := DFunLike.congr_fun h (ey.symm z)
  rw [kpWeylTwist_apply σ hx, kpWeylTwist_apply σ hy] at hz
  change ω (Subgroup.centerCongr (torusPermutationConj σ hx) (ey.symm z)) =
    ω (ey (ey.symm z)) at hz
  rw [ey.apply_symm_apply] at hz
  rw [kpWeylTwist_apply σ hg, ← hz]
  congr 1
  refine Subtype.ext (Subtype.ext ?_)
  change (y⁻¹ * x)⁻¹ * (z : σ.Extension) * (y⁻¹ * x) =
    x⁻¹ * (y * (z : σ.Extension) * y⁻¹) * x
  group

end Twists

/-- Kazhdan–Patterson, Proposition I.2.2, for a cocycle cover with an open local splitting. -/
theorem kpPrincipalSeriesHom : KPPrincipalSeriesHomStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε Ω hΩ ω₁' ω₂'
  dsimp only
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  intro hc₁ hc₂ hω₁ hω₂ hreg
  let hΩι := fun a => hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let ω₁ := ω₁'.comp (Subgroup.inclusion hΩ.center_le)
  let ω₂ := ω₂'.comp (Subgroup.inclusion hΩ.center_le)
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let X := kpBorelCoverDatum σ D hn
  let : CompactSpace (Induction.LeftQuotient X.P) :=
    kpParabolic_compactSpace σ D hn (BlockShape.singletons r)
  let τ₁ : SmoothRep.{0, u, u} ℂ X.M := (genuineTorusInduction σ D ε Ω hΩι ω₁' hω₁).obj
  let τ₂ : SmoothRep.{0, u, u} ℂ X.M := (genuineTorusInduction σ D ε Ω hΩι ω₂' hω₂).obj
  let V₁ := (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₁' hω₁).obj
  let V₂ := (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₂' hω₂).obj
  let I := Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U
  let J := Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U
  have hδ := kpBorelRadical_isUnimodularModulus σ D hn
  let e₁ : V₁ ≅ I.obj τ₁ :=
    (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso X.decomposition rfl hδ τ₁
  let e₂ : V₂ ≅ I.obj τ₂ :=
    (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso X.decomposition rfl hδ τ₂
  have hRank : Module.rank ℂ (V₁ ⟶ V₂) = Module.rank ℂ (J.obj (I.obj τ₁) ⟶ τ₂) :=
    (CategoryTheory.Linear.homCongr ℂ e₁ e₂).rank_eq.trans
      (Aubert.General.rank_hom_normalizedInduction X.decomposition X.isClosed_U hδ (I.obj τ₁) τ₂)
  obtain ⟨m, s, e, hs⟩ := exists_kpBorelOrderedDoubleCosets σ D hn
  let χ (i : Fin m) := kpWeylTwist σ (hs i) ω₁
  have hχ : Function.Injective χ := fun i j h =>
    e.injective (eq_of_kpWeylTwist_eq_kpWeylTwist σ hreg (hs i) (hs j) h)
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLag := isLagrangian_of_isMaximalCommutative σ hΩ
  have hgr (i : Fin m) (z : Subgroup.center X.M) (v : τ₁) :
      τ₁.representation (X.leviConj (s.representative i) (e i) (hs i) z) v =
        (χ i z : ℂ) • v := by
    let z' := Subgroup.centerCongr (torusPermutationConj σ (hs i)) z
    exact smoothInduced_lagrangian_apply_of_mem_center hLag ω₁' z'.property v
  have h₂ (z : Subgroup.center X.M) (v : τ₂) :
      τ₂.representation z v = (ω₂ z : ℂ) • v :=
    smoothInduced_lagrangian_apply_of_mem_center hLag ω₂' z.property v
  have hex : (∃ i, χ i = ω₂) ↔
      ∃ (w : Equiv.Perm (Fin r)) (g : σ.Extension)
        (hg : projection σ g = permutation r F w), kpWeylTwist σ hg ω₁ = ω₂ := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, s.representative i, hs i, hi⟩
    · rintro ⟨w, g, hg, hw⟩
      let i := e.symm w
      have hi : e i = w := e.apply_symm_apply w
      have hsi : projection σ (s.representative i) = permutation r F w := (hs i).trans (congrArg _ hi)
      refine ⟨i, ?_⟩
      change kpWeylTwist σ (hs i) ω₁ = ω₂
      rw [show kpWeylTwist σ (hs i) ω₁ = kpWeylTwist σ hsi ω₁ from rfl,
        kpWeylTwist_eq σ hsi hg, hw]
  change Module.rank ℂ (V₁ ⟶ V₂) ≤ 1 ∧
    (Module.rank ℂ (V₁ ⟶ V₂) = 1 ↔ ∃ w g hg, kpWeylTwist σ (w := w) (g := g) hg ω₁ = ω₂)
  rw [hRank, ← hex]
  by_cases hm : ∃ i, χ i = ω₂
  · obtain ⟨i, hi⟩ := hm
    have hgraded := X.rank_jacquet_hom_eq_graded s e hs τ₁ τ₂ χ hχ hgr ω₂ h₂ i hi
    rw [hgraded]
    let M := leviPreimage (BlockShape.singletons r) σ
    let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
    let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
    have hθ₁ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι ω₁' hω₁
      (hN.le_of_isLagrangian hLag)
    have hθ₂ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι ω₂' hω₂
      (hN.le_of_isLagrangian hLag)
    have hirr : τ₁.representation.IsIrreducible :=
      isIrreducible_smoothInduced_lagrangian hN hLag ω₁' hθ₁ hc₁
    let c := X.leviConj (s.representative i) (e i) (hs i)
    have hc := X.leviConj_surjective (s.representative i) (e i) (hs i)
    have hπi : Representation.IsIrreducible (τ₁.representation.comp c) :=
      CuspidalSupport.isIrreducible_comp_of_surjective τ₁.representation (hρ := hirr) c hc
    have hrank : Module.rank ℂ (Representation.IntertwiningMap
        (τ₁.representation.comp c) τ₂.representation) = 1 :=
      rank_intertwiningMap_smoothInduced hN hLag ω₂' hθ₂ hc₂ (τ₁.representation.comp c) hπi
        fun z hz v => by
          change τ₁.representation (c z) v = (ω₂ ⟨z, hz⟩ : ℂ) • v
          rw [← hi]
          exact hgr i ⟨z, hz⟩ v
    change Module.rank ℂ (Representation.IntertwiningMap
        (τ₁.representation.comp c) τ₂.representation) ≤ 1 ∧
      (Module.rank ℂ (Representation.IntertwiningMap
        (τ₁.representation.comp c) τ₂.representation) = 1 ↔ ∃ j, χ j = ω₂)
    rw [hrank]
    exact ⟨le_rfl, ⟨fun _ => ⟨i, hi⟩, fun _ => rfl⟩⟩
  · rw [X.rank_jacquet_hom_eq_zero s e hs τ₁ τ₂ χ hχ hgr ω₂ h₂
      (fun i hi => hm ⟨i, hi⟩)]
    simp [hm]

end Langlands.KazhdanPatterson
