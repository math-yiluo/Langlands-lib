import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionWeakSupport
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Representation.Filtration.NonzeroImageIrreducibleQuotient
import Langlands.Representation.Category.SubquotientTransfer

/-! # Irreducible constituents of a normalized induction through a relative induction

Let `B` be a block shape of `r`, `S` a refinement of its blocks, and `τ` an irreducible genuine
representation of the covered Levi of `B.flatten S` on which the centre of the ambient cover acts
through a character. Write `R` for the relative normalized induction of `τ` to the covered Levi
of `B`. The centre of the ambient cover acts on `R` through the same character
(`refinedCoveredInduction_apply_center`), so `R` is genuine
(`genuineSmoothProperty_refinedCoveredInduction`), and induction in stages identifies the
normalized induction of `τ` with that of `R`
(`nonempty_kpNormalizedInduction_refinedCoveredInduction_iso`).

* `exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation`: an irreducible
  genuine subrepresentation `Z` of the normalized induction of `τ` is a subrepresentation of the
  normalized induction of an irreducible genuine subquotient `Y` of `R`. Frobenius reciprocity
  gives a nonzero map from the normalized Jacquet module of `Z`, which has finite length, to `R`;
  take an irreducible quotient of its image.
* `exists_irreducible_subquotient_refinedCoveredInduction_of_isQuotient`: the same for an
  irreducible genuine quotient `Z`, with `Z` a quotient of the normalized induction of `Y`. Read
  the inductions on covered standard Levis, where induction is exact and `R` has finite length,
  and extract an irreducible subquotient of `R` from the nonzero map onto `Z`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r

variable (hn : (n : F) ≠ 0)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 1600000 in
/-- The centre of the ambient cover acts on the relative normalized induction of `A` through the
character `ω` through which it acts on `A`. -/
theorem refinedCoveredInduction_apply_center
    (B : BlockShape r) (S : Geometric.BlockRefinement B)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (A : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (leviPreimage (B.flatten S) (σ)))
    (hAω : letI := (D r).topology; ∀ (z : Subgroup.center (σ).Extension) (v : A),
      A.representation ⟨z, center_le_leviPreimage (B.flatten S) (σ) z.property⟩ v =
        (ω z : ℂ) • v)
    (z : Subgroup.center (σ).Extension)
    (f : letI := (D r).topology; (refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj A) :
    letI := (D r).topology
    ((refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj A).representation
      ⟨z, center_le_leviPreimage B (σ) z.property⟩ f = (ω z : ℂ) • f := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  have hz : (⟨z, center_le_leviPreimage B (σ) z.property⟩ : leviPreimage B (σ)) ∈
      coveredLeviAmbientCenter B (σ) := Subgroup.mem_subgroupOf.mpr z.property
  have h2 := refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter B S K H c hn D ω
    A hAω ⟨_, hz⟩ f
  have hzeq : coveredLeviAmbientCenterEquiv B (σ) ⟨_, hz⟩ = z := by
    apply Subtype.ext
    rw [coe_coveredLeviAmbientCenterEquiv]
  have h3 : (coveredLeviCenterCharacter B (σ) ω ⟨_, hz⟩ : ℂ) = ω z := by
    rw [coveredLeviCenterCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hzeq]
  exact h2.trans (congrArg (fun t : ℂ => t • f) h3)

set_option maxHeartbeats 1600000 in
/-- The relative normalized induction of a genuine representation of the covered fine Levi, on
which the centre of the ambient cover acts through a character, is genuine. -/
theorem genuineSmoothProperty_refinedCoveredInduction
    (B : BlockShape r) (S : Geometric.BlockRefinement B)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (B.flatten S))
    (hτ : letI := (D r).topology; ∀ (z : Subgroup.center (σ).Extension) (v : τ.obj),
      τ.obj.representation ⟨z, center_le_leviPreimage (B.flatten S) (σ) z.property⟩ v =
        (ω z : ℂ) • v)
    (hne : letI := (D r).topology; Nontrivial τ.obj) :
    letI := (D r).topology
    genuineSmoothProperty (leviCoefficientInclusion (σ) B) ε
      ((refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj τ.obj) := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  intro a f
  let z : Subgroup.center (σ).Extension := ⟨inl (σ) a, (σ).inl_mem_center a⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
  have h1 : (ω z : ℂ) • v = (ε.val a : ℂ) • v := (hτ z v).symm.trans (τ.property a v)
  have hωε : (ω z : ℂ) = ε.val a := smul_left_injective ℂ hv h1
  exact (refinedCoveredInduction_apply_center K H c hn D B S ω τ.obj hτ z f).trans
    (congrArg (fun t : ℂ => t • f) hωε)

/-- Induction in stages: the normalized induction of the relative induction `R` of `τ`,
packaged as a genuine representation, is isomorphic to the normalized induction of `τ`. -/
theorem nonempty_kpNormalizedInduction_refinedCoveredInduction_iso
    (B : BlockShape r) (S : Geometric.BlockRefinement B)
    (τ : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (B.flatten S))
    (R : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hR : R.obj = (refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj τ.obj) :
    letI := (D r).topology
    Nonempty (((kpNormalizedInduction (σ) (D r) hn ε B).obj R).obj ≅
      ((kpNormalizedInduction (σ) (D r) hn ε (B.flatten S)).obj τ).obj) := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  obtain ⟨R₀, hR₀⟩ := R
  change R₀ = _ at hR
  subst hR
  obtain ⟨g, hgi, hgs⟩ := exists_refinedInductionStages_map (σ) (D r) hn ε B S ⟨_, hR₀⟩ τ (𝟙 _)
  have hbij : Function.Bijective (SmoothRep.hom g) :=
    ⟨hgi fun _ _ h => h, hgs fun x => ⟨x, rfl⟩⟩
  exact ⟨SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom g) hbij)⟩

set_option maxHeartbeats 1600000 in
/-- **Subrepresentations.** An irreducible genuine subrepresentation of the normalized induction
of `τ` is a subrepresentation of the normalized induction of an irreducible genuine subquotient
of the relative induction of `τ`. -/
theorem exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation
    (B : BlockShape r) (S : Geometric.BlockRefinement B)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (B.flatten S))
    (hτirr : letI := (D r).topology; τ.obj.IsIrreducible)
    (hτ : letI := (D r).topology; ∀ (z : Subgroup.center (σ).Extension) (v : τ.obj),
      τ.obj.representation ⟨z, center_le_leviPreimage (B.flatten S) (σ) z.property⟩ v =
        (ω z : ℂ) • v)
    (Z : KPGenuineSmoothRep.{u, u} (σ) (D r).topology ε)
    (hZ : letI := (D r).topology; Z.obj.IsIrreducible)
    (hsub : letI := (D r).topology
      Z.obj.IsSubrepresentation ((kpNormalizedInduction (σ) (D r) hn ε (B.flatten S)).obj τ).obj) :
    letI := (D r).topology
    ∃ Y : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B,
      Y.obj.IsIrreducible ∧
        Y.obj.IsSubquotient ((refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj τ.obj) ∧
        Z.obj.IsSubrepresentation ((kpNormalizedInduction (σ) (D r) hn ε B).obj Y).obj := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  have : τ.obj.representation.IsIrreducible := hτirr
  have : Z.obj.representation.IsIrreducible := hZ
  have hτne : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  have hZne : Nontrivial Z.obj := CuspidalSupport.nontrivial_of_isIrreducible Z.obj.representation
  let R : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B :=
    ⟨(refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj τ.obj,
      genuineSmoothProperty_refinedCoveredInduction K H c hn D ε B S ω τ hτ hτne⟩
  obtain ⟨e⟩ := nonempty_kpNormalizedInduction_refinedCoveredInduction_iso K H c hn D ε B S τ R rfl
  obtain ⟨ι, hι⟩ := hsub
  let ι' := ι ≫ e.inv
  have hι' : Function.Injective (SmoothRep.hom ι') :=
    (SmoothRep.hom_hom_injective e.symm).comp hι
  let Fr := kpNormalizedFrobenius (σ) (D r) hn B ε Z R
  let q := Fr (SmoothRep.hom ι')
  have hq : q ≠ 0 := by
    intro h0
    have h1 : SmoothRep.hom ι' = 0 := Fr.injective (h0.trans (map_zero Fr).symm)
    obtain ⟨x, hx⟩ := exists_ne (0 : Z.obj)
    apply hx
    apply hι'
    rw [h1, map_zero]
    rfl
  have hfin := kpNormalizedJacquet_hasFiniteLength_of_isIrreducible (σ) (D r) hn ε B Z hZ
  obtain ⟨Y₀, hY₀, ⟨p, hp⟩, hY₀s⟩ :=
    SmoothRep.exists_irreducible_quotient_subquotient_of_nonzero hfin (SmoothRep.ofHom q) hq
  let Y : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B :=
    ⟨Y₀, GenuineSmoothRep.property_of_subquotient _ ε hY₀s R.property⟩
  have : Y₀.representation.IsIrreducible := hY₀
  have hYne : Nontrivial Y₀ := CuspidalSupport.nontrivial_of_isIrreducible Y₀.representation
  have hp0 : SmoothRep.hom p ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : Y₀)
    obtain ⟨x, rfl⟩ := hp y
    apply hy
    rw [h0]
    rfl
  exact ⟨Y, hY₀, hY₀s,
    isSubrepresentation_kpNormalizedInduction_of_jacquet_hom (σ) (D r) hn ε B Z hZ Y p hp0⟩

set_option maxHeartbeats 3200000 in
/-- **Quotients.** An irreducible genuine quotient of the normalized induction of `τ` is a
quotient of the normalized induction of an irreducible genuine subquotient of the relative
induction of `τ`. -/
theorem exists_irreducible_subquotient_refinedCoveredInduction_of_isQuotient
    (B : BlockShape r) (S : Geometric.BlockRefinement B)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (B.flatten S))
    (hτirr : letI := (D r).topology; τ.obj.IsIrreducible)
    (hτ : letI := (D r).topology; ∀ (z : Subgroup.center (σ).Extension) (v : τ.obj),
      τ.obj.representation ⟨z, center_le_leviPreimage (B.flatten S) (σ) z.property⟩ v =
        (ω z : ℂ) • v)
    (Z : KPGenuineSmoothRep.{u, u} (σ) (D r).topology ε)
    (hZ : letI := (D r).topology; Z.obj.IsIrreducible)
    (hquot : letI := (D r).topology
      Z.obj.IsQuotient ((kpNormalizedInduction (σ) (D r) hn ε (B.flatten S)).obj τ).obj) :
    letI := (D r).topology
    ∃ Y : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B,
      Y.obj.IsIrreducible ∧
        Y.obj.IsSubquotient ((refinedCoveredInductionFunctor.{u, u} B S (σ) (D r) hn).obj τ.obj) ∧
        Z.obj.IsQuotient ((kpNormalizedInduction (σ) (D r) hn ε B).obj Y).obj := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  obtain ⟨J₀, hI, hB₀⟩ : ∃ J, BlockShape.leviRootSubsetEquiv r (B.flatten S) ⊆ J ∧
      kpRootShape r J = B :=
    ⟨_, leviRootSubsetEquiv_flatten_subset B S, kpRootShape_leviRootSubsetEquiv r B⟩
  subst hB₀
  have : τ.obj.representation.IsIrreducible := hτirr
  have : Z.obj.representation.IsIrreducible := hZ
  have hτne : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  have hZne : Nontrivial Z.obj := CuspidalSupport.nontrivial_of_isIrreducible Z.obj.representation
  let R : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (kpRootShape r J₀) :=
    ⟨(refinedCoveredInductionFunctor.{u, u} (kpRootShape r J₀) S (σ) (D r) hn).obj τ.obj,
      genuineSmoothProperty_refinedCoveredInduction K H c hn D ε _ S ω τ hτ hτne⟩
  obtain ⟨e⟩ := nonempty_kpNormalizedInduction_refinedCoveredInduction_iso K H c hn D ε _ S τ R
    rfl
  obtain ⟨p, hp⟩ := hquot
  let p' := e.hom ≫ p
  have hp' : Function.Surjective (SmoothRep.hom p') :=
    hp.comp (SmoothRep.hom_hom_surjective e)
  -- read everything on covered standard Levis
  let W := kpWholeLeviEquiv (σ) (D r)
  let Ind := kpLeviInduction.{u, u} (σ) (D r) hn (Finset.subset_univ J₀)
  have hInd := kpLeviInduction_mapsShortExactIntertwiners (σ) (D r) hn (Finset.subset_univ J₀)
    ((kpLeviParabolicGeometry F r n (σ) (D r) hn).2.2.1 J₀ Finset.univ (Finset.subset_univ J₀))
  let : Ind.PreservesZeroMorphisms :=
    Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Ind
      hInd
  let eInd := kpNormalizedInductionShapeIso (σ) (D r) hn ε J₀ rfl R
  let A := SmoothRep.pullback (kpShapeLeviEquiv (σ) (D r) J₀ rfl) R.obj
  -- `R` has finite length
  have hC₀ := kpRootShape_leviRootSubsetEquiv r ((kpRootShape r J₀).flatten S)
  let eR := refinedCoveredInductionKPLeviIso (σ) (D r) hn (kpRootShape r J₀) S hI hC₀ rfl τ.obj
  have hfinA : A.HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_iso eR.symm
      (kpLeviInduction_hasFiniteLength_of_isIrreducible (σ) (D r) hn hI _
        ((smoothPullback_isIrreducible_iff _ τ.obj).mpr hτirr))
  -- the nonzero map onto `Z`
  let f₁ : Ind.obj A ⟶ SmoothRep.pullback W Z.obj :=
    eInd.inv ≫ (SmoothRep.pullbackFunctor W).map p'
  have hf₁ : Function.Surjective (SmoothRep.hom f₁) :=
    hp'.comp (SmoothRep.hom_hom_surjective eInd.symm)
  have hf₁0 : SmoothRep.hom f₁ ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : Z.obj)
    obtain ⟨x, hx⟩ := hf₁ y
    apply hy
    rw [← hx, h0]
    rfl
  obtain ⟨E, hE, hEA, g, hg⟩ :=
    ObjectRepFiltration.exists_irreducible_subquotient_of_map_ne_zero hfinA Ind hInd
      (SmoothRep.hom f₁) hf₁0
  have hER : SmoothRep.IsSubquotient E R.obj :=
    hEA.of_iso_right (CuspidalSupport.smoothRepPullbackReflIso R.obj)
  let Y : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε (kpRootShape r J₀) :=
    ⟨E, GenuineSmoothRep.property_of_subquotient _ ε hER R.property⟩
  let eIndY := kpNormalizedInductionShapeIso (σ) (D r) hn ε J₀ rfl Y
  let eE := Ind.mapIso (CuspidalSupport.smoothRepPullbackReflIso E)
  let Φ : SmoothRep.pullback W ((kpNormalizedInduction (σ) (D r) hn ε _).obj Y).obj ⟶
      SmoothRep.pullback W Z.obj :=
    eIndY.hom ≫ eE.hom ≫ SmoothRep.ofHom g
  have hΦ0 : SmoothRep.hom Φ ≠ 0 := by
    intro h0
    apply hg
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := SmoothRep.hom_hom_surjective eE x
    obtain ⟨w, rfl⟩ := SmoothRep.hom_hom_surjective eIndY y
    have h1 : SmoothRep.hom Φ w = 0 := by rw [h0]; rfl
    exact h1
  have hZW : (SmoothRep.pullback W Z.obj).representation.IsIrreducible :=
    (smoothPullback_isIrreducible_iff W Z.obj).mpr hZ
  have hΦ : Function.Surjective (SmoothRep.hom Φ) :=
    (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom Φ)).resolve_right hΦ0
  exact ⟨Y, hE, hER, unpullbackHom W Φ, hΦ⟩

end Langlands.KazhdanPatterson
