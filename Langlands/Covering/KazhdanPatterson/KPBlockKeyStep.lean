import Langlands.Covering.KazhdanPatterson.KPRankOneJacquetNonsplit
import Langlands.Covering.KazhdanPatterson.KPMaximalChainOrbits
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Representation.Aubert.General.SupportPairCentralDifference

/-! # Adjacent support grades in the block case

For a covered standard Levi `M̃_L`, a root `t₀ ∈ L` that is the last root of its `L`-block, and
`J = L \ {t₀}`, consecutive grades of the support filtration of `r^L_J i^L_∅ τ` along the chain of
`(B̃, P̃_J)`-orbits are linked by the action of a power section minus a scalar: this is the
rank-one non-splitting of `KPRankOneJacquetNonsplit` transported through an orbit pair of
`(B̃, P̃_{t₀})`-orbits. -/

open CategoryTheory

namespace Langlands.KazhdanPatterson

section GenericJacquet

universe uG uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M Q L N : Subgroup G} (hM : IsClosed (M : Set G)) (hLM : L ≤ M)
  (h : Aubert.General.IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M)
    (N.subgroupOf M)) (hN : IsClosed (N : Set G))

/-- If `m ∈ L` acts by a scalar on `X` modulo the coinvariant relations of the radical, it acts by a
scalar on the Levi Jacquet module `r^M_L X`. -/
theorem leviNormalizedJacquet_scalar_of_relation (X : SmoothRep.{0, uG, uX} ℂ M) (m : L) (κ : ℂ)
    (hκ : ∀ v : X, X.representation ⟨m, hLM m.2⟩ v - κ • v ∈
      Jacquet.Localization.relations X.representation (N.subgroupOf M) 1) :
    ∃ c₀ : ℂ, ∀ e, ((Aubert.General.leviNormalizedJacquetFunctor hM hLM h hN).obj X).representation
      m e = c₀ • e := by
  let := hM.locallyCompactSpace
  let δ : ℂˣ := HaarModulus.closedInverseHalfCharacter _ (hN.preimage continuous_subtype_val) _
    h.levi_le_normalizer ((Aubert.General.subgroupOfContinuousEquiv hLM).symm m)
  refine ⟨(δ : ℂ) * κ, fun e => ?_⟩
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective X.representation (N.subgroupOf M) 1 e
  change (δ : ℂ) • Jacquet.Localization.mk X.representation (N.subgroupOf M) 1
    (X.representation ⟨m, hLM m.2⟩ v) = _
  have h1 : Jacquet.Localization.mk X.representation (N.subgroupOf M) 1
      (X.representation ⟨m, hLM m.2⟩ v) =
      κ • Jacquet.Localization.mk X.representation (N.subgroupOf M) 1 v := by
    rw [← map_smul, Jacquet.Localization.mk_eq_iff]
    exact hκ v
  rw [h1, smul_smul]
  rfl

end GenericJacquet

open scoped NNReal

section Representative

open Aubert.General HaarModulus

universe u'


variable {A : Type u'} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A] [SigmaCompactSpace A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (hp : Continuous dP.projection) (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups U)
  [CompactSpace (Induction.LeftQuotient P)]
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))
  (hq : Continuous dQ.projection) (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
  (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))
  {R M' U' : Subgroup L} (dR : IsSemidirectDecomposition R M' U')
  [LocallyCompactSpace L] (hU' : IsClosed (U' : Set L))
  [CompactSpace (Induction.LeftQuotient R)]

include hp hUc hq hQ hVc in
/-- The surviving-grade identification, with the orbit representative named by an equation. -/
theorem graded_normalizedInduction_iso_of_representative' {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m) (a : A)
    (ha : s.representative i = a)
    (hR : ∀ l : L, l ∈ R ↔ a⁻¹ * (l : A) * a ∈ P)
    (hproj : ∀ q : Q, a⁻¹ * (q : A) * a ∈ P → a⁻¹ * ((dQ.projection q : L) : A) * a ∈ P)
    (hrad : ∀ x ∈ V, a⁻¹ * x * a ∈ P → a⁻¹ * x * a ∈ U)
    (c : M' ≃ₜ* M) (hc : ∀ m : M', ((c m : M) : A) = a⁻¹ * ((m : L) : A) * a)
    (hU'U : ∀ u : L, u ∈ U' → a⁻¹ * (u : A) * a ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj a).toMonoidHom)
            (hV.inter (isClosed_conjMap a hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ a hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (τ : SmoothRep.{0, u', u'} ℂ M) :
    Nonempty ((((jacquetSupportFiltration.{u', u'} dP hU dQ hV s).graded i).obj τ) ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj τ))) := by
  subst ha
  exact nonempty_jacquetSupportFiltration_graded_normalizedInduction_iso dP hU hp hUc dQ hV hq
    hP hQ hVc dR hU' s i hR hproj hrad c hc hU'U hχ τ


omit [SigmaCompactSpace A] [CompactSpace (Induction.LeftQuotient P)] in
include hp hUc hq hQ hVc in
/-- The surviving orbit-piece identification, with the orbit representative named by an
equation. -/
theorem orbitPiece_normalizedInduction_iso_of_representative (w a : A) (ha : w = a)
    (hR : ∀ l : L, l ∈ R ↔ a⁻¹ * (l : A) * a ∈ P)
    (hproj : ∀ q : Q, a⁻¹ * (q : A) * a ∈ P → a⁻¹ * ((dQ.projection q : L) : A) * a ∈ P)
    (hrad : ∀ x ∈ V, a⁻¹ * x * a ∈ P → a⁻¹ * x * a ∈ U)
    (c : M' ≃ₜ* M) (hc : ∀ m : M', ((c m : M) : A) = a⁻¹ * ((m : L) : A) * a)
    (hU'U : ∀ u : L, u ∈ U' → a⁻¹ * (u : A) * a ∈ U)
    (hχ : ∀ l : R,
      (closedRestrictCharacter V hV L dQ.levi_le_normalizer (l : L) : ℝ≥0) *
          closedRestrictCharacter U hU M dP.levi_le_normalizer (c (dR.projection l)) =
        (closedNormalizerCharacter (V ⊓ P.map (MulAut.conj a).toMonoidHom)
            (hV.inter (isClosed_conjMap a hP))
            ⟨((l : L) : A), survivor_mem_normalizer dQ a hR (l : L) l.2⟩ : ℝ≥0) ^ 2 *
          closedRestrictCharacter U' hU' R dR.le_normalizer l)
    (τ : SmoothRep.{0, u', u'} ℂ M) :
    Nonempty ((smoothParabolicInducingFunctor.{u', u'} dP hU hp ⋙
        Geometric.orbitPiece.{0, u', u'} P Q w ⋙ parabolicCoinvariantsFunctor dQ hV).obj τ ≅
      SmoothRep.toRep.obj ((normalizedInductionFunctor dR hU').obj
        ((SmoothRep.pullbackFunctor c).obj τ))) := by
  subst ha
  exact nonempty_orbitPiece_normalizedInduction_iso dP hU hp hUc dQ hV hq hP hQ hVc w dR hU' hR
    hproj hrad c hc hU'U hχ τ

end Representative

section RankOneRelation

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ)) (t : Fin (r - 1))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε)

include hA hσ hskew hrad hε in
/-- **Rank-one non-splitting, relation form.** Under the hypotheses of
`kpRankOne_jacquet_not_scalar`, the power section `s(diag(d^n))` does not act on `i^t_∅ τ` by a
scalar modulo the coinvariant relations of the radical of the Borel subgroup of `M̃_t`. -/
theorem kpRankOne_not_relation
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hroot : ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (η : Fˣ) (hη : (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1))
    (d : Fin r → Fˣ) (hd : d (rootLow t) / d (rootHigh t) = η) :
    letI : TopologicalSpace σ.Extension := D.topology
    ¬ ∃ κ : ℂ, ∀ v : (kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj τ,
      ((kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj
          τ).representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
            sectionMap_diagonalUnits_mem_kpStandardLevi σ {t} _⟩ v - κ • v ∈
        Jacquet.Localization.relations ((kpLeviInduction.{u, uV} σ D hn
          (Finset.empty_subset ({t} : Finset _))).obj τ).representation
          ((kpStandardUnipotent σ D hn ∅).subgroupOf (kpStandardLevi σ {t})) 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  rintro ⟨κ, hκ⟩
  exact kpRankOne_jacquet_not_scalar σ hn D t H c hA hσ hskew hrad ε hε τ hgen χ hχ hroot η hη d hd
    (leviNormalizedJacquet_scalar_of_relation (kpStandardLevi_isClosed σ D hn {t})
      (kpStandardLevi_mono σ (Finset.empty_subset ({t} : Finset _)))
      (kpStandard_isSemidirectDecomposition_of_subset σ D hn
        (Finset.empty_subset ({t} : Finset _)))
      (kpStandardUnipotent_isClosed σ D hn ∅)
      ((kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj τ)
      ⟨sectionMap σ (diagonalUnits (d ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩
      κ hκ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hA hσ in
/-- Conjugating a power section by a lift of a permutation matrix permutes its coordinates. -/
theorem conj_sectionMap_diagonalUnits_pow {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) (d : Fin r → Fˣ) :
    g⁻¹ * sectionMap σ (diagonalUnits (d ^ n)) * g = sectionMap σ (diagonalUnits ((d ∘ w) ^ n)) := by
  have hconj := congrArg (fun z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ) =>
    ((z : leviPreimage (GeneralLinear.BlockShape.singletons r) σ) : σ.Extension))
    (centerCongr_torusPermutationConj_kpTorusPowerSection σ H c n hA hσ hg d)
  exact hconj

include hA hσ hskew hrad hε in
/-- **Rank-one non-splitting for a Weyl conjugate**, in relation form. Let `g` lift the permutation
matrix of `w` and conjugate `M̃_∅` onto `M̃_B` with `B = ∅`. If `χ` is invariant under `w`, the
power section `s(diag(d^n))` does not act by a scalar on `i^t_∅ (ᵍτ)` modulo the radical
relations. -/
theorem kpRankOne_conj_not_relation {B : Finset (Fin (r - 1))} (hB : B = ∅) (hBt : B ⊆ {t})
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hgw : projection σ g = GeneralLinear.permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ B ↔ g⁻¹ * x * g ∈ kpStandardLevi σ ∅)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hχw : ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (η : Fˣ) (hη : (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1))
    (d : Fin r → Fˣ) (hd : d (rootLow t) / d (rootHigh t) = η) :
    letI : TopologicalSpace σ.Extension := D.topology
    ¬ ∃ κ : ℂ, ∀ v : (kpLeviInduction.{u, uV} σ D hn hBt).obj
        ((Aubert.General.conjugationFunctor g hg).obj τ),
      ((kpLeviInduction.{u, uV} σ D hn hBt).obj
          ((Aubert.General.conjugationFunctor g hg).obj τ)).representation
          ⟨sectionMap σ (diagonalUnits (d ^ n)),
            sectionMap_diagonalUnits_mem_kpStandardLevi σ {t} _⟩ v - κ • v ∈
        Jacquet.Localization.relations ((kpLeviInduction.{u, uV} σ D hn hBt).obj
          ((Aubert.General.conjugationFunctor g hg).obj τ)).representation
          ((kpStandardUnipotent σ D hn ∅).subgroupOf (kpStandardLevi σ {t})) 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  subst hB
  let τ' := (Aubert.General.conjugationFunctor g hg).obj τ
  have : Module.Finite ℂ τ' := inferInstanceAs (Module.Finite ℂ τ)
  have : Nontrivial τ' := inferInstanceAs (Nontrivial τ)
  apply kpRankOne_not_relation σ hn D t H c hA hσ hskew hrad ε hε τ' _ χ _ hroot η hη d hd
  · intro a
    ext v
    change τ.representation (Aubert.General.conjugationEquiv g hg
      ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩) v = _
    have hx : Aubert.General.conjugationEquiv g hg ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ =
        ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ := by
      apply Subtype.ext
      change g⁻¹ * inl σ a * g = inl σ a
      rw [mul_assoc, ← (Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g), inv_mul_cancel_left]
    rw [hx, hgen a]
    rfl
  · intro d'
    ext v
    change τ.representation (Aubert.General.conjugationEquiv g hg
      ⟨sectionMap σ (diagonalUnits (d' ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩) v = _
    have hx : Aubert.General.conjugationEquiv g hg ⟨sectionMap σ (diagonalUnits (d' ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ =
        ⟨sectionMap σ (diagonalUnits ((d' ∘ w) ^ n)),
          sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ := by
      apply Subtype.ext
      exact conj_sectionMap_diagonalUnits_pow σ H c hA hσ hgw d'
    rw [hx, hχ, hχw]
    rfl

set_option maxHeartbeats 4000000 in
include hA hσ hskew hrad hε in
/-- **Adjacent grades of the maximal-parabolic chain are linked.** Let `t₀ ∈ L` be the last root
of its `L`-block and `J = L \ {t₀}`. The normalized Jacquet module `r^L_J i^L_∅ τ` has a filtration
along the chain of `(B̃, P̃_J)`-orbits whose grades are `i^J_{J_w} (ᵍτ)`, and for every scalar
`c` the action of the power section `s(diag(d^n))` minus `c` does not map the `(j+2)`-nd step into
the `j`-th one. -/
theorem kpBlock_adjacent_grades (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) (ht₀ : t₀ ∈ L)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hχL : ∀ w ∈ Geometric.blockWeyl (kpRootShape r L), ∀ d : Fin r → Fˣ, χ (d ∘ w) = χ d)
    (hroot : ∀ η, χ (kpRootDiagonal (rootLow t₀) (rootHigh t₀) η) = 1)
    (η : Fˣ) (hη : (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1))
    (d : Fin r → Fˣ) (hd : d (rootLow t₀) / d (rootHigh t₀) = η) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (s : ObjectRepFiltration
        ((kpLeviJacquet.{u, u} σ D hn (Finset.erase_subset t₀ L)).obj
          ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ)).obj m),
      (∀ i : Fin m, ∃ (w : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L)
          (hs : BlocksInto ∅ (L.erase t₀) w.val),
        Nonempty (s.smoothGradedObject i ≅
          (kpLeviInduction.{u, u} σ D hn (conjugateRoots_subset hs)).obj
            ((Aubert.General.conjugationFunctor (kpPermutationLift σ w.val)
              (kpLeviRepresentative_conjugation σ w hs)).obj τ))) ∧
      (∀ (c₀ : ℂ) (j : ℕ) (hj : j + 2 ≤ m),
        ∃ x ∈ (s.subrepresentation ⟨j + 2, by omega⟩).toSubmodule,
          ((kpLeviJacquet.{u, u} σ D hn (Finset.erase_subset t₀ L)).obj
            ((kpLeviInduction.{u, u} σ D hn (Finset.empty_subset L)).obj τ)).representation
              ⟨sectionMap σ (diagonalUnits (d ^ n)),
                sectionMap_diagonalUnits_mem_kpStandardLevi σ (L.erase t₀) _⟩ x - c₀ • x ∉
            (s.subrepresentation ⟨j, by omega⟩).toSubmodule) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have hIK : (∅ : Finset (Fin (r - 1))) ⊆ L := Finset.empty_subset L
  have hJK : L.erase t₀ ⊆ L := Finset.erase_subset t₀ L
  let levi := kpStandardLevi σ
  let parabolic := kpStandardParabolic σ
  let unipotent := kpStandardUnipotent σ D hn
  let leviEquiv {A B : Finset (Fin (r - 1))} (h : A ⊆ B) :=
    Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ h)
  obtain ⟨hA₁, hA₂, hA₃, hA₄⟩ := kpStandardLevi_topology σ D hn L
  have hLc : IsClosed ((((levi (L.erase t₀)).subgroupOf (levi L))) : Set (levi L)) :=
    (kpStandardLevi_isClosed σ D hn _).preimage continuous_subtype_val
  have : LocallyCompactSpace ((levi (L.erase t₀)).subgroupOf (levi L)) := hLc.locallyCompactSpace
  let dP := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let dQ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK
  have hU : IsClosed (((unipotent ∅).subgroupOf (levi L)) : Set (levi L)) :=
    (kpStandardUnipotent_isClosed σ D hn ∅).preimage continuous_subtype_val
  have hV : IsClosed (((unipotent (L.erase t₀)).subgroupOf (levi L)) : Set (levi L)) :=
    (kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val
  have hP := kpStandardParabolic_subgroupOf_isClosed σ D hn ∅ L
  have hQ := kpStandardParabolic_subgroupOf_isClosed σ D hn (L.erase t₀) L
  have hp := continuous_kpStandardProjection_subgroupOf σ D hn hIK
  have hq := continuous_kpStandardProjection_subgroupOf σ D hn hJK
  have hUc := kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn ∅ L
  have hVc := Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ hQ
    (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn (L.erase t₀) L)
  have : CompactSpace (Induction.LeftQuotient ((parabolic ∅).subgroupOf (levi L))) :=
    kpStandardParabolic_subgroupOf_compactQuotient σ D hn hIK
  obtain ⟨m, e, t, ht, hinit, hcons⟩ := exists_kpLevi_chainOrderedDoubleCosets σ D hn L t₀ hlast
  let X := (SmoothRep.pullbackFunctor (leviEquiv hIK)).obj τ
  let s₀ := (Aubert.General.jacquetSupportFiltration.{u, u} dP hU dQ hV t).atObject X
  let f := (leviEquiv hJK).symm.toMonoidHom
  let s : ObjectRepFiltration ((kpLeviJacquet.{u, u} σ D hn hJK).obj
      ((kpLeviInduction.{u, u} σ D hn hIK).obj τ)).obj m := s₀.comp f
  have hblocks : ∀ w : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L,
      BlocksInto ∅ (L.erase t₀) w.val := by
    intro w a b hab
    rw [kpBlock_empty_injective hab]
  refine ⟨m, s, ?_, ?_⟩
  · -- the grades, as for surviving orbits
    intro i
    have hs := hblocks (e i)
    refine ⟨e i, hs, ?_⟩
    have hBJ := conjugateRoots_subset hs
    let dR := kpLevi_nestedSemidirectDecomposition σ D hn hJK hBJ
    have hU₁ : IsClosed ((((unipotent (conjugateRoots ∅ (e i).val)).subgroupOf (levi L)).subgroupOf
        ((levi (L.erase t₀)).subgroupOf (levi L))) : Set ((levi (L.erase t₀)).subgroupOf (levi L))) :=
      ((kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val).preimage
        continuous_subtype_val
    have : CompactSpace (Induction.LeftQuotient
        (((parabolic (conjugateRoots ∅ (e i).val)).subgroupOf (levi L)).subgroupOf
          ((levi (L.erase t₀)).subgroupOf (levi L)))) :=
      kpLevi_nestedParabolic_compactQuotient σ D hn hJK hBJ
    have hc := kpLeviSurvivorLeviEquiv_val σ D hIK hJK (e i) hs
    obtain ⟨φ⟩ := graded_normalizedInduction_iso_of_representative' dP hU hp hUc dQ hV hq hP hQ
      hVc dR hU₁ t i _ (ht i)
      (kpLeviRepresentative_parabolic_iff σ (e i) hs)
      (kpLeviRepresentative_projection_mem σ D hn hJK (e i))
      (kpLeviRepresentative_conj_radical σ D hn (e i) hs)
      (kpLeviSurvivorLeviEquiv σ D hIK hJK (e i) hs) hc
      (kpLeviRepresentative_conj_conjugateRoots σ D hn (e i) hs)
      (kpLevi_survivorModulusBalance σ D hn hJK (e i) hs dP dQ dR hU hV hP hU₁ _ hc) X
    refine ⟨SmoothRep.mkIso ?_ ≪≫ kpLevi_survivorInductionIso σ D hn hIK hJK (e i) hs dR hU₁ τ⟩
    exact (ObjectRepFiltration.compGradedEquiv s₀ f i).trans
      (SmoothRep.pullbackEquiv (leviEquiv hJK).symm (Representation.equivOfIso φ))
  · intro c₀ j hj
    set k := rootHigh t₀ with hk
    -- the positions of the orbits `j` and `j + 1`
    set p := ((e ⟨j, by omega⟩).val⁻¹ k).val with hpdef
    have hp1 : ((e ⟨j + 1, by omega⟩).val⁻¹ k).val = p + 1 :=
      hcons ⟨j, by omega⟩ ⟨j + 1, by omega⟩ rfl
    have hblockpos : ∀ i, kpBlock L ((e i).val⁻¹ k) = kpBlock L k :=
      fun i => kpBlock_inv_apply_eq L (e i).property.2 k
    have hle_k : ∀ x : Fin r, kpBlock L x = kpBlock L k → x.val ≤ k.val := by
      intro x hx
      by_contra hxk
      push Not at hxk
      have hr : t₀.val + 1 < r - 1 := by have := x.isLt; change t₀.val + 1 < x.val at hxk; omega
      exact hlast ⟨t₀.val + 1, hr⟩ rfl ((kpBlock_eq_iff_of_le L (le_of_lt hxk)).mp hx.symm
        ⟨t₀.val + 1, hr⟩ (by change t₀.val + 1 ≤ t₀.val + 1; omega) hxk)
    have hpk : p + 1 ≤ k.val := by
      rw [← hp1]
      exact hle_k _ (hblockpos _)
    have hpB : ∀ x : Fin r, (x.val = p ∨ x.val = p + 1) → kpBlock L x = kpBlock L k := by
      rintro x (hx | hx)
      · rw [show x = (e ⟨j, by omega⟩).val⁻¹ k from Fin.ext hx]
        exact hblockpos _
      · rw [show x = (e ⟨j + 1, by omega⟩).val⁻¹ k from Fin.ext (hx.trans hp1.symm)]
        exact hblockpos _
    -- the `(B̃, P̃_{t₀})`-orbits and an adjacent orbit
    have hT : ({t₀} : Finset (Fin (r - 1))) ⊆ L := Finset.singleton_subset_iff.mpr ht₀
    obtain ⟨m₂, e₂, t₂, ht₂⟩ := exists_kpLevi_orderedDoubleCosets σ D hn hIK hT
    obtain ⟨i₂, hi₂⟩ := exists_kpLevi_adjacentOrbit σ D L t₀ hlast ht₀ p hpk hpB t₂
    have horb_up : Geometric.cosetOrbit ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((kpStandardParabolic σ {t₀}).subgroupOf (kpStandardLevi σ L)) (t₂.representative i₂) ⊆
        t.initialOrbits ⟨j + 2, by omega⟩ := by
      intro x hx
      by_cases hjm : j + 2 < m
      · have hp2 : ((e ⟨j + 2, hjm⟩).val⁻¹ k).val = p + 2 := by
          rw [hcons ⟨j + 1, by omega⟩ ⟨j + 2, hjm⟩ rfl, hp1]
        have h := hinit ⟨j + 2, hjm⟩
        change x ∈ t.initialOrbits (⟨j + 2, hjm⟩ : Fin m).castSucc
        rw [h, hp2]
        exact (hi₂ x hx).1
      · have hlast' : (⟨j + 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
          simp only [Fin.val_last]; omega)
        rw [hlast', t.initialOrbits_top]
        trivial
    have horb_low : ∀ x ∈ Geometric.cosetOrbit
        ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((kpStandardParabolic σ {t₀}).subgroupOf (kpStandardLevi σ L)) (t₂.representative i₂),
        x ∉ t.initialOrbits ⟨j, by omega⟩ := by
      intro x hx
      have h := hinit ⟨j, by omega⟩
      change x ∉ t.initialOrbits (⟨j, by omega⟩ : Fin m).castSucc
      rw [h]
      exact (hi₂ x hx).2
    -- the decomposition `P̃_{t₀} ∩ M̃_L = (M̃_{t₀} ∩ M̃_L) ⋉ (Ũ_{t₀} ∩ M̃_L)`
    let dQ₂ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hT
    have hV₂ : IsClosed (((unipotent {t₀}).subgroupOf (levi L)) : Set (levi L)) :=
      (kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val
    have hQ₂ := kpStandardParabolic_subgroupOf_isClosed σ D hn {t₀} L
    have hq₂ := continuous_kpStandardProjection_subgroupOf σ D hn hT
    have hV₂c := Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ hQ₂
      (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn {t₀} L)
    have hL₂c : IsClosed ((((levi {t₀}).subgroupOf (levi L))) : Set (levi L)) :=
      (kpStandardLevi_isClosed σ D hn _).preimage continuous_subtype_val
    have : LocallyCompactSpace ((levi {t₀}).subgroupOf (levi L)) := hL₂c.locallyCompactSpace
    -- the surviving orbit of `w`
    set w := e₂ i₂ with hw
    have hs : BlocksInto ∅ {t₀} w.val := by
      intro a b hab
      rw [kpBlock_empty_injective hab]
    have hBt := conjugateRoots_subset hs
    have hB : conjugateRoots ∅ w.val = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c' hc'
      rw [mem_conjugateRoots] at hc'
      have h1 := w.val⁻¹.injective (kpBlock_empty_injective hc')
      have := congrArg Fin.val h1
      simp [rootLow, rootHigh] at this
    let dR := kpLevi_nestedSemidirectDecomposition σ D hn hT hBt
    have hU₁ : IsClosed ((((unipotent (conjugateRoots ∅ w.val)).subgroupOf (levi L)).subgroupOf
        ((levi {t₀}).subgroupOf (levi L))) : Set ((levi {t₀}).subgroupOf (levi L))) :=
      ((kpStandardUnipotent_isClosed σ D hn _).preimage continuous_subtype_val).preimage
        continuous_subtype_val
    have : CompactSpace (Induction.LeftQuotient
        (((parabolic (conjugateRoots ∅ w.val)).subgroupOf (levi L)).subgroupOf
          ((levi {t₀}).subgroupOf (levi L)))) :=
      kpLevi_nestedParabolic_compactQuotient σ D hn hT hBt
    have hc := kpLeviSurvivorLeviEquiv_val σ D hIK hT w hs
    obtain ⟨φ⟩ := orbitPiece_normalizedInduction_iso_of_representative dP hU hp hUc dQ₂ hV₂ hq₂
      hP hQ₂ hV₂c dR hU₁ (t₂.representative i₂) _ (ht₂ i₂)
      (kpLeviRepresentative_parabolic_iff σ w hs)
      (kpLeviRepresentative_projection_mem σ D hn hT w)
      (kpLeviRepresentative_conj_radical σ D hn w hs)
      (kpLeviSurvivorLeviEquiv σ D hIK hT w hs) hc
      (kpLeviRepresentative_conj_conjugateRoots σ D hn w hs)
      (kpLevi_survivorModulusBalance σ D hn hT w hs dP dQ₂ dR hU hV₂ hP hU₁ _ hc) X
    let ψ := kpLevi_survivorInductionIso σ D hn hIK hT w hs dR hU₁ τ
    -- the power section in the various Levis
    let zL : levi L := ⟨sectionMap σ (diagonalUnits (d ^ n)),
      sectionMap_diagonalUnits_mem_kpStandardLevi σ L _⟩
    let z₁ : (levi (L.erase t₀)).subgroupOf (levi L) :=
      ⟨zL, sectionMap_diagonalUnits_mem_kpStandardLevi σ (L.erase t₀) _⟩
    let z₂ : (levi {t₀}).subgroupOf (levi L) :=
      ⟨zL, sectionMap_diagonalUnits_mem_kpStandardLevi σ {t₀} _⟩
    have hzP : (z₂ : levi L) ∈ (parabolic ∅).subgroupOf (levi L) :=
      mem_kpStandardParabolic_empty_of_projection σ
        (NormalizedTwoCocycle.Extension.projection_sectionMap σ _)
    have hUP : (unipotent ∅).subgroupOf (levi L) ≤ (parabolic ∅).subgroupOf (levi L) :=
      dP.unipotent_le
    have hPQ₂ : (parabolic ∅).subgroupOf (levi L) ≤ (parabolic {t₀}).subgroupOf (levi L) :=
      fun x hx => kpStandardParabolic_mono σ (Finset.empty_subset _) hx
    have hPQ : (parabolic ∅).subgroupOf (levi L) ≤ (parabolic (L.erase t₀)).subgroupOf (levi L) :=
      fun x hx => kpStandardParabolic_mono σ (Finset.empty_subset _) hx
    have hVU : (unipotent (L.erase t₀)).subgroupOf (levi L) ≤ (unipotent ∅).subgroupOf (levi L) :=
      fun x hx => kpStandardUnipotent_anti σ D hn (Finset.empty_subset _) hx
    have hV₂U : (unipotent {t₀}).subgroupOf (levi L) ≤ (unipotent ∅).subgroupOf (levi L) :=
      fun x hx => kpStandardUnipotent_anti σ D hn (Finset.empty_subset _) hx
    have hUcP := Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ hP hUc
    have hUL₂ := Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ hL₂c hUc
    obtain ⟨x, hx, hxN⟩ := Aubert.General.exists_not_mem_step_of_not_relation dP hU hp dQ₂ hV₂ hP
      hQ₂ hUcP hUP hPQ₂ dQ hV hVU hPQ t j hj t₂ i₂ horb_up horb_low
      (Aubert.General.exists_mul_of_semidirect dQ₂ (hUP.trans hPQ₂) hV₂U)
      (fun l hl => Aubert.General.parabolicInverseHalfCharacter_eq_one dQ₂ hV₂ hUL₂ l hl)
      X z₁ z₂ rfl hzP (by
        rintro hκ
        obtain ⟨κ, hκ1⟩ := Jacquet.Localization.exists_sub_mem_relations_of_iso φ _ z₂ hκ
        apply kpRankOne_conj_not_relation σ hn D t₀ H c hA hσ hskew hrad ε hε hB hBt
          (projection_kpPermutationLift σ w.val) (kpLeviRepresentative_conjugation σ w hs) τ hgen χ
          hχ (hχL w.val w.property.2) hroot η hη d hd
        apply Jacquet.Localization.exists_sub_mem_relations_of_iso (SmoothRep.toRep.mapIso ψ) _ _
        refine ⟨κ, fun y => ?_⟩
        have h2 := hκ1 y
        refine Jacquet.Localization.relations_le_relations_comp
          (Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hT)).symm.toMonoidHom _
          _ _ ?_ h2
        intro k hk
        refine ⟨Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hT) k, hk, ?_⟩
        exact (Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hT)).symm_apply_apply
          k) c₀
    exact ⟨x, hx, hxN⟩

end RankOneRelation

end Langlands.KazhdanPatterson
