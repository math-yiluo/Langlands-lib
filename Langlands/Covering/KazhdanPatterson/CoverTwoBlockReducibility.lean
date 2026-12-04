import Langlands.Covering.KazhdanPatterson.CoverTwoBlockHermitian
import Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryProof
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Clifford.Twist
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport

/-! # Reducibility of a two-block induction on a cover (Renard VII.1.3)

Let `ρ` be an irreducible cuspidal representation of the two-block covered Levi `M̃_I`,
`I = univ.erase a`, of a central cover of `GL_{s+1}(F)`. Let `χ_α` be a real block determinant
character with `(a + 1) α₁ + (s - a) α₂ = 0` such that `ρ₀ = ρ ⊗ χ_α` has a unitary central
character, so that `ρ = ρ₀ ⊗ χ_α⁻¹`. Let `ϖ` be a uniformizing element with `ϖ ^ n ≠ 1` and
`0 < |ϖ ^ n| < 1`. If the induction `i(ρ)` is reducible, the two blocks have the same size, and
some `g` of the cover normalizing `M̃_I` without lying in it carries `ρ` to a real block
determinant twist of itself (`kpTwoBlock_reducible_core`).

If `α₁ ≠ 0`, the induction has length two and a strictly contracting constituent, which is
unitarizable by Casselman's criterion. The Hermitian exchange for `ρ = ρ₀ ⊗ χ_α⁻¹` and the
geometric lemma then give, for some `g` projecting to a permutation matrix and normalizing `M̃_I`,
`ᵍ(ρ χ_α²) ≅ ρ` or `ᵍρ ≅ ρ χ_α²`. If `α = 0`, `ρ` itself has a unitary central character and is
unitarizable, `i(ρ)` is semisimple and has a non-scalar endomorphism, which forces `ᵍρ ≅ ρ` for
some `g` outside `M̃_I`.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (permutation)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

section WeylIntertwiners

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The geometric-lemma filtration of `r^K_I i^K_I ρ'`, with the conjugating elements of the
pieces that admit intertwiners to `ρ` projecting to permutation matrices. -/
theorem exists_kpLeviInduction_jacquet_filtration_weyl {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K)
    (ρ ρ' : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hρ' : letI : TopologicalSpace σ.Extension := D.topology
      ρ'.IsIrreducible)
    (hc' : IsKPStandardCuspidal σ D hn I ρ') :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (s : ObjectRepFiltration
        ((kpLeviJacquet.{u, u} σ D hn hIK).obj
          ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ')).obj m)
      (full : Finset (Fin m)) (g : Fin m → σ.Extension),
      (∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation ≤ 1) ∧
      (∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation ≠ 0 →
        j ∈ full ∧ g j ∈ kpStandardLevi σ K ∧ KPWeylAssociate σ I I (g j) ∧
          ∃ hg : ∀ x : σ.Extension,
              x ∈ kpStandardLevi σ I ↔ (g j)⁻¹ * x * g j ∈ kpStandardLevi σ I,
            Nonempty ((conjugationFunctor (g j) hg).obj ρ' ≅ ρ)) ∧
      (∀ j ∈ full, ∀ j' ∈ full, (g j)⁻¹ * g j' ∈ kpStandardLevi σ I → j = j') := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨m, s, full, g, hfull, hnon, hdist, -⟩ :=
    kpLeviCuspidalGeometricLemma F r n σ D hn I I K hIK hIK ρ' hc'
  refine ⟨m, s, full, g, fun j => ?_, fun j hj => ?_, hdist⟩
  · by_cases hjf : j ∈ full
    · obtain ⟨-, -, hg, ⟨φ⟩⟩ := hfull j hjf
      change HomSpace.length (s.smoothGradedObject j).representation ρ.representation ≤ 1
      rw [HomSpace.length_congr_left ρ.representation (SmoothRep.equivOfIso φ)]
      exact kpLevi_length_hom_le_one σ D hn I _ ρ
        ((isIrreducible_conjugationFunctor_obj_iff _ hg ρ').mpr hρ') hρ
    · rcases hnon j hjf with hs | ⟨J', hJ', hcard, -⟩
      · have : Subsingleton ↑(s.gradedRepresentation j) := hs
        rw [length_hom_eq_zero_of_subsingleton]
        exact zero_le_one
      · exact absurd hcard (Finset.card_lt_card hJ').ne
  · by_cases hjf : j ∈ full
    · obtain ⟨hgK, hw, hg, ⟨φ⟩⟩ := hfull j hjf
      refine ⟨hjf, hgK, hw, hg, ?_⟩
      by_contra hne
      apply hj
      change HomSpace.length (s.smoothGradedObject j).representation ρ.representation = 0
      rw [HomSpace.length_congr_left ρ.representation (SmoothRep.equivOfIso φ)]
      have : ((conjugationFunctor (g j) hg).obj ρ').representation.IsIrreducible :=
        (isIrreducible_conjugationFunctor_obj_iff _ hg ρ').mpr hρ'
      have : ρ.representation.IsIrreducible := hρ
      exact Schur.length_hom_eq_zero_of_not_equiv _ _
        (fun ⟨e⟩ => hne ⟨SmoothRep.mkIso e⟩)
    · exfalso
      apply hj
      rcases hnon j hjf with hs | ⟨J', hJ', hcard, -⟩
      · have : Subsingleton ↑(s.gradedRepresentation j) := hs
        exact length_hom_eq_zero_of_subsingleton _ _
      · exact absurd hcard (Finset.card_lt_card hJ').ne

/-- A nonzero intertwiner `i^K_I ρ' → i^K_I ρ` between inductions of irreducible
representations of `M̃_I`, with `ρ'` cuspidal, forces an element `g ∈ M̃_K` projecting to a
permutation matrix, normalizing `M̃_I`, with `ᵍρ' ≅ ρ`. -/
theorem exists_weyl_conjugate_iso_of_kpLeviInduction_hom_ne_zero
    {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ ρ' : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hρ' : letI : TopologicalSpace σ.Extension := D.topology
      ρ'.IsIrreducible)
    (hc' : IsKPStandardCuspidal σ D hn I ρ')
    (f : letI : TopologicalSpace σ.Extension := D.topology
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ').representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation)
    (hf : f ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I g ∧ ∃ hg : ∀ x : σ.Extension,
        x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
      Nonempty ((conjugationFunctor g hg).obj ρ' ≅ ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨m, s, full, g, -, hpos, -⟩ :=
    exists_kpLeviInduction_jacquet_filtration_weyl σ D hn hIK ρ ρ' hρ hρ' hc'
  let φ := kpLeviInductionHomEquiv σ D hn hIK _ ρ f
  have hφ : φ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hf
  by_contra hcon
  have hzero : ∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation = 0 := by
    intro j
    by_contra hj
    obtain ⟨-, hgK, hw, hg, hiso⟩ := hpos j hj
    exact hcon ⟨g j, hgK, hw, hg, hiso⟩
  have hle := HomSpace.length_le_sum s ρ.representation
  simp only [hzero, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
  have : Subsingleton (((kpLeviJacquet.{u, u} σ D hn hIK).obj
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ')).representation.IntertwiningMap
        ρ.representation) := Module.length_eq_zero_iff.mp hle
  exact hφ (Subsingleton.elim _ _)

/-- If every element of `M̃_K` projecting to a permutation matrix, normalizing `M̃_I` and fixing
the class of the irreducible cuspidal `ρ` lies in `M̃_I`, then every endomorphism of `i^K_I ρ`
is scalar. -/
theorem kpLeviInduction_endomorphism_eq_smul_id_of_weyl {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I ρ)
    (hnorm : letI : TopologicalSpace σ.Extension := D.topology
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I g → ∀ hg : ∀ x : σ.Extension,
        x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
        Nonempty ((conjugationFunctor g hg).obj ρ ≅ ρ) → g ∈ kpStandardLevi σ I)
    (f : letI : TopologicalSpace σ.Extension := D.topology
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation) :
    ∃ c : ℂ, f = c • Representation.IntertwiningMap.id _ := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨m, s, full, g, hle1, hpos, hdist⟩ :=
    exists_kpLeviInduction_jacquet_filtration_weyl σ D hn hIK ρ ρ hρ hρ hc
  let S := full.filter fun j => g j ∈ kpStandardLevi σ I
  have hS : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j hj j' hj' => ?_
    simp only [S, Finset.mem_filter] at hj hj'
    exact hdist j hj.1 j' hj'.1 ((kpStandardLevi σ I).mul_mem
      ((kpStandardLevi σ I).inv_mem hj.2) hj'.2)
  have hout : ∀ j, j ∉ S →
      HomSpace.length (s.gradedRepresentation j).ρ ρ.representation = 0 := by
    intro j hj
    by_contra hne
    obtain ⟨hjf, hgK, hw, hg, hiso⟩ := hpos j hne
    exact hj (Finset.mem_filter.mpr ⟨hjf, hnorm (g j) hgK hw hg hiso⟩)
  have hlen : HomSpace.length
      ((kpLeviJacquet.{u, u} σ D hn hIK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).representation ρ.representation ≤ 1 := by
    by_cases hm : Nonempty (Fin m)
    swap
    · have hle := HomSpace.length_le_sum s ρ.representation
      rw [not_nonempty_iff] at hm
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hle
      exact hle.trans zero_le_one
    obtain ⟨j₀, hj₀⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
    refine (HomSpace.length_le_of_single_piece s ρ.representation j₀ fun j hj => ?_).trans
      (hle1 j₀)
    exact hout j fun hjS => hj (Finset.mem_singleton.mp (hj₀ hjS))
  have hend : HomSpace.length ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation ≤ 1 := by
    rw [HomSpace.length, (kpLeviInductionHomEquiv σ D hn hIK _ ρ).length_eq]
    exact hlen
  by_cases hid : Representation.IntertwiningMap.id
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v = 0 := congrArg (fun t => t.toLinearMap v) hid
    simp [hv]
  · exact HomSpace.exists_smul_eq_of_length_le_one _ _ hend _ f hid

end WeylIntertwiners

section Normalizer

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))

/-- **Equal blocks.** If an element of the cover projecting to a permutation matrix normalizes
the covered two-block Levi `M̃_I`, `I = univ.erase a`, without lying in it, then the two blocks
have the same size `a + 1 = s - a`. -/
theorem size_eq_of_weyl_normalizer {ϖ : Fˣ} (hϖ : ϖ ^ n ≠ 1) (a : Fin s) {g : σ.Extension}
    (hw : KPWeylAssociate σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))
      (Finset.univ.erase a) g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase a) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a))
    (hgI : g ∉ kpStandardLevi σ (Finset.univ.erase a)) :
    a.val + 1 = s - a.val := by
  obtain ⟨w, hw⟩ := hw
  rcases fundamentalDiagonal_conj_cases σ ϖ hϖ a a hw hg with ⟨-, hk⟩ | ⟨h, -⟩
  · exfalso
    apply hgI
    have h1 : projection σ (1 : σ.Extension) = permutation (s + 1) F 1 := by
      rw [map_one, map_one]
    have hm := inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal σ ϖ a a
      (fundamentalDiagonal (n := n) ϖ a) (fundamentalDiagonal_separates ϖ hϖ a) hw h1 hk
      (fun k => rfl)
    rw [mul_one] at hm
    simpa using (kpStandardLevi σ _).inv_mem hm
  · exact h

end Normalizer

section Wrapper

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The underlying map of an isomorphism of smooth representations is injective. -/
theorem smoothRep_iso_hom_injective {G : Type u} [Group G] [TopologicalSpace G]
    {A B : SmoothRep.{0, u, u} ℂ G} (φ : A ≅ B) : Function.Injective (SmoothRep.hom φ.hom) := by
  intro x y h
  have h' := congrArg (SmoothRep.hom φ.inv) h
  change SmoothRep.hom (φ.hom ≫ φ.inv) x = SmoothRep.hom (φ.hom ≫ φ.inv) y at h'
  rwa [φ.hom_inv_id] at h'

/-- The underlying map of an isomorphism of smooth representations is surjective. -/
theorem smoothRep_iso_hom_surjective {G : Type u} [Group G] [TopologicalSpace G]
    {A B : SmoothRep.{0, u, u} ℂ G} (φ : A ≅ B) : Function.Surjective (SmoothRep.hom φ.hom) := by
  intro y
  refine ⟨SmoothRep.hom φ.inv y, ?_⟩
  change SmoothRep.hom (φ.inv ≫ φ.hom) y = y
  rw [φ.inv_hom_id]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The Hermitian exchange on the covered Levi of all simple roots.** Let `ϖ` be a uniformizing
element, `ρ` an irreducible cuspidal representation of `M̃_I`, and `χ` a smooth real-valued
character of `M̃_I`, trivial on the center of the cover and on the radicals of the proper standard
parabolic subgroups of `M̃_I`, such that `ρ ⊗ χ` has a unitary central character. Let `Y` be an
irreducible representation of `M̃_univ` whose covered-Levi Jacquet modules along the maximal
standard parabolics have only eigenvalues of norm `< 1` at the elements `z_b`. If `Y` is a
subrepresentation of `i(ρ)`, there is a nonzero intertwiner `i(ρ χ²) → i(ρ)`; if `Y` is a
quotient of `i(ρ)`, there is a nonzero intertwiner `i(ρ) → i(ρ χ²)`. This is
`kp_hermitian_exchange` read on `M̃_univ`. -/
theorem kp_hermitian_exchange_levi {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (I : Finset (Fin (s + 1 - 1)))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I ρ)
    (χ : kpStandardLevi σ I →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      IsOpen (χ.ker : Set (kpStandardLevi σ I)))
    (hreal : ∀ m, starRingEnd ℂ (χ m : ℂ) = χ m)
    (hZ : ∀ z : Subgroup.center σ.Extension,
      χ ⟨z, center_le_leviPreimage (kpRootShape (s + 1) I) σ z.2⟩ = 1)
    (hχU : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (J : Finset (Fin (s + 1 - 1))), J ⊂ I → ∀ x : kpStandardLevi σ I,
        (x : σ.Extension) ∈ kpStandardUnipotent σ D hn J → χ x = 1)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter (ρ.twist χ hχ).representation)
    (Y : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hY : letI : TopologicalSpace σ.Extension := D.topology; Y.IsIrreducible)
    (hexp : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (b : Fin s) (e : ℂ)
        (v : (kpLeviJacquet.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y),
        v ≠ 0 → ((kpLeviJacquet.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y).representation
            (kpFundamentalCentralLevi σ ϖ b) v = e • v → ‖e‖ < 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((∃ f : Y ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ,
        Function.Injective (SmoothRep.hom f)) →
      ∃ f : (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
          ((ρ.twist χ hχ).twist χ hχ) ⟶
        (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ,
        ∃ x, SmoothRep.hom f x ≠ 0) ∧
    ((∃ f : (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ ⟶ Y,
        Function.Surjective (SmoothRep.hom f)) →
      ∃ f : (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ ⟶
        (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
          ((ρ.twist χ hχ).twist χ hχ),
        ∃ x, SmoothRep.hom f x ≠ 0) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let e := kpWholeLeviEquiv σ D
  let X := SmoothRep.pullback e.symm Y
  let φ : SmoothRep.pullback e X ≅ Y := SmoothRep.pullbackSymmIso e.symm Y
  have hX : X.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff Y.representation e.symm).mpr hY
  have hexpX : KPStrictJacquetExponents σ D hn ϖ X := by
    apply kpStrictJacquetExponents_of_levi_eigen
    intro b ev w hw hwe
    let ψ := (kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).mapIso φ
    apply hexp b ev (SmoothRep.hom ψ.hom w)
    · intro h
      apply hw
      apply smoothRep_iso_hom_injective ψ
      rw [h, map_zero]
    · have h1 := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom ψ.hom)
        (kpFundamentalCentralLevi σ ϖ b) w
      rw [hwe, map_smul] at h1
      exact h1.symm
  have H := kp_hermitian_exchange σ D hn hϖ I ρ hρ hc χ hχ hreal hZ hχU c X hX hexpX
  let ρ' := (ρ.twist χ hχ).twist χ hχ
  let ι := kpCoverInductionWholeLeviIso σ D hn I ρ
  let ι' := kpCoverInductionWholeLeviIso σ D hn I ρ'
  constructor
  · rintro ⟨f, hf⟩
    let f' : X ⟶ (kpCoverInduction σ D hn I).obj ρ :=
      (SmoothRep.pullbackFunctor e.symm).map (f ≫ ι.inv) ≫
        (SmoothRep.pullbackSymmIso e ((kpCoverInduction σ D hn I).obj ρ)).hom
    have hf' : Function.Injective (SmoothRep.hom f') := by
      intro x y hxy
      apply hf
      apply smoothRep_iso_hom_injective ι.symm
      exact hxy
    obtain ⟨g, x, hx⟩ := H.1 ⟨f', hf'⟩
    refine ⟨ι'.inv ≫ (SmoothRep.pullbackFunctor e).map g ≫ φ.hom ≫ f,
      SmoothRep.hom ι'.hom x, ?_⟩
    intro h0
    apply hx
    have h1 : SmoothRep.hom ι'.inv (SmoothRep.hom ι'.hom x) = x := by
      change SmoothRep.hom (ι'.hom ≫ ι'.inv) x = x
      rw [ι'.hom_inv_id]
      rfl
    have h2 : SmoothRep.hom f (SmoothRep.hom φ.hom (SmoothRep.hom g x)) = 0 := by
      rw [← h1]
      exact h0
    have h3 := hf (h2.trans (map_zero _).symm)
    exact smoothRep_iso_hom_injective φ (h3.trans (map_zero _).symm)
  · rintro ⟨f, hf⟩
    let f' : (kpCoverInduction σ D hn I).obj ρ ⟶ X :=
      (SmoothRep.pullbackSymmIso e ((kpCoverInduction σ D hn I).obj ρ)).inv ≫
        (SmoothRep.pullbackFunctor e.symm).map (ι.hom ≫ f)
    have hf' : Function.Surjective (SmoothRep.hom f') := by
      intro y
      obtain ⟨z, hz⟩ := hf y
      obtain ⟨t, ht⟩ := smoothRep_iso_hom_surjective ι z
      refine ⟨t, ?_⟩
      change SmoothRep.hom f (SmoothRep.hom ι.hom t) = y
      rw [ht, hz]
    obtain ⟨g, x, hx⟩ := H.2 ⟨f', hf'⟩
    obtain ⟨y, hy⟩ := hf (SmoothRep.hom φ.hom x)
    refine ⟨f ≫ φ.inv ≫ (SmoothRep.pullbackFunctor e).map g ≫ ι'.hom, y, ?_⟩
    intro h0
    apply hx
    have h1 : SmoothRep.hom φ.inv (SmoothRep.hom f y) = x := by
      rw [hy]
      change SmoothRep.hom (φ.hom ≫ φ.inv) x = x
      rw [φ.hom_inv_id]
      rfl
    have h2 : SmoothRep.hom ι'.hom (SmoothRep.hom g x) = 0 := by
      rw [← h1]
      exact h0
    exact smoothRep_iso_hom_injective ι' (h2.trans (map_zero _).symm)

end Wrapper

section RealPowerAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type*} [CommGroup A] {r : ℕ}
  (B : GeneralLinear.BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- `χ_{α + β} = χ_α χ_β`. -/
theorem coveredLeviBlockRealPowerCharacter_add (α β : Fin B.length → ℝ) :
    coveredLeviBlockRealPowerCharacter B σ (α + β) =
      coveredLeviBlockRealPowerCharacter B σ α * coveredLeviBlockRealPowerCharacter B σ β := by
  simp only [coveredLeviBlockRealPowerCharacter, Pi.add_apply, kpRealPowerCharacter_add,
    Finset.prod_mul_distrib]

/-- The real block determinant characters take real values. -/
theorem conj_coveredLeviBlockRealPowerCharacter (α : Fin B.length → ℝ) (x : leviPreimage B σ) :
    starRingEnd ℂ (coveredLeviBlockRealPowerCharacter B σ α x : ℂ) =
      coveredLeviBlockRealPowerCharacter B σ α x := by
  rw [coe_coveredLeviBlockRealPowerCharacter, Complex.conj_ofReal]

/-- `χ_0 = 1`. -/
theorem coveredLeviBlockRealPowerCharacter_zero :
    coveredLeviBlockRealPowerCharacter B σ 0 = 1 := by
  simp only [coveredLeviBlockRealPowerCharacter, Pi.zero_apply, kpRealPowerCharacter_zero,
    Finset.prod_const_one]

/-- `χ_{-2α}(x) = χ_α(x)⁻²`. -/
theorem coveredLeviBlockRealPowerCharacter_neg_add_self (α : Fin B.length → ℝ)
    (x : leviPreimage B σ) :
    coveredLeviBlockRealPowerCharacter B σ (-(α + α)) x =
      (coveredLeviBlockRealPowerCharacter B σ α x)⁻¹ *
        (coveredLeviBlockRealPowerCharacter B σ α x)⁻¹ := by
  have h : coveredLeviBlockRealPowerCharacter B σ (-(α + α)) *
      (coveredLeviBlockRealPowerCharacter B σ α * coveredLeviBlockRealPowerCharacter B σ α) = 1 := by
    rw [← coveredLeviBlockRealPowerCharacter_add, ← coveredLeviBlockRealPowerCharacter_add,
      neg_add_cancel, coveredLeviBlockRealPowerCharacter_zero]
  have hx := congrArg (fun φ : leviPreimage B σ →* ℂˣ => φ x) h
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply] at hx
  rw [← mul_inv, eq_inv_iff_mul_eq_one]
  exact hx

end RealPowerAlgebra

section MaximalShapeSums

variable {s : ℕ}

/-- The shape of `a` has only its first and its second block. -/
theorem maximalShape_index_cases (a : Fin s) (i : Fin (maximalShape a).length) :
    i = maximalShapeFirst a ∨ i = maximalShapeSecond a := by
  have hi : i.val < 2 := maximalShape_length a ▸ i.isLt
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by change i.val = 1; omega))

/-- The first block of the shape of `a` has size `a + 1`. -/
theorem size_maximalShapeFirst (a : Fin s) :
    (maximalShape a).size (maximalShapeFirst a) = a.val + 1 := by
  rw [size_maximalShape]
  simp [maximalShapeFirst]

/-- The second block of the shape of `a` has size `s - a`. -/
theorem size_maximalShapeSecond (a : Fin s) :
    (maximalShape a).size (maximalShapeSecond a) = s - a.val := by
  rw [size_maximalShape]
  simp [maximalShapeSecond]

/-- The weighted sum `∑ i, size i * α i` over the two blocks of the shape of `a`. -/
theorem sum_size_maximalShape_mul (a : Fin s) (α : Fin (maximalShape a).length → ℝ) :
    ∑ i, ((maximalShape a).size i : ℝ) * α i =
      ((a.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst a) +
        ((s - a.val : ℕ) : ℝ) * α (maximalShapeSecond a) := by
  rw [Finset.sum_eq_add (maximalShapeFirst a) (maximalShapeSecond a)]
  · rw [size_maximalShapeFirst, size_maximalShapeSecond]
  · intro h
    have := congrArg Fin.val h
    simp [maximalShapeFirst, maximalShapeSecond] at this
  · intro i _ hi
    rcases maximalShape_index_cases a i with h | h
    · exact absurd h hi.1
    · exact absurd h hi.2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

end MaximalShapeSums

section Conjugate

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Subgroup G}

/-- An isomorphism `ᵍ(A ⊗ χ²) ≅ A` gives a linear automorphism `T` of `A` with
`T(A(x) v) = χ(x)⁻² A(g x g⁻¹) T(v)`. -/
theorem exists_linearEquiv_of_conjugate_twist_iso (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M))
    (A : SmoothRep.{0, u, u} ℂ M) (g : G) (hg : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M)
    (Φ : (conjugationFunctor g hg).obj ((A.twist χ hχ).twist χ hχ) ≅ A) :
    ∃ (hg' : ∀ x ∈ M, g * x * g⁻¹ ∈ M) (T : A ≃ₗ[ℂ] A), ∀ (x : M) (v : A),
      T (A.representation x v) = (((χ x)⁻¹ * (χ x)⁻¹ : ℂˣ) : ℂ) •
        A.representation ⟨g * x * g⁻¹, hg' x x.2⟩ (T v) := by
  have hg' : ∀ x ∈ M, g * x * g⁻¹ ∈ M := fun x hx =>
    (hg _).mpr (by rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group])
  let φ := SmoothRep.equivOfIso Φ
  refine ⟨hg', φ.toLinearEquiv, fun x v => ?_⟩
  let y : M := ⟨g * x * g⁻¹, hg' x x.2⟩
  have hy : conjugationEquiv g hg y = x := Subtype.ext (by
    rw [Aubert.General.conjugationEquiv_apply]
    change g⁻¹ * (g * (x : G) * g⁻¹) * g = x
    group)
  have h := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap y v
  rw [Aubert.General.conjugationFunctor_obj_apply, hy] at h
  have h2 : ((A.twist χ hχ).twist χ hχ).representation x v =
      (((χ x) * (χ x) : ℂˣ) : ℂ) • A.representation x v := by
    change ((χ x : ℂˣ) : ℂ) • (((χ x : ℂˣ) : ℂ) • A.representation x v) = _
    rw [smul_smul, Units.val_mul]
  rw [h2] at h
  have h3 := φ.toLinearEquiv.map_smul ((((χ x) * (χ x) : ℂˣ) : ℂ))
    (A.representation x v : (conjugationFunctor g hg).obj ((A.twist χ hχ).twist χ hχ))
  have key : ((((χ x) * (χ x) : ℂˣ) : ℂ)) • φ.toLinearEquiv (A.representation x v) =
      A.representation y (φ.toLinearEquiv v) := h3.symm.trans h
  change φ.toLinearEquiv (A.representation x v) = _ •
    A.representation y (φ.toLinearEquiv v)
  rw [← key, smul_smul, ← Units.val_mul]
  have hc : ((χ x)⁻¹ * (χ x)⁻¹ * (χ x * χ x) : ℂˣ) = 1 := by group
  rw [hc, Units.val_one, one_smul]

/-- An isomorphism `ᵍA ≅ A ⊗ χ²` gives a linear automorphism `T` of `A` with
`T(A(x) v) = χ(x)⁻² A(g⁻¹ x g) T(v)`. -/
theorem exists_linearEquiv_of_conjugate_iso_twist (χ : M →* ℂˣ) (hχ : IsOpen (χ.ker : Set M))
    (A : SmoothRep.{0, u, u} ℂ M) (g : G) (hg : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M)
    (Φ : (conjugationFunctor g hg).obj A ≅ (A.twist χ hχ).twist χ hχ) :
    ∃ (hg' : ∀ x ∈ M, g⁻¹ * x * g⁻¹⁻¹ ∈ M) (T : A ≃ₗ[ℂ] A), ∀ (x : M) (v : A),
      T (A.representation x v) = (((χ x)⁻¹ * (χ x)⁻¹ : ℂˣ) : ℂ) •
        A.representation ⟨g⁻¹ * x * g⁻¹⁻¹, hg' x x.2⟩ (T v) := by
  have hg' : ∀ x ∈ M, g⁻¹ * x * g⁻¹⁻¹ ∈ M := fun x hx => by
    rw [inv_inv]
    exact (hg x).mp hx
  let φ := SmoothRep.equivOfIso Φ
  refine ⟨hg', φ.toLinearEquiv.symm, fun x w => ?_⟩
  let y : M := ⟨g⁻¹ * x * g⁻¹⁻¹, hg' x x.2⟩
  have hy : conjugationEquiv g hg x = y := Subtype.ext (by
    rw [Aubert.General.conjugationEquiv_apply]
    change g⁻¹ * (x : G) * g = g⁻¹ * x * g⁻¹⁻¹
    rw [inv_inv])
  let u : A := φ.toLinearEquiv.symm w
  have h : φ.toLinearEquiv (A.representation y u) =
      ((A.twist χ hχ).twist χ hχ).representation x (φ.toLinearEquiv u) := by
    have h0 := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap x u
    rw [Aubert.General.conjugationFunctor_obj_apply, hy] at h0
    exact h0
  have hw : φ.toLinearEquiv u = w := φ.toLinearEquiv.apply_symm_apply w
  rw [hw] at h
  apply φ.toLinearEquiv.injective
  have h3 := φ.toLinearEquiv.map_smul ((((χ x)⁻¹ * (χ x)⁻¹ : ℂˣ) : ℂ))
    (A.representation y u : (conjugationFunctor g hg).obj A)
  refine (LinearEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ h3.symm)
  rw [h]
  change _ = _ • (((χ x : ℂˣ) : ℂ) • (((χ x : ℂˣ) : ℂ) • A.representation x w))
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
  have hc : ((χ x)⁻¹ * (χ x)⁻¹ * χ x * χ x : ℂˣ) = 1 := by group
  rw [hc, Units.val_one, one_smul]

/-- An isomorphism `ᵍA ≅ A` gives a linear automorphism `T` of `A` with
`T(A(x) v) = A(g x g⁻¹) T(v)`. -/
theorem exists_linearEquiv_of_conjugate_iso (A : SmoothRep.{0, u, u} ℂ M) (g : G)
    (hg : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M) (Φ : (conjugationFunctor g hg).obj A ≅ A) :
    ∃ (hg' : ∀ x ∈ M, g * x * g⁻¹ ∈ M) (T : A ≃ₗ[ℂ] A), ∀ (x : M) (v : A),
      T (A.representation x v) = A.representation ⟨g * x * g⁻¹, hg' x x.2⟩ (T v) := by
  have hg' : ∀ x ∈ M, g * x * g⁻¹ ∈ M := fun x hx =>
    (hg _).mpr (by rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group])
  let φ := SmoothRep.equivOfIso Φ
  refine ⟨hg', φ.toLinearEquiv, fun x v => ?_⟩
  let y : M := ⟨g * x * g⁻¹, hg' x x.2⟩
  have hy : conjugationEquiv g hg y = x := Subtype.ext (by
    rw [Aubert.General.conjugationEquiv_apply]
    change g⁻¹ * (g * (x : G) * g⁻¹) * g = x
    group)
  have h := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap y v
  rw [Aubert.General.conjugationFunctor_obj_apply, hy] at h
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- If a linear automorphism `T` of a nonzero representation `ρ` of `M` satisfies
`T(ρ(x) v) = μ(x) ρ(g x g⁻¹) T(v)`, and some central element `z` of `M` acting by a scalar has
`μ(z) ≠ 1`, then `g ∉ M`. -/
theorem not_mem_of_linearEquiv_conj {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ M V) {g : G} (hg : ∀ x ∈ M, g * x * g⁻¹ ∈ M) (T : V ≃ₗ[ℂ] V)
    (μ : M → ℂ) (hT : ∀ (x : M) (v : V), T (ρ x v) = μ x • ρ ⟨g * x * g⁻¹, hg x x.2⟩ (T v))
    (z : M) (hz : ∀ m : M, z * m = m * z) (c : ℂ) (hc : ∀ v, ρ z v = c • v) (hμ : μ z ≠ 1) :
    g ∉ M := by
  intro hgM
  have hzg : (⟨g * z * g⁻¹, hg z z.2⟩ : M) = z := by
    apply Subtype.ext
    have h := congrArg Subtype.val (hz ⟨g, hgM⟩)
    change (z : G) * g = g * z at h
    change g * (z : G) * g⁻¹ = z
    rw [← h]
    group
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc0 : c ≠ 0 := by
    intro h0
    apply hv
    have h1 : ρ z v = 0 := by rw [hc, h0, zero_smul]
    have h2 : v = ρ z⁻¹ (ρ z v) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [h2, h1, map_zero]
  have hTv : T v ≠ 0 := fun h => hv (T.injective (h.trans (map_zero T).symm))
  have h := hT z v
  rw [hzg, hc, hc, map_smul, smul_smul] at h
  have h' : (c - μ z * c) • T v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with h0 | h0
  · apply hμ
    have h1 : (1 - μ z) * c = 0 := by rw [sub_mul, one_mul]; exact h0
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (sub_eq_zero.mp h2).symm
    · exact absurd h2 hc0
  · exact hTv h0

end Conjugate

section Reducible

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 4000000 in
/-- **The non-unitary case: a Weyl intertwiner.** Let `ϖ` be a uniformizing element with
`ϖ ^ n ≠ 1` and `0 < |ϖ ^ n| < 1`. Let `ρ` be an irreducible cuspidal representation of the
two-block covered Levi `M̃_I`, `I = univ.erase a`, whose real block determinant twist by `α` has
a unitary central character, with `(a + 1) α₁ + (s - a) α₂ = 0` and `α₁ ≠ 0`. If `i(ρ)` is
reducible, an element `g` of the cover projecting to a permutation matrix
and normalizing `M̃_I` satisfies `ᵍ(ρ χ²) ≅ ρ` or `ᵍρ ≅ ρ χ²`, `χ = χ_α`. -/
theorem exists_weyl_iso_of_not_isIrreducible_kpTwoBlock {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hϖn : ϖ ^ n ≠ 1)
    (hN0 : 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F))
    (hN1 : LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (hα : ((a.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst a) +
      ((s - a.val : ℕ) : ℝ) * α (maximalShapeSecond a) = 0)
    (hα0 : α (maximalShapeFirst a) ≠ 0)
    (hred : letI : TopologicalSpace σ.Extension := D.topology
      ¬ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ).IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ g ∈ kpStandardLevi σ Finset.univ,
      KPWeylAssociate σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) (Finset.univ.erase a) g ∧
      ∃ hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase a) ↔
          g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a),
        Nonempty ((conjugationFunctor g hg).obj
            ((ρ.twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α)
              (isOpen_ker_coveredLeviBlockRealPowerCharacter (maximalShape a) σ D α)).twist
              (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α)
              (isOpen_ker_coveredLeviBlockRealPowerCharacter (maximalShape a) σ D α)) ≅ ρ) ∨
        Nonempty ((conjugationFunctor g hg).obj ρ ≅
            (ρ.twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α)
              (isOpen_ker_coveredLeviBlockRealPowerCharacter (maximalShape a) σ D α)).twist
              (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α)
              (isOpen_ker_coveredLeviBlockRealPowerCharacter (maximalShape a) σ D α)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let χ : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) →* ℂˣ :=
    coveredLeviBlockRealPowerCharacter (maximalShape a) σ α
  have hχ : IsOpen (χ.ker : Set (kpStandardLevi σ
      (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) :=
    isOpen_ker_coveredLeviBlockRealPowerCharacter (maximalShape a) σ D α
  have hreal : ∀ m, starRingEnd ℂ (χ m : ℂ) = χ m := fun m =>
    conj_coveredLeviBlockRealPowerCharacter (maximalShape a) σ α m
  let c' : UnitaryCentralCharacter (ρ.twist χ hχ).representation := c
  have hsum : ∑ i, ((maximalShape a).size i : ℝ) * α i = 0 := by
    rw [sum_size_maximalShape_mul]
    exact hα
  have hZ : ∀ z : Subgroup.center σ.Extension,
      χ ⟨z, center_le_leviPreimage (kpRootShape (s + 1)
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) σ z.2⟩ = 1 :=
    fun z => coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero
      (maximalShape a) σ α hsum z
  have hχU : ∀ (J : Finset (Fin (s + 1 - 1))), J ⊂ Finset.univ.erase a →
      ∀ x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))),
        (x : σ.Extension) ∈ kpStandardUnipotent σ D hn J → χ x = 1 :=
    fun J _ x hx => coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpStandardUnipotent σ D hn
      α x hx
  -- the central character of `ρ`
  let ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) →*
      ℂˣ :=
    c'.character * (χ.comp (Subgroup.center (kpStandardLevi σ
      (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).subtype)⁻¹
  have hω : ∀ (z : Subgroup.center (kpStandardLevi σ
      (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) (v : ρ),
      ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v := by
    intro z v
    have h1 := c'.acts z v
    change ((χ z : ℂˣ) : ℂ) • ρ.representation z v = _ at h1
    have h2 : ρ.representation z v = ((χ z : ℂˣ) : ℂ)⁻¹ • ((c'.character z : ℂˣ) : ℂ) • v := by
      rw [← h1, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [h2, smul_smul]
    congr 1
    simp only [ω, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Units.val_mul, Units.val_inv_eq_inv_val]
    ring
  -- a proper nonzero subrepresentation
  have hρn : Nontrivial ρ := by
    have : IsSimpleModule (MonoidAlgebra ℂ (kpStandardLevi σ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) ρ.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ.representation).mp hρ
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ
      (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) ρ.representation.asModule
  let π := (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ
    (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ
  have hπn : Nontrivial π := nontrivial_kpLeviInduction σ D hn (Finset.subset_univ _) ρ
  obtain ⟨S, hS0, hS1⟩ : ∃ S : Subrepresentation π.representation, S ≠ ⊥ ∧ S ≠ ⊤ := by
    by_contra! hno
    apply hred
    refine { exists_pair_ne := ⟨⊥, ⊤, fun he => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
    · obtain ⟨x, hx⟩ := exists_ne (0 : π)
      apply hx
      have hmem : x ∈ (⊤ : Subrepresentation π.representation) := trivial
      rw [← he] at hmem
      exact hmem
    · by_cases h : S = ⊥
      · exact Or.inl h
      · exact Or.inr (hno S h)
  -- the two constituents are irreducible
  obtain ⟨EA, hEAdef⟩ : ∃ x : ℝ, (LocalField.residueNormalizedAbsoluteValue F
      ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^ α (maximalShapeFirst a) = x := ⟨_, rfl⟩
  obtain ⟨EB, hEBdef⟩ : ∃ x : ℝ, (LocalField.residueNormalizedAbsoluteValue F
      ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^ α (maximalShapeSecond a) = x := ⟨_, rfl⟩
  have hprod : EA * EB = 1 := hEAdef ▸ hEBdef ▸ rpow_pow_mul_rpow_pow_eq_one hN0 _ _ _ _ hα
  have hEA1 : EA ≠ 1 := hEAdef ▸ rpow_pow_ne_one hN0 hN1 (Nat.succ_pos _) hα0
  have hE : EA ≠ EB := by
    intro h
    apply hEA1
    have h2 : EA * EA = 1 := by
      rw [← h] at hprod
      exact hprod
    have hEA0 : 0 < EA := hEAdef ▸ Real.rpow_pos_of_pos (pow_pos hN0 _) _
    rcases mul_self_eq_one_iff.mp h2 with h3 | h3
    · exact h3
    · linarith
  obtain ⟨hY₁, hY₂⟩ := isIrreducible_subrepresentation_quotient_kpTwoBlock σ D hn ϖ hϖn a ρ hρ hc
    ω hω α c EA EB hEAdef hEBdef hE S hS0 hS1
  have hex : LinearMap.range (SmoothRep.hom (SmoothRep.subtype π S)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (SmoothRep.mkQ π S)).toLinearMap :=
    (Submodule.range_subtype S.toSubmodule).trans (Submodule.ker_mkQ S.toSubmodule).symm
  have hside := exists_strict_side σ D hn ϖ hϖn hN0 hN1 a ρ hρ hc ω hω α c hα hα0
    (SmoothRep.subrepresentation π S) (SmoothRep.quotient π S)
    (SmoothRep.subtype π S) (SmoothRep.mkQ π S) (SmoothRep.subtype_injective π S)
    (SmoothRep.mkQ_surjective π S) hex
  -- the Hermitian exchange and the Weyl intertwiners
  have hρ₁ : (ρ.twist χ hχ).IsIrreducible := (isIrreducible_twist_iff χ ρ.representation).mpr hρ
  have hρ₂ : ((ρ.twist χ hχ).twist χ hχ).IsIrreducible :=
    (isIrreducible_twist_iff χ (ρ.twist χ hχ).representation).mpr hρ₁
  have hc₂ : IsKPStandardCuspidal σ D hn _ ((ρ.twist χ hχ).twist χ hχ) :=
    isKPStandardCuspidal_twist σ D hn _ _ χ hχ hχU
      (isKPStandardCuspidal_twist σ D hn _ ρ χ hχ hχU hc)
  have H := kp_hermitian_exchange_levi σ D hn hϖ _ ρ hρ hc χ hχ hreal hZ hχU c'
  rcases hside with h₁ | h₂
  · obtain ⟨f, x, hx⟩ := (H _ hY₁ h₁).1 ⟨SmoothRep.subtype π S, SmoothRep.subtype_injective π S⟩
    have hf : SmoothRep.hom f ≠ 0 := fun h => hx (by rw [h]; rfl)
    obtain ⟨g, hgK, hw, hg, hiso⟩ := exists_weyl_conjugate_iso_of_kpLeviInduction_hom_ne_zero
      σ D hn (Finset.subset_univ _) ρ _ hρ hρ₂ hc₂ (SmoothRep.hom f) hf
    exact ⟨g, hgK, hw, hg, Or.inl hiso⟩
  · obtain ⟨f, x, hx⟩ := (H _ hY₂ h₂).2 ⟨SmoothRep.mkQ π S, SmoothRep.mkQ_surjective π S⟩
    have hf : SmoothRep.hom f ≠ 0 := fun h => hx (by rw [h]; rfl)
    obtain ⟨g, hgK, hw, hg, hiso⟩ := exists_weyl_conjugate_iso_of_kpLeviInduction_hom_ne_zero
      σ D hn (Finset.subset_univ _) _ ρ hρ₂ hρ hc (SmoothRep.hom f) hf
    exact ⟨g, hgK, hw, hg, Or.inr hiso⟩

/-- The real block determinant character `χ_β` at the central fundamental element `z_a` of the
two-block covered Levi: `χ_β(z_a) = (|ϖ^n|^{a+1})^{β₁}`. -/
theorem coe_coveredLeviBlockRealPowerCharacter_kpFundamentalCentralLevi (ϖ : Fˣ) (a : Fin s)
    (β : Fin (maximalShape a).length → ℝ) :
    ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β
        (kpFundamentalCentralLevi σ ϖ a) : ℂˣ) : ℂ) =
      (((LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^
        β (maximalShapeFirst a) : ℝ) : ℂ) := by
  have hy : projection σ
      (kpFundamentalCentralLevi σ ϖ a : leviPreimage (maximalShape a) σ).1 =
      (maximalShape a).blockScalar F (Pi.mulSingle (maximalShapeFirst a) (ϖ ^ n)) := by
    apply Units.ext
    change ((projection σ (kpFundamentalCentral σ ϖ a) : GeneralLinear (s + 1) F) :
      Matrix (Fin (s + 1)) (Fin (s + 1)) F) = _
    rw [coe_projection_kpFundamentalCentral, coe_blockScalar_mulSingle_first]
    rfl
  rw [coveredLeviBlockRealPowerCharacter_of_mulSingle (maximalShape a) σ β _ _ _ hy,
    size_maximalShapeFirst]

set_option maxHeartbeats 4000000 in
/-- **The non-unitary case.** Under the hypotheses of
`exists_weyl_iso_of_not_isIrreducible_kpTwoBlock`, the two blocks have equal size, and some
`g` of the cover normalizing `M̃_I` without lying in it carries `ρ` to its twist by a real block
determinant character: `T(ρ(x) v) = χ_β(x) ρ(g x g⁻¹) T(v)` for a linear automorphism `T`. -/
theorem kpTwoBlock_reducible_of_ne {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hϖn : ϖ ^ n ≠ 1)
    (hN0 : 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F))
    (hN1 : LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (hα : ((a.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst a) +
      ((s - a.val : ℕ) : ℝ) * α (maximalShapeSecond a) = 0)
    (hα0 : α (maximalShapeFirst a) ≠ 0)
    (hred : letI : TopologicalSpace σ.Extension := D.topology
      ¬ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ).IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    a.val + 1 = s - a.val ∧
      ∃ (g : σ.Extension) (hg : ∀ x ∈ kpStandardLevi σ
          (Finset.univ.erase a : Finset (Fin (s + 1 - 1))),
          g * x * g⁻¹ ∈ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))),
        g ∉ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) ∧
        ∃ (β : Fin (maximalShape a).length → ℝ) (T : ρ ≃ₗ[ℂ] ρ),
          ∀ (x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) (v : ρ),
            T (ρ.representation x v) =
              ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ) •
                ρ.representation ⟨g * x * g⁻¹, hg x x.2⟩ (T v) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨g, -, hw, hg, hiso⟩ := exists_weyl_iso_of_not_isIrreducible_kpTwoBlock σ D hn hϖ hϖn
    hN0 hN1 a ρ hρ hc α c hα hα0 hred
  have hρn : Nontrivial ρ := by
    have : IsSimpleModule (MonoidAlgebra ℂ (kpStandardLevi σ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) ρ.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ.representation).mp hρ
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ
      (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))) ρ.representation.asModule
  let z : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) :=
    kpFundamentalCentralLevi σ ϖ a
  have hz : ∀ m, z * m = m * z := kpFundamentalCentralLevi_comm σ ϖ a
  obtain ⟨cz, hcz⟩ : ∃ cz : ℂ, ∀ v : ρ, ρ.representation z v = cz • v := by
    let zc : Subgroup.center (kpStandardLevi σ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) :=
      ⟨z, kpFundamentalCentral_mem_center σ (ϖ := ϖ) a⟩
    refine ⟨((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α z : ℂˣ) : ℂ)⁻¹ *
      (c.character zc : ℂ), fun v => ?_⟩
    have h1 := c.acts zc v
    change ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α z : ℂˣ) : ℂ) •
      ρ.representation z v = _ at h1
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  let β : Fin (maximalShape a).length → ℝ := -(α + α)
  have hβ : ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β z : ℂˣ) : ℂ) ≠ 1 := by
    rw [coe_coveredLeviBlockRealPowerCharacter_kpFundamentalCentralLevi]
    intro h
    have hβ0 : β (maximalShapeFirst a) ≠ 0 := by
      change -(α (maximalShapeFirst a) + α (maximalShapeFirst a)) ≠ 0
      intro h0
      apply hα0
      linarith
    exact rpow_pow_ne_one hN0 hN1 (Nat.succ_pos a.val) hβ0 (by exact_mod_cast h)
  have hfac : ∀ x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))),
      (((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α x)⁻¹ *
      (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α x)⁻¹ : ℂˣ) : ℂ) =
      ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ) := fun x =>
    congrArg (fun u : ℂˣ => (u : ℂ))
      (coveredLeviBlockRealPowerCharacter_neg_add_self (maximalShape a) σ α x).symm
  rcases hiso with Φ | Φ
  · obtain ⟨Φ⟩ := Φ
    obtain ⟨hg', T, hT⟩ := exists_linearEquiv_of_conjugate_twist_iso _ _ ρ g hg Φ
    have hT' : ∀ (x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))
        (v : ρ), T (ρ.representation x v) =
          ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ) •
            ρ.representation ⟨g * x * g⁻¹, hg' x x.2⟩ (T v) := fun x v =>
      (hT x v).trans (congrArg
        (fun t : ℂ => t • ρ.representation ⟨g * x * g⁻¹, hg' x x.2⟩ (T v)) (hfac x))
    have hgI : g ∉ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) :=
      not_mem_of_linearEquiv_conj ρ.representation hg' T
        (fun x => ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ)) hT'
        z hz cz hcz hβ
    exact ⟨size_eq_of_weyl_normalizer σ hϖn a hw hg hgI, g, hg', hgI, β, T, hT'⟩
  · obtain ⟨Φ⟩ := Φ
    obtain ⟨hg', T, hT⟩ := exists_linearEquiv_of_conjugate_iso_twist _ _ ρ g hg Φ
    have hT' : ∀ (x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))
        (v : ρ), T (ρ.representation x v) =
          ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ) •
            ρ.representation ⟨g⁻¹ * x * g⁻¹⁻¹, hg' x x.2⟩ (T v) := fun x v =>
      (hT x v).trans (congrArg
        (fun t : ℂ => t • ρ.representation ⟨g⁻¹ * x * g⁻¹⁻¹, hg' x x.2⟩ (T v)) (hfac x))
    have hgI' : g⁻¹ ∉ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) :=
      not_mem_of_linearEquiv_conj ρ.representation hg' T
        (fun x => ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ)) hT'
        z hz cz hcz hβ
    have hgI : g ∉ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) :=
      fun h => hgI' (inv_mem h)
    exact ⟨size_eq_of_weyl_normalizer σ hϖn a hw hg hgI, g⁻¹, hg', hgI', β, T, hT'⟩

end Reducible

section Unitary

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1000000 in
/-- **The unitary case.** Let `ρ` be an irreducible cuspidal representation of a covered
standard Levi `M̃_I` with a unitary central character. If `i(ρ)` is reducible, then some `g` of
the cover projecting to a permutation matrix normalizes `M̃_I`, does not lie in `M̃_I`, and fixes
the class of `ρ`: the induced representation is unitarizable and admissible, hence semisimple,
so it has a non-scalar endomorphism, which the refined intertwiner count excludes otherwise. -/
theorem exists_weyl_iso_of_not_isIrreducible_unitary (I : Finset (Fin (s + 1 - 1)))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I ρ)
    (cu : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter ρ.representation)
    (hred : letI : TopologicalSpace σ.Extension := D.topology
      ¬ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ).IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ g ∈ kpStandardLevi σ Finset.univ, KPWeylAssociate σ I I g ∧
      ∃ hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
        g ∉ kpStandardLevi σ I ∧ Nonempty ((conjugationFunctor g hg).obj ρ ≅ ρ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  let _ : T2Space σ.Extension := D.t2Space
  let _ : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let _ : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  borelize σ.Extension
  let T := kpParabolicTriple σ D hn (kpRootShape (s + 1) I)
  let d := T.isSemidirectDecomposition
  have hproj : Continuous d.projection := by
    rw [T.isSemidirectDecomposition_projection d]
    exact continuous_kpParabolicTriple_projection σ D hn (kpRootShape (s + 1) I)
  have : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  have : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  have : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  have : CompactSpace (Induction.LeftQuotient T.P) :=
    kpParabolic_compactSpace σ D hn (kpRootShape (s + 1) I)
  have hδU : Aubert.General.IsUnimodularModulus T.U T.closed_U :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
      (kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I)
  have hM : ∀ m : T.M, modularCharacter m = 1 := kpLevi_modularCharacter σ D hn I
  have hδ (q : T.P) : modularCharacter q =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P d.le_normalizer q : ℝ≥0) := by
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      d.modularCharacter_eq_restrictCharacter_of_unimodular hproj hM hδU q
  have hρadm : ρ.IsAdmissible := isAdmissible_of_isKPStandardCuspidal σ D hn I ρ hρ hc
  have hρu : IsUnitarizable ρ.representation :=
    kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter σ D hn I ρ hρ hc cu
  let X := (kpCoverInduction σ D hn I).obj ρ
  have hXadm : X.IsAdmissible :=
    Aubert.General.normalizedInductionFunctor_obj_isAdmissible d T.closed_U hproj ρ hρadm
  have hXu : IsUnitarizable X.representation :=
    Aubert.General.normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace d T.closed_U
      T.closed_P (kpCover_modularCharacter σ D hn) hδ ρ hρu
  have hsem : Representation.IsSemisimpleRepresentation X.representation :=
    admissibleUnitarySemisimplicity σ.Extension
      (Aubert.General.compactOpenCofinal_of_nonarchimedean σ.Extension) _ _ hXadm hXu
  let e := kpWholeLeviEquiv σ D
  let ι := kpCoverInductionWholeLeviIso σ D hn I ρ
  have hρn : Nontrivial ρ := by
    have : IsSimpleModule (MonoidAlgebra ℂ (kpStandardLevi σ I)) ρ.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ.representation).mp hρ
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ I))
      ρ.representation.asModule
  have hπn := nontrivial_kpLeviInduction σ D hn (Finset.subset_univ I) ρ
  have hXn : Nontrivial X := (smoothRep_iso_hom_injective ι.symm).nontrivial
  have hXred : ¬ X.IsIrreducible := by
    intro hX
    apply hred
    have h1 : (SmoothRep.pullback e X).IsIrreducible :=
      (isIrreducible_comp_continuousMulEquiv_iff X.representation e).mpr hX
    exact Clifford.isIrreducible_of_equiv (SmoothRep.equivOfIso ι) h1
  obtain ⟨f, hf⟩ :=
    Aubert.General.RepresentedParabolic.exists_nonscalar_endomorphism_of_semisimple X hsem hXred
  by_contra hcon
  have hnorm : ∀ g ∈ kpStandardLevi σ Finset.univ, KPWeylAssociate σ I I g →
      ∀ hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
        Nonempty ((conjugationFunctor g hg).obj ρ ≅ ρ) → g ∈ kpStandardLevi σ I := by
    intro g hgK hw hg hiso
    by_contra hgI
    exact hcon ⟨g, hgK, hw, hg, hgI, hiso⟩
  let f' : (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ ⟶
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ :=
    ι.inv ≫ (SmoothRep.pullbackFunctor e).map f ≫ ι.hom
  obtain ⟨c, hcf⟩ := kpLeviInduction_endomorphism_eq_smul_id_of_weyl σ D hn
    (Finset.subset_univ I) ρ hρ hc hnorm (SmoothRep.hom f')
  apply hf
  refine ⟨c, fun x => ?_⟩
  apply smoothRep_iso_hom_injective ι
  have h1 := congrArg (fun φ => φ.toLinearMap (SmoothRep.hom ι.hom x)) hcf
  have h3 : SmoothRep.hom ι.inv (SmoothRep.hom ι.hom x) = x := by
    change SmoothRep.hom (ι.hom ≫ ι.inv) x = x
    rw [ι.hom_inv_id]
    rfl
  have h2 : SmoothRep.hom f' (SmoothRep.hom ι.hom x) =
      SmoothRep.hom ι.hom (SmoothRep.hom f x) := by
    change SmoothRep.hom ι.hom (SmoothRep.hom f (SmoothRep.hom ι.inv (SmoothRep.hom ι.hom x))) = _
    rw [h3]
  have h4 := (SmoothRep.hom ι.hom).toLinearMap.map_smul c (x : SmoothRep.pullback e X)
  exact h2.symm.trans (h1.trans h4.symm)

end Unitary

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 4000000 in
/-- **Renard VII.1.3 on a covered two-block Levi.** Let `ϖ` be a uniformizing element with
`ϖ ^ n ≠ 1` and `0 < |ϖ ^ n| < 1`. Let `ρ` be an irreducible cuspidal representation of the
two-block covered Levi `M̃_I`, `I = univ.erase a`, whose real block determinant twist by `α` has
a unitary central character, normalized by `(a + 1) α₁ + (s - a) α₂ = 0`. If `i(ρ)` is
reducible, the two blocks have equal size and some
`g` of the cover normalizing `M̃_I` without lying in it carries `ρ` to a real block determinant
twist of itself. -/
theorem kpTwoBlock_reducible_core {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hϖn : ϖ ^ n ≠ 1)
    (hN0 : 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F))
    (hN1 : LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology; ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (hα : ((a.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst a) +
      ((s - a.val : ℕ) : ℝ) * α (maximalShapeSecond a) = 0)
    (hred : letI : TopologicalSpace σ.Extension := D.topology
      ¬ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ
        (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ).IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    a.val + 1 = s - a.val ∧
      ∃ (g : σ.Extension) (hg : ∀ x ∈ kpStandardLevi σ
          (Finset.univ.erase a : Finset (Fin (s + 1 - 1))),
          g * x * g⁻¹ ∈ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))),
        g ∉ kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) ∧
        ∃ (β : Fin (maximalShape a).length → ℝ) (T : ρ ≃ₗ[ℂ] ρ),
          ∀ (x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))) (v : ρ),
            T (ρ.representation x v) =
              ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ β x : ℂˣ) : ℂ) •
                ρ.representation ⟨g * x * g⁻¹, hg x x.2⟩ (T v) := by
  by_cases hα0 : α (maximalShapeFirst a) = 0
  swap
  · exact kpTwoBlock_reducible_of_ne σ D hn hϖ hϖn hN0 hN1 a ρ hρ hc α c hα hα0 hred
  let _ : TopologicalSpace σ.Extension := D.topology
  have hα2 : α (maximalShapeSecond a) = 0 := by
    rw [hα0, mul_zero, zero_add] at hα
    have hpos : ((s - a.val : ℕ) : ℝ) ≠ 0 := by
      have : 0 < s - a.val := Nat.sub_pos_of_lt a.isLt
      exact_mod_cast this.ne'
    exact (mul_eq_zero.mp hα).resolve_left hpos
  have h0 : α = 0 := by
    funext i
    rcases maximalShape_index_cases a i with h | h
    · rw [h]
      exact hα0
    · rw [h]
      exact hα2
  have hαz : ∀ x : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))),
      (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α x : ℂˣ) = 1 := by
    intro x
    rw [h0]
    exact DFunLike.congr_fun (coveredLeviBlockRealPowerCharacter_zero (maximalShape a) σ) x
  let cu : UnitaryCentralCharacter ρ.representation :=
    { character := c.character
      isOpen_ker := c.isOpen_ker
      norm_eq_one := c.norm_eq_one
      acts := fun z v => by
        have h1 := c.acts z v
        let z' : kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))) := z
        have h2 : ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α z' : ℂˣ) : ℂ) = 1 := by
          rw [hαz z', Units.val_one]
        change ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ α z' : ℂˣ) : ℂ) •
          ρ.representation z' v = _ at h1
        rw [h2, one_smul] at h1
        exact h1 }
  obtain ⟨g, -, hw, hg, hgI, ⟨Φ⟩⟩ :=
    exists_weyl_iso_of_not_isIrreducible_unitary σ D hn _ ρ hρ hc cu hred
  obtain ⟨hg', T, hT⟩ := exists_linearEquiv_of_conjugate_iso ρ g hg Φ
  refine ⟨size_eq_of_weyl_normalizer σ hϖn a hw hg hgI, g, hg', hgI, 0, T, fun x v => ?_⟩
  have h1 : ((coveredLeviBlockRealPowerCharacter (maximalShape a) σ 0 x : ℂˣ) : ℂ) = 1 :=
    congrArg Units.val
      (DFunLike.congr_fun (coveredLeviBlockRealPowerCharacter_zero (maximalShape a) σ) x)
  exact (hT x v).trans ((one_smul ℂ _).symm.trans (congrArg
    (fun t : ℂ => t • ρ.representation ⟨g * x * g⁻¹, hg' x x.2⟩ (T v)) h1.symm))

end Core

end Langlands.KazhdanPatterson
