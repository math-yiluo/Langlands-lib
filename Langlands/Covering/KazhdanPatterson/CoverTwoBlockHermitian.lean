import Langlands.Covering.KazhdanPatterson.CoverTwoBlockLengthTwo
import Langlands.Covering.KazhdanPatterson.CoverTwoBlockStrictTransfer
import Langlands.Covering.KazhdanPatterson.CoverLeviInductionHom
import Langlands.Covering.KazhdanPatterson.CoveredLeviRealUnitarization
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPInductionContragredient
import Langlands.Covering.KazhdanPatterson.KPCuspidalAdmissibility
import Langlands.Representation.Aubert.General.InductionCentralCharacter
import Langlands.Representation.Aubert.General.CharacterTwistEquivalences
import Langlands.Representation.Aubert.General.NormalizedInductionHermitianDuality
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.Plancherel.RationalSmoothRealDescentConstruction
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Aubert.General.SemidirectModularCharacter
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Covering.KazhdanPatterson.CoverCasselmanSufficiency

/-! # The Hermitian step of Renard VII.1.3 on a covered maximal Levi

Let `ρ` be an irreducible cuspidal representation of a covered standard Levi `M̃_I` of a central
cover of `GL_{s+1}(F)`. Let `χ` be a smooth real-valued character of `M̃_I` that is trivial on
the center of the cover and on the radicals of the proper standard parabolic subgroups of `M̃_I`,
and suppose that `ρ₀ = ρ ⊗ χ` has a unitary central character, so that `ρ = ρ₀ ⊗ χ⁻¹`. Because
`χ` is trivial on the center of the cover, the induction `i(ρ)`, and every subrepresentation or
quotient of it, has the unitary central character of `ρ₀` restricted to that center. An
irreducible subrepresentation or quotient `X` of `i(ρ)` whose Jacquet exponents are strictly
contracting is therefore square integrable modulo the center by Casselman's criterion, hence
unitarizable. Hermitian duality for normalized induction then exchanges a subrepresentation
(quotient) `X` of `i(ρ)` for a nonzero morphism from (to) `i(ρ ⊗ χ²)`. The file also shows that
real block determinant characters are trivial on compact subgroups and on the intersections of
the standard radicals with the covered Levi, so that twisting by them preserves cuspidality.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Twist

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A real block determinant character is trivial on the block determinant units. -/
theorem coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpLeviDeterminantUnit
    (K : Finset (Fin (r - 1))) (β : Fin (kpRootShape r K).length → ℝ)
    (x : leviPreimage (kpRootShape r K) σ) (hx : x ∈ kpLeviDeterminantUnit σ K) :
    coveredLeviBlockRealPowerCharacter (kpRootShape r K) σ β x = 1 :=
  DFunLike.congr_fun (coveredLeviBlockRealPowerCharacter_comp_determinantUnit σ K β) ⟨x, hx⟩

/-- A real block determinant character is trivial on every compact subgroup of the covered
Levi: the block determinant orders take values in a torsion-free group and have open kernel. -/
theorem coveredLeviBlockRealPowerCharacter_eq_one_of_isCompact
    (K : Finset (Fin (r - 1))) (β : Fin (kpRootShape r K).length → ℝ)
    (C : letI : TopologicalSpace σ.Extension := D.topology
      Subgroup (leviPreimage (kpRootShape r K) σ))
    (hC : letI : TopologicalSpace σ.Extension := D.topology
      IsCompact (C : Set (leviPreimage (kpRootShape r K) σ)))
    {x : leviPreimage (kpRootShape r K) σ} (hx : x ∈ C) :
    coveredLeviBlockRealPowerCharacter (kpRootShape r K) σ β x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpLeviDeterminantUnit
  have hker : IsOpen ((kpLeviDeterminantOrder σ K).ker :
      Set (leviPreimage (kpRootShape r K) σ)) := by
    rw [ker_kpLeviDeterminantOrder]
    exact isOpen_kpLeviDeterminantUnit σ D K
  have := SmoothRealDescent.compact_subgroup_le_ker (kpLeviDeterminantOrder σ K) hker C hC hx
  rwa [ker_kpLeviDeterminantOrder] at this

/-- A real block determinant character of the covered Levi `M̃_K` is trivial on the elements of
`M̃_K` that lie in the lifted radical `Ũ_J` of a standard parabolic subgroup, that is, on
`Ũ_J ∩ M̃_K`. -/
theorem coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpStandardUnipotent
    {J K : Finset (Fin (r - 1))} (β : Fin (kpRootShape r K).length → ℝ)
    (x : leviPreimage (kpRootShape r K) σ)
    (hx : letI : TopologicalSpace σ.Extension := D.topology
      (x : σ.Extension) ∈ kpStandardUnipotent σ D hn J) :
    coveredLeviBlockRealPowerCharacter (kpRootShape r K) σ β x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let U := (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K)
  obtain ⟨C, hC, hxC⟩ := kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn J K
    {(⟨x, hx⟩ : U)} isCompact_singleton
  apply coveredLeviBlockRealPowerCharacter_eq_one_of_isCompact σ D K β (C.map U.subtype)
    (hC.image continuous_subtype_val)
  exact ⟨⟨x, hx⟩, hxC rfl, rfl⟩

/-- Cuspidality on a covered standard Levi is preserved by a smooth character trivial on the
radicals of its proper standard parabolic subgroups. -/
theorem isKPStandardCuspidal_twist (I : Finset (Fin (r - 1)))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (χ : kpStandardLevi σ I →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      IsOpen (χ.ker : Set (kpStandardLevi σ I)))
    (hχU : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (J : Finset (Fin (r - 1))), J ⊂ I → ∀ x : kpStandardLevi σ I,
        (x : σ.Extension) ∈ kpStandardUnipotent σ D hn J → χ x = 1)
    (hc : IsKPStandardCuspidal σ D hn I ρ) :
    IsKPStandardCuspidal σ D hn I
      (letI : TopologicalSpace σ.Extension := D.topology; ρ.twist χ hχ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : LocallyCompactSpace (kpStandardLevi σ I) :=
    (kpStandardLevi_isClosed σ D hn I).locallyCompactSpace
  intro J hJI
  have h0 := hc J hJI
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJI.subset
  let e := Aubert.General.normalizedJacquetCharacterTwistEquiv
    ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I))
    ((kpStandardLevi σ J).subgroupOf (kpStandardLevi σ I))
    ((kpStandardUnipotent_isClosed σ D hn J).preimage continuous_subtype_val)
    h'.levi_le_normalizer ⟨χ, hχ⟩ (fun x hx => hχU J hJI x hx) ρ
  have key : ∀ (α β : Type u) (f : α → β), Function.Injective f → Subsingleton β →
      Subsingleton α := fun _ _ _ hf _ => hf.subsingleton
  exact key _ _ _ e.toLinearEquiv.toEquiv.injective h0

end Twist

section Scalar

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A scalar action passes to the source of an injective morphism. -/
theorem smul_of_injective {A B : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ B)
    (hf : Function.Injective (SmoothRep.hom f)) (g : G) (c : ℂ)
    (hB : ∀ v : B, B.representation g v = c • v) (v : A) :
    A.representation g v = c • v := by
  apply hf
  rw [map_smul, ← hB]
  exact (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g v)

/-- A scalar action passes to the target of a surjective morphism. -/
theorem smul_of_surjective {A B : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ B)
    (hf : Function.Surjective (SmoothRep.hom f)) (g : G) (c : ℂ)
    (hA : ∀ v : A, A.representation g v = c • v) (w : B) :
    B.representation g w = c • w := by
  obtain ⟨v, rfl⟩ := hf w
  rw [← map_smul, ← hA]
  exact (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g v).symm

end Scalar

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized parabolic induction from the covered standard Levi `M̃_I` to the whole cover,
along `P̃_I = M̃_I ⋉ Ũ_I`. -/
def kpCoverInduction (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I) ⥤ SmoothRep.{0, u, u} ℂ σ.Extension :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  Aubert.General.normalizedInductionFunctor (kpStandard_isSemidirectDecomposition σ D hn I)
    (kpStandardUnipotent_isClosed σ D hn I)

/-- Induction to the whole cover, read on the covered Levi `M̃_univ`, is the induction of the
standard family. -/
def kpCoverInductionWholeLeviIso (I : Finset (Fin (r - 1)))
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpWholeLeviEquiv σ D) ((kpCoverInduction σ D hn I).obj A) ≅
      (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  exact Aubert.General.GroupTransport.inductionIsoApp
    (kpStandard_isSemidirectDecomposition σ D hn I)
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I))
    (kpWholeLeviEquiv σ D) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) T.closed_U
    (T.closed_U.preimage continuous_subtype_val) A

end Induction

section Hermitian

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1000000 in
/-- **The Hermitian exchange of Renard VII.1.3 on the cover.** Let `ρ` be an irreducible
cuspidal representation of a covered standard Levi `M̃_I` and `χ` a real-valued smooth character
of `M̃_I`, trivial on the center of the cover and on the radicals of the proper standard
parabolic subgroups of `M̃_I`, such that `ρ ⊗ χ` has a unitary central character. Let `X` be an
irreducible representation of the cover whose central exponents along the maximal standard
parabolics are strictly contracting. If `X` is a subrepresentation of `i(ρ)`, there is a nonzero
morphism `i(ρ ⊗ χ²) → X`; if `X` is a quotient of `i(ρ)`, there is a nonzero morphism
`X → i(ρ ⊗ χ²)`. -/
theorem kp_hermitian_exchange {ϖ : Fˣ}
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
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ σ.Extension)
    (hX : letI : TopologicalSpace σ.Extension := D.topology; X.IsIrreducible)
    (hexp : KPStrictJacquetExponents σ D hn ϖ X) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((∃ f : X ⟶ (kpCoverInduction σ D hn I).obj ρ, Function.Injective (SmoothRep.hom f)) →
      ∃ f : (kpCoverInduction σ D hn I).obj ((ρ.twist χ hχ).twist χ hχ) ⟶ X,
        ∃ x, SmoothRep.hom f x ≠ 0) ∧
    ((∃ f : (kpCoverInduction σ D hn I).obj ρ ⟶ X, Function.Surjective (SmoothRep.hom f)) →
      ∃ f : X ⟶ (kpCoverInduction σ D hn I).obj ((ρ.twist χ hχ).twist χ hχ),
        ∃ x, SmoothRep.hom f x ≠ 0) := by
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
  -- the unitary inducing representation
  let ρ₀ := ρ.twist χ hχ
  have hρadm : ρ.IsAdmissible := isAdmissible_of_isKPStandardCuspidal σ D hn I ρ hρ hc
  have hρ₀adm : ρ₀.IsAdmissible := (SmoothRep.isAdmissible_twist_iff χ hχ ρ).mpr hρadm
  have hρ₀irr : ρ₀.IsIrreducible := (isIrreducible_twist_iff χ ρ.representation).mpr hρ
  have hρ₀c : IsKPStandardCuspidal σ D hn I ρ₀ :=
    isKPStandardCuspidal_twist σ D hn I ρ χ hχ hχU hc
  have hρ₀u : IsUnitarizable ρ₀.representation :=
    kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter σ D hn I ρ₀ hρ₀irr hρ₀c c
  have hinv : IsOpen ((χ⁻¹).ker : Set (kpStandardLevi σ I)) := isOpen_ker_inv hχ
  let ψ : ρ₀.twist χ⁻¹ hinv ≅ ρ := SmoothRep.mkIso (equivOfRepresentationEq (by
    change twist χ⁻¹ (twist χ ρ.representation) = ρ.representation
    have h1 : χ⁻¹ * χ = 1 := by
      ext m
      simp
    rw [twist_twist, h1, twist_one]))
  let Ψ := (kpCoverInduction σ D hn I).mapIso ψ
  -- admissibility
  have hindadm : ((kpCoverInduction σ D hn I).obj ρ).IsAdmissible :=
    Aubert.General.normalizedInductionFunctor_obj_isAdmissible d T.closed_U hproj ρ hρadm
  have hcof : CompactOpenCofinal σ.Extension :=
    Aubert.General.compactOpenCofinal_of_nonarchimedean σ.Extension
  -- the central character
  have hZM : Subgroup.center σ.Extension ≤ kpStandardLevi σ I :=
    center_le_leviPreimage (kpRootShape (s + 1) I) σ
  let ω : Subgroup.center σ.Extension →* ℂˣ :=
    Aubert.General.normalizedInductionCentralCharacter (kpStandardLevi σ I) hZM c.character
  have hωopen : IsOpen (ω.ker : Set (Subgroup.center σ.Extension)) :=
    Aubert.General.isOpen_ker_normalizedInductionCentralCharacter _ hZM _ c.isOpen_ker
  let χZ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ :=
    c.character * (χ.comp (Subgroup.center (kpStandardLevi σ I)).subtype)⁻¹
  have hactρ : ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : ρ),
      ρ.representation z v = (χZ z : ℂ) • v := by
    intro z v
    have h1 := c.acts z v
    change ((χ z : ℂˣ) : ℂ) • ρ.representation z v = _ at h1
    have h2 : ρ.representation z v = ((χ z : ℂˣ) : ℂ)⁻¹ • ((c.character z : ℂˣ) : ℂ) • v := by
      rw [← h1, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [h2, smul_smul]
    congr 1
    simp only [χZ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Units.val_mul, Units.val_inv_eq_inv_val]
    ring
  have hactInd : ∀ (z : Subgroup.center σ.Extension) (f : (kpCoverInduction σ D hn I).obj ρ),
      ((kpCoverInduction σ D hn I).obj ρ).representation z f = (ω z : ℂ) • f := by
    intro z f
    have h := Aubert.General.normalizedInductionCentralCharacter_acts d T.closed_U hZM ρ χZ
      hactρ z f
    refine h.trans (congrArg (· • f) ?_)
    have hz' : χ ((Subgroup.center (kpStandardLevi σ I)).subtype
        (Aubert.General.ambientCenterToLeviCenter (kpStandardLevi σ I) hZM z)) = 1 := hZ z
    change (((c.character * (χ.comp (Subgroup.center (kpStandardLevi σ I)).subtype)⁻¹)
        (Aubert.General.ambientCenterToLeviCenter (kpStandardLevi σ I) hZM z) : ℂˣ) : ℂ) =
      ((c.character (Aubert.General.ambientCenterToLeviCenter (kpStandardLevi σ I) hZM z) :
        ℂˣ) : ℂ)
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, hz', inv_one, mul_one]
  -- the subrepresentation and quotient cases share the remaining argument
  have key : ∀ (hXadm : X.IsAdmissible)
      (hXact : ∀ (z : Subgroup.center σ.Extension) (v : X), X.representation z v = (ω z : ℂ) • v),
      IsUnitarizable X.representation := by
    intro hXadm hXact
    let cX : UnitaryCentralCharacter X.representation :=
      { character := ω
        isOpen_ker := hωopen
        norm_eq_one := fun z => c.norm_eq_one _
        acts := hXact }
    exact kp_isUnitarizable_of_squareIntegrable σ D hn X hX
      (kpSquareIntegrable_of_strictJacquetExponents σ D hn hϖ X hXadm cX hexp)
  have hXn : Nontrivial X := by
    have : IsSimpleModule (MonoidAlgebra ℂ σ.Extension) X.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule X.representation).mp hX
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) X.representation.asModule
  have hconj : ∀ m : kpStandardLevi σ I,
      (χ m : ℂ) * starRingEnd ℂ ((χ⁻¹) m : ℂ) = 1 := by
    intro m
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀, hreal]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have HD := Aubert.General.normalizedInduction_hermitianDuality d T.closed_U T.closed_P hproj
    (kpCover_modularCharacter σ D hn) hδ ρ₀ hρ₀adm hρ₀u χ⁻¹ χ hinv hχ hconj
  have hΨ : ∀ y, SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv y) = y := fun y => by
    have h := congrArg (fun g => SmoothRep.hom g y) Ψ.inv_hom_id
    exact h
  constructor
  · rintro ⟨f, hf⟩
    have hXadm : X.IsAdmissible :=
      isAdmissible_of_injective (SmoothRep.hom f) hf hindadm
    have hXact : ∀ (z : Subgroup.center σ.Extension) (v : X),
        X.representation z v = (ω z : ℂ) • v :=
      fun z => smul_of_injective f hf z _ (hactInd z)
    have hXu := key hXadm hXact
    refine (HD X hXadm hXu hXn).1 ⟨f ≫ Ψ.inv, ?_⟩
    intro x y hxy
    apply hf
    have h := congrArg (SmoothRep.hom Ψ.hom) hxy
    change SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv (SmoothRep.hom f x)) =
      SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv (SmoothRep.hom f y)) at h
    rwa [hΨ, hΨ] at h
  · rintro ⟨f, hf⟩
    have hXadm : X.IsAdmissible :=
      Unramified.SphericalExistence.isAdmissible_of_surjective hcof (SmoothRep.hom f) hf hindadm
    have hXact : ∀ (z : Subgroup.center σ.Extension) (v : X),
        X.representation z v = (ω z : ℂ) • v :=
      fun z => smul_of_surjective f hf z _ (hactInd z)
    have hXu := key hXadm hXact
    refine (HD X hXadm hXu hXn).2 ⟨Ψ.hom ≫ f, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨SmoothRep.hom Ψ.inv x, ?_⟩
    change SmoothRep.hom f (SmoothRep.hom Ψ.hom (SmoothRep.hom Ψ.inv x)) = _
    rw [hΨ]

end Hermitian

end Langlands.KazhdanPatterson
