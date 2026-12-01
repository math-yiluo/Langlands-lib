import Langlands.Automorphic.AssociatedUniquenessStatement
import Langlands.Automorphic.AssociatedGammaTriangular
import Langlands.Automorphic.Unramified.IsobaricWeilAssociation
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.WeakInductionAssociationReduction
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapConjugacyProof
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTowerStatement
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof
import Langlands.Weil.Local.DegreeFrobenius
import Langlands.VirtualRepresentation.Global.RelativeWeilLocalRestrictionStatement

/-! # Weak association under relative Weil restriction -/

noncomputable section

set_option autoImplicit false

universe u uV uP uQ

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open IsDedekindDomain Polynomial
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Unramified Langlands.Weil.Local
open scoped NumberField

attribute [local instance] relativeGaloisTopology

private theorem degreeInt_padicFieldAtWeilEquiv_symm
    {K : Type u} [Field K] [NumberField K] (w : FinitePlace K)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime w = p) (g : localWeilGroup (padicField w)) :
    localDegreeInt (padicFieldAt w hp) ((padicFieldAtWeilEquiv w hp).symm g) =
      localDegreeInt (padicField w) g := by
  subst p
  rfl

private theorem eulerPolynomial_representation_conj
    {G : Type u} [Group G] (A : FiniteRepresentation.{0, u, uV} ℂ G) (s g : G) :
    LocalFactor.eulerPolynomial (A.representation (s * g * s⁻¹)) =
      LocalFactor.eulerPolynomial (A.representation g) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv
    (MonoidHom.toHomUnits A.representation s : LinearMap.GeneralLinearGroup ℂ A)
  have hconj : A.representation (s * g * s⁻¹) = e.conj (A.representation g) := by
    rw [LinearEquiv.conj_apply]
    apply LinearMap.ext
    intro x
    change A.representation (s * g * s⁻¹) x = A.representation s (A.representation g
      ((((MonoidHom.toHomUnits A.representation s)⁻¹ : (A →ₗ[ℂ] A)ˣ) : A →ₗ[ℂ] A) x))
    rw [← map_inv, MonoidHom.coe_toHomUnits, map_mul, map_mul]
    rfl
  rw [hconj, LocalFactor.eulerPolynomial_conj]

private theorem eulerPolynomial_of_degree {p : ℕ} [Fact p.Prime] (L : PadicField.{u} p)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    (hn : Module.finrank ℂ V = n) (ρ : Representation ℂ (localWeilGroup L) V)
    (hI : ∀ i ∈ localInertia L, ρ i = 1) (z : Eigenvalues n)
    (hz : LocalFactor.eulerPolynomial (ρ (localGeometricFrobenius L)) = z.eulerPolynomial)
    (g : localWeilGroup L) (f : ℕ) (hg : localDegreeInt L g = f) :
    LocalFactor.eulerPolynomial (ρ g) = (z.power f).eulerPolynomial := by
  obtain ⟨a, rfl⟩ := Eigenvalues.ofTuple_surjective n z
  rw [Eigenvalues.eulerPolynomial_ofTuple] at hz
  obtain ⟨b, σ, hb⟩ := exists_triangular_basis_of_eulerPolynomial L hn ρ hI a hz
  rw [eulerPolynomial_of_triangular b _ (hb g).1, Eigenvalues.power_ofTuple,
    Eigenvalues.eulerPolynomial_ofTuple]
  simp only [(hb g).2, hg, zpow_natCast]
  exact Equiv.prod_comp σ (fun j => 1 - C ((a j ^ f : ℂˣ) : ℂ) * X)

section Tower

variable {F K E : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois F E] {c : FundamentalClass.ClassFamily.{u}}

/-- Restriction along the inclusion `W_{E/K} → W_{E/F}` preserves continuity for the
Krull topologies on `Gal(E/F)` and `Gal(E/K)`. Both are discrete, so they agree with
`relativeGaloisTopology`, for which the inclusion is continuous. -/
private theorem isContinuous_restrict_restrictionInclusion (h : FundamentalClass.Restriction c)
    (A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E))
    (hA : letI : TopologicalSpace (E ≃ₐ[F] E) := krullTopology F E
      A.IsContinuous) :
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    let f : RelativeWeilGroup c K E →* RelativeWeilGroup c F E :=
      (restrictionInclusion c F E K h).toMonoidHom
    letI : TopologicalSpace (E ≃ₐ[K] E) := krullTopology K E
    (A.restrict f).IsContinuous := by
  intro f
  have key : ∀ (t : TopologicalSpace (E ≃ₐ[F] E)) (t' : TopologicalSpace (E ≃ₐ[K] E)),
      relativeGaloisTopology F E = t → relativeGaloisTopology K E = t' →
      (letI := t
       A.IsContinuous) →
      letI := t'
      (A.restrict f).IsContinuous := by
    rintro t t' rfl rfl hA'
    exact FiniteRepresentation.isContinuous_restrict f
      (restrictionInclusion c F E K h).continuous hA'
  exact key _ _ (krullTopology_eq_relativeGaloisTopology F E).symm
    (krullTopology_eq_relativeGaloisTopology K E).symm hA

private theorem isUnramifiedMatchAt_restrictionInclusion
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    (A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E))
    (v : FinitePlace F) (w : FinitePlace K) [w.asIdeal.LiesOver v.asIdeal]
    {n : ℕ} (hn : A.rank = n) (z : Eigenvalues n)
    (hm : IsUnramifiedMatchAt A v z.eulerPolynomial) :
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    IsUnramifiedMatchAt (A.restrict (restrictionInclusion c F E K h).toMonoidHom) w
      (z.power (w.asIdeal.inertiaDeg (𝓞 F))).eulerPolynomial := by
  let _ : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  intro t
  have : t.1.asIdeal.LiesOver w.asIdeal := t.2
  have _ : t.1.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans t.1.asIdeal w.asIdeal v.asIdeal
  obtain ⟨e, ι, hι⟩ := (hm ⟨t.1, inferInstance⟩).1
  obtain ⟨hI, hP⟩ := (hm ⟨t.1, inferInstance⟩).2 e ι hι
  obtain ⟨e', he', huniq⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField w t.1) (towerPadicField w t.1).canonicalTopologicalData
  obtain ⟨s, ψ, hψ, hs⟩ := hTower c h F K E v w t.1 e ι e' hι he'
  refine ⟨⟨e', ψ, hψ⟩, fun e'' ψ' hψ' => ?_⟩
  have he : e'' = e' := huniq e'' hψ'.1
  subst e''
  obtain ⟨a, ha⟩ := localRelativeWeilMapConjugacy K E c w t.1 e' ψ ψ' hψ hψ'
  let incl := restrictionInclusion c F E K h
  let b := incl (inclusion c K E a) * s
  let mapToBase := fun g => completionWeilMap v w
    ((padicFieldAtWeilEquiv w (residuePrime_eq v w)).symm g)
  have hconj (g : localWeilGroup (padicField w)) :
      incl (ψ' g) = b * ι (mapToBase g) * b⁻¹ := by
    change _ = (incl (inclusion c K E a) * s) * ι (mapToBase g) *
      (incl (inclusion c K E a) * s)⁻¹
    rw [ha, map_mul, map_mul, map_inv, show incl (ψ g) = _ from hs g]
    simp only [mul_inv_rev, mul_assoc, mapToBase]
  have hdegree (g : localWeilGroup (padicField w)) :
      localDegreeInt (padicField v) (mapToBase g) =
        (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * localDegreeInt (padicField w) g := by
    change localDegreeInt (padicField v) (completionWeilMap v w _) = _
    rw [localDegreeInt_extensionWeilMap, extensionResidueDegree_completionPadicAlgHom,
      degreeInt_padicFieldAtWeilEquiv_symm]
  refine ⟨fun i => ?_, ?_⟩
  · have hi : localDegreeInt (padicField w) i = 0 :=
      congrArg Multiplicative.toAdd i.2
    have hi' : mapToBase i ∈ localInertia (padicField v) := by
      apply Multiplicative.toAdd.injective
      change localDegreeInt (padicField v) (mapToBase i) = 0
      rw [hdegree, hi, mul_zero]
    have htriv : A.representation (ι (mapToBase i)) = 1 := hI ⟨_, hi'⟩
    change A.representation (incl (ψ' i)) = 1
    rw [hconj, map_mul, map_mul, htriv, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · let g := localGeometricFrobenius (padicField w)
    change LocalFactor.eulerPolynomial (A.representation (incl (ψ' g))) = _
    rw [hconj, eulerPolynomial_representation_conj]
    have hdeg : localDegreeInt (padicField v) (mapToBase g) =
        (w.asIdeal.inertiaDeg (𝓞 F) : ℕ) := by
      rw [hdegree, localDegreeInt_localGeometricFrobenius, mul_one]
    have hn' : (localComponent A ι).rank = n := hn
    exact eulerPolynomial_of_degree (padicField v) hn' (localComponent A ι).representation
      (fun i hi => hI ⟨i, hi⟩) z hP (mapToBase g) _ hdeg

private theorem eventually_isUnramifiedMatchAt_restrict
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    (A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)) {n : ℕ}
    (hn : A.rank = n) {s : SpectralSystem (FinitePlace F) n}
    {t : SpectralSystem (FinitePlace K) n}
    (hm : ∀ᶠ v in Filter.cofinite, ∃ hs : v ∉ s.exceptional,
      IsUnramifiedMatchAt A v (s.eulerPolynomial v hs))
    (hst : t.IsArithmeticWeakBaseChangeOf s) :
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    ∀ᶠ v in Filter.cofinite, ∀ w : FinitePlace K, w.under (𝓞 F) = v →
      ∃ ht : w ∉ t.exceptional,
        IsUnramifiedMatchAt (A.restrict (restrictionInclusion c F E K h).toMonoidHom) w
          (t.eulerPolynomial w ht) := by
  filter_upwards [hm, hst] with v hv hbc
  obtain ⟨hs, hmatch⟩ := hv
  obtain ⟨hs', ht, hram, hpower⟩ := hbc
  intro w hw
  have : w.asIdeal.LiesOver v.asIdeal := hw ▸ liesOver_under (K := F) w
  let w' : FinitePlacesAbove K v := ⟨w, inferInstance⟩
  refine ⟨ht w', ?_⟩
  have hP : t.eulerPolynomial w (ht w') =
      ((s.eigenvalues v hs).power (w.asIdeal.inertiaDeg (𝓞 F))).eulerPolynomial :=
    congrArg Eigenvalues.eulerPolynomial (hpower w')
  rw [hP]
  exact isUnramifiedMatchAt_restrictionInclusion hTower h A v w hn (s.eigenvalues v hs) hmatch

/-- Relative Weil restriction preserves weak association under arithmetic weak
base change. The spectral power is the residue degree at each upstairs place. -/
theorem IsWeaklyAssociated.restrict_of_arithmeticWeakBaseChange
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    {A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)} {n : ℕ}
    {s : SpectralSystem (FinitePlace F) n} {t : SpectralSystem (FinitePlace K) n}
    (hA : IsWeaklyAssociated A s) (hst : t.IsArithmeticWeakBaseChangeOf s) :
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    IsWeaklyAssociated (A.restrict (restrictionInclusion c F E K h).toMonoidHom) t := by
  obtain ⟨hcont, hn, hm⟩ := hA
  have hcont' := isContinuous_restrict_restrictionInclusion (K := K) h A hcont
  have hev := eventually_isUnramifiedMatchAt_restrict hTower h A hn hm hst
  have hev' := (Langlands.Global.AdelicFunctoriality.tendsto_under_cofinite
    (K := F) (L := K)).eventually hev
  refine ⟨hcont', hn, ?_⟩
  filter_upwards [hev'] with w hw
  exact hw w rfl

/-- Conversely, if `A` is weakly associated with `s` over `F` and its restriction to
`W_{E/K}` is weakly associated with `t` over `K`, then `t` is an arithmetic weak base change
of `s`: at almost every place the Frobenius of `K` is the residue-degree power of the
Frobenius of `F`, and the Euler polynomial determines the spectrum. -/
theorem IsWeaklyAssociated.isArithmeticWeakBaseChangeOf_of_restrict
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    {A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)} {n : ℕ}
    {s : SpectralSystem (FinitePlace F) n} {t : SpectralSystem (FinitePlace K) n}
    (hA : IsWeaklyAssociated A s)
    (hB : letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
      IsWeaklyAssociated (A.restrict (restrictionInclusion c F E K h).toMonoidHom) t) :
    t.IsArithmeticWeakBaseChangeOf s := by
  classical
  let _ : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  obtain ⟨-, hn, hm⟩ := hA
  obtain ⟨-, -, hm'⟩ := hB
  have hfin := Filter.eventually_cofinite.mp hm'
  filter_upwards [hm, SpectralSystem.eventually_avoidsAbove (F := F) hfin.toFinset,
    AdelicFunctoriality.eventually_ramificationIdx_eq_one F K] with v hv hw hram
  have hw' (w : FinitePlacesAbove K v) :
      ∃ ht : w.1 ∉ t.exceptional,
        IsUnramifiedMatchAt (A.restrict (restrictionInclusion c F E K h).toMonoidHom) w.1
          (t.eulerPolynomial w.1 ht) := by
    have := hw w
    rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at this
  obtain ⟨hs, hmatch⟩ := hv
  refine ⟨hs, fun w => (hw' w).1, fun w => hram w.1 w.2, fun w => ?_⟩
  obtain ⟨ht, hmt⟩ := hw' w
  have : w.1.asIdeal.LiesOver v.asIdeal := w.2
  have h1 := isUnramifiedMatchAt_restrictionInclusion hTower h A v w.1 hn
    (s.eigenvalues v hs) hmatch
  exact Eigenvalues.eulerPolynomial_injective (IsUnramifiedMatchAt.eq hmt h1)

end Tower

section TowerIsobaric

variable {F K E : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois F E] {c : FundamentalClass.ClassFamily.{u}}

variable [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient K)]

/-- A weak isobaric base change is weakly associated with the restricted relative Weil
representation, at the level of the spectral system of the full isobaric sum. -/
theorem IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    {A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {DF : IsobaricData F} {DK : IsobaricData K}
    (hA : IsWeaklyAssociatedIsobaric.{u, uV, uP} A DF)
    (hbc : DK.IsWeakBaseChangeOf.{u, u, uP, uQ} DF) :
    letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
    IsWeaklyAssociatedIsobaric.{u, uV, uQ}
      (A.restrict (restrictionInclusion c F E K h).toMonoidHom) DK := by
  let _ : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  obtain ⟨s₀, hs₀, hA₀⟩ := hA
  obtain ⟨hrank, s, t, hs, ht, hst⟩ := hbc
  have hA' := hA₀.of_sameEulerPolynomials (hs₀.sameEulerPolynomials hs)
  refine ⟨t, ht, ?_⟩
  have key : ∀ {m : ℕ} (hm : DK.rank = m) {B : FiniteRepresentation.{0, u, uV} ℂ
      (RelativeWeilGroup c K E)}, IsWeaklyAssociated B (hm ▸ t) → IsWeaklyAssociated B t := by
    intro m hm B hB
    subst hm
    exact hB
  exact key hrank (hA'.restrict_of_arithmeticWeakBaseChange hTower h hst)

/-- Conversely, if `A` is weakly associated with the isobaric data `DF` over `F` and its
restriction to `W_{E/K}` is weakly associated with the isobaric data `DK` over `K`, then `DK`
is a weak base change of `DF`. -/
theorem IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict
    (hTower : LocalRelativeWeilMapTowerStatement.{u}) (h : FundamentalClass.Restriction c)
    {A : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {DF : IsobaricData F} {DK : IsobaricData K}
    (hA : IsWeaklyAssociatedIsobaric.{u, uV, uP} A DF)
    (hB : letI : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
      IsWeaklyAssociatedIsobaric.{u, uV, uQ}
        (A.restrict (restrictionInclusion c F E K h).toMonoidHom) DK) :
    DK.IsWeakBaseChangeOf.{u, u, uP, uQ} DF := by
  let _ : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  obtain ⟨s, hs, hAs⟩ := hA
  obtain ⟨t, ht, hBt⟩ := hB
  have hrank : DK.rank = DF.rank := by
    rw [← hBt.2.1, ← hAs.2.1]
    rfl
  refine ⟨hrank, s, t, hs, ht, ?_⟩
  have key : ∀ {m : ℕ} (hm : DK.rank = m) {B : FiniteRepresentation.{0, u, uV} ℂ
      (RelativeWeilGroup c K E)}, IsWeaklyAssociated B t → IsWeaklyAssociated B (hm ▸ t) := by
    intro m hm B hB
    subst hm
    exact hB
  exact IsWeaklyAssociated.isArithmeticWeakBaseChangeOf_of_restrict hTower h hAs (key hrank hBt)

end TowerIsobaric

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
