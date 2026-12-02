import Langlands.ClassFieldTheory.Global.RelativeWeilCharacterIndependence
import Langlands.Representation.Finite.WeightSpaces
import Langlands.Automorphic.AssociatedUniquenessStatement
import Langlands.Automorphic.AssociatedGammaTensorEuler
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTower
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof
import Langlands.Global.Factors.RelativeWeilBrauer
import Langlands.Global.AdelicFunctoriality.Inclusion
import Langlands.Representation.Category.NormalRestrictionSemisimplicity
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.Automorphic.Unramified.ContragredientAssociation

/-!
# Weak-equivalence rigidity for representations of `W_{E/F}`

Two continuous semisimple finite-dimensional complex representations of the relative Weil
group `W_{E/F}` of an arithmetic class family that are weakly equivalent are equivalent
(Henniart 2000, §2.2). This proves `WeakEquivalenceRigidityStatement` as
`weakEquivalenceRigidity`.
-/

noncomputable section

set_option autoImplicit false

universe u uV uW

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CompletionPadic Langlands.Representation.Character
open scoped NumberField

/-- Prime transport of the local Weil group preserves the degree. -/
theorem localDegree_padicFieldAtWeilEquiv_symm {K : Type u} [Field K] [NumberField K]
    (w : FinitePlace K) {p : ℕ} [Fact p.Prime] (h : residuePrime w = p)
    (y : Weil.Local.localWeilGroup (padicField w)) :
    Weil.Local.localDegree (padicFieldAt w h) ((padicFieldAtWeilEquiv w h).symm y) =
      Weil.Local.localDegree (padicField w) y := by
  subst p
  rfl

variable {c : FundamentalClass.ClassFamily.{u}} {F E : Type u} [Field F] [NumberField F]
  [Field E] [NumberField E] [Algebra F E] [IsGalois F E]

/-- The intermediate-field inclusion `W_{E/K} → W_{E/F}` is continuous for the cocycle
product topologies with the usual topology on `C_E` and the Krull topology on each
Galois factor. -/
theorem continuous_restrictionInclusion (K : IntermediateField F E)
    (h : FundamentalClass.Restriction c) :
    Continuous fun x : RelativeWeilGroup c K E => restrictionInclusion c F E K h x := by
  have key : ∀ (t : TopologicalSpace (E ≃ₐ[K] E)) (t' : TopologicalSpace (E ≃ₐ[F] E)),
      relativeGaloisTopology K E = t → relativeGaloisTopology F E = t' →
        letI := t
        letI := t'
        Continuous fun x : RelativeWeilGroup c K E => restrictionInclusion c F E K h x := by
    rintro t t' rfl rfl
    let := relativeGaloisTopology K E
    let := relativeGaloisTopology F E
    exact (restrictionInclusion c F E K h).continuous
  exact key _ _ (krullTopology_eq_relativeGaloisTopology K E).symm
    (krullTopology_eq_relativeGaloisTopology F E).symm

/-- The idele-class subgroup `C_E` is open in `W_{E/F}` for the cocycle product of the
usual topology on `C_E` and the Krull topology on `Gal(E/F)`. -/
theorem isOpen_range_inclusion :
    IsOpen ((inclusion c F E).range : Set (RelativeWeilGroup c F E)) := by
  have key : ∀ t : TopologicalSpace (E ≃ₐ[F] E), relativeGaloisTopology F E = t →
      letI := t
      IsOpen ((inclusion c F E).range : Set (RelativeWeilGroup c F E)) := by
    rintro t rfl
    let := relativeGaloisTopology F E
    rw [MonoidHom.coe_range]
    exact (isOpenEmbedding_inclusion c F E).isOpen_range
  exact key _ (krullTopology_eq_relativeGaloisTopology F E).symm

section Discrete

attribute [local instance] relativeGaloisTopology

/-- The intermediate-field inclusion `W_{E/K} → W_{E/F}` as a group homomorphism. -/
def restrictionInclusionHom (K : IntermediateField F E) (h : FundamentalClass.Restriction c) :
    RelativeWeilGroup c K E →* RelativeWeilGroup c F E :=
  (restrictionInclusion c F E K h).toMonoidHom

theorem restrictionInclusionHom_apply (K : IntermediateField F E)
    (h : FundamentalClass.Restriction c) (x : RelativeWeilGroup c K E) :
    restrictionInclusionHom K h x = restrictionInclusion c F E K h x :=
  rfl

end Discrete

attribute [local instance] isTopologicalGroup_krull

/-- If `S ∘ ι` is unramified, `S(ι z)` is the `n`-th power of `S(ι Fr)` for every `z` of
degree `n`. -/
theorem representation_localMap_eq_pow
    {S : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)} {v : FinitePlace F}
    {ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E}
    (hunr : (localComponent S ι).IsUnramified (Weil.Local.localInertia (padicField v)))
    (z : Weil.Local.localWeilGroup (padicField v)) (n : ℕ)
    (hz : Weil.Local.localDegree (padicField v) z = Multiplicative.ofAdd (n : ℤ)) :
    S.representation (ι z) =
      S.representation (ι (Weil.Local.localGeometricFrobenius (padicField v))) ^ n := by
  set Fr := Weil.Local.localGeometricFrobenius (padicField v)
  have hi : (Fr ^ n)⁻¹ * z ∈ Weil.Local.localInertia (padicField v) := by
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd (n : ℤ) := by
      rw [← ofAdd_nsmul, nsmul_one]
    show Weil.Local.localDegree (padicField v) ((Fr ^ n)⁻¹ * z) = 1
    rw [map_mul, map_inv, map_pow, Weil.Local.localGeometricFrobenius_degree, hz, h1,
      inv_mul_cancel]
  have hunr' : S.representation (ι ((Fr ^ n)⁻¹ * z)) = 1 := hunr ⟨_, hi⟩
  have hz' : z = Fr ^ n * ((Fr ^ n)⁻¹ * z) := by group
  rw [hz', map_mul, map_mul, hunr', mul_one, map_pow, map_pow]

/-- Two representations unramified at `v` and matching one polynomial there have equal
traces at the image under a local map of every element of positive degree. -/
theorem trace_localMap_eq
    {S : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {S' : FiniteRepresentation.{0, u, uW} ℂ (RelativeWeilGroup c F E)} {v : FinitePlace F}
    {P : Polynomial ℂ} (hS : IsUnramifiedMatchAt S v P) (hS' : IsUnramifiedMatchAt S' v P)
    (t : FinitePlacesAbove E v)
    {e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v t.1)}
    {ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c F E}
    (hι : IsLocalRelativeWeilMap v t.1 e ι) (z : Weil.Local.localWeilGroup (padicField v))
    {n : ℕ} (hn : 0 < n)
    (hz : Weil.Local.localDegree (padicField v) z = Multiplicative.ofAdd (n : ℤ)) :
    LinearMap.trace ℂ S (S.representation (ι z)) =
      LinearMap.trace ℂ S' (S'.representation (ι z)) := by
  obtain ⟨hunr, hP⟩ := (hS t).2 e ι hι
  obtain ⟨hunr', hP'⟩ := (hS' t).2 e ι hι
  have hE : LocalFactor.eulerPolynomial
        (S.representation (ι (Weil.Local.localGeometricFrobenius (padicField v)))) =
      LocalFactor.eulerPolynomial
        (S'.representation (ι (Weil.Local.localGeometricFrobenius (padicField v)))) :=
    hP.trans hP'.symm
  rw [representation_localMap_eq_pow hunr z n hz, representation_localMap_eq_pow hunr' z n hz,
    ← Automorphic.Unramified.coeff_polynomialTraceSeries_eulerPolynomial _ hn, hE,
    Automorphic.Unramified.coeff_polynomialTraceSeries_eulerPolynomial _ hn]

/-- A semisimple finite-dimensional representation of `W_{E/F}` has a basis of common
eigenvectors of the idele-class subgroup `C_E`. -/
theorem exists_ideleClass_eigenbasis
    {S : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)} (hSs : S.IsSemisimple) :
    ∃ s : Set S, LinearIndependent ℂ (Subtype.val : s → S) ∧ Submodule.span ℂ s = ⊤ ∧
      ∀ v ∈ s, ∀ a : NumberField.IdeleClassGroup (𝓞 E) E,
        ∃ μ : ℂ, S.representation (inclusion c F E a) v = μ • v := by
  let N := (inclusion c F E).range
  have : N.Normal := by
    change (inclusion c F E).range.Normal
    rw [RelativeWeilGroup.exact c F E]
    infer_instance
  have hσ := finiteDimensionalNormalRestrictionSemisimplicity ℂ (RelativeWeilGroup c F E) S N
    S.representation hSs
  have hcomm : ∀ a b : N, a * b = b * a := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    apply Subtype.ext
    change inclusion c F E x * inclusion c F E y = inclusion c F E y * inclusion c F E x
    rw [← map_mul, ← map_mul]
    exact congrArg _ (mul_comm x y)
  obtain ⟨s, hs, hspan, heig⟩ :=
    exists_linearIndependent_commonEigenvectors (S.representation.comp N.subtype) hcomm hσ
  exact ⟨s, hs, hspan, fun v hv a => heig v hv ⟨inclusion c F E a, a, rfl⟩⟩

attribute [local instance] relativeGaloisTopology in
/-- Let `K` be the fixed field of the cyclic subgroup generated by the image of `g` in
`Gal(E/F)`. Then `g` comes from some `g'` in `W_{E/K}`, whose powers meet every coset of
`C_E` in `W_{E/K}`, and `g' ^ k ∈ C_E` exactly when the order of its image in `Gal(E/K)`
divides `k`. -/
theorem exists_cyclicCoset (h : FundamentalClass.Restriction c) (g : RelativeWeilGroup c F E)
    (K : IntermediateField F E)
    (hK : K.fixingSubgroup = Subgroup.zpowers (projection c F E g)) :
    ∃ g' : RelativeWeilGroup c K E, restrictionInclusion c F E K h g' = g ∧
      (∀ k : ℤ, g' ^ k ∈ (inclusion c K E).range ↔
        (orderOf (projection c K E g') : ℤ) ∣ k) ∧
      ∀ x : RelativeWeilGroup c K E, ∃ k : ℤ, (g' ^ k)⁻¹ * x ∈ (inclusion c K E).range := by
  have hg : g ∈ (restrictionInclusion c F E K h).toMonoidHom.range := by
    rw [range_restrictionInclusion, range_restrictScalarsHom, hK]
    exact Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)
  obtain ⟨g', hg'⟩ := hg
  have hσ : projection c F E g = (projection c K E g').restrictScalars F := by
    rw [← projection_restrictionInclusion c F E K h g']
    exact congrArg (projection c F E) hg'.symm
  refine ⟨g', hg', fun k => ?_, fun x => ?_⟩
  · rw [RelativeWeilGroup.exact c K E, MonoidHom.mem_ker, map_zpow, orderOf_dvd_iff_zpow_eq_one]
  · have hx : (projection c K E x).restrictScalars F ∈ K.fixingSubgroup := by
      rw [← range_restrictScalarsHom]
      exact ⟨projection c K E x, rfl⟩
    rw [hK] at hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨k, ?_⟩
    have hres : ((projection c K E g') ^ k).restrictScalars F =
        (projection c K E x).restrictScalars F := by
      rw [← hk, hσ]
      exact map_zpow (AlgEquiv.restrictScalarsHom F) (projection c K E g') k
    have hpow := AlgEquiv.restrictScalars_injective F hres
    rw [RelativeWeilGroup.exact c K E, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hpow,
      inv_mul_cancel]

/-- Two weakly equivalent continuous semisimple representations of `W_{E/F}` have the same
trace at every element. -/
theorem trace_eq_of_isWeaklyEquivalent (hc : IsArithmeticClassFamily c)
    {S : FiniteRepresentation.{0, u, uV} ℂ (RelativeWeilGroup c F E)}
    {S' : FiniteRepresentation.{0, u, uW} ℂ (RelativeWeilGroup c F E)}
    (hSc : S.IsContinuous) (hS'c : S'.IsContinuous) (hSs : S.IsSemisimple)
    (hS's : S'.IsSemisimple) (hweq : IsWeaklyEquivalent S S') (g : RelativeWeilGroup c F E) :
    LinearMap.trace ℂ S (S.representation g) =
      LinearMap.trace ℂ S' (S'.representation g) := by
  classical
  have hres : FundamentalClass.Restriction c := by
    obtain ⟨_, _, _, h, _⟩ := hc
    exact h
  let K : IntermediateField F E :=
    IntermediateField.fixedField (Subgroup.zpowers (projection c F E g))
  obtain ⟨g', hg', hgm, hgen⟩ := exists_cyclicCoset hres g K
    (IntermediateField.fixingSubgroup_fixedField _)
  have hm : 0 < orderOf (projection c K E g') := orderOf_pos _
  let N := (inclusion c K E).range
  have hNn : N.Normal := by
    change (inclusion c K E).range.Normal
    rw [RelativeWeilGroup.exact c K E]
    infer_instance
  have hNo : IsOpen (N : Set (RelativeWeilGroup c K E)) := isOpen_range_inclusion
  obtain ⟨s, hs, hspan, heig⟩ := exists_ideleClass_eigenbasis (c := c) hSs
  obtain ⟨s', hs', hspan', heig'⟩ := exists_ideleClass_eigenbasis (c := c) hS's
  let ρ : Representation ℂ (RelativeWeilGroup c K E) S :=
    S.representation.comp (restrictionInclusionHom K hres)
  let ρ' : Representation ℂ (RelativeWeilGroup c K E) S' :=
    S'.representation.comp (restrictionInclusionHom K hres)
  have heigK : ∀ v ∈ s, ∀ a ∈ N, ∃ μ : ℂ, ρ a v = μ • v := by
    rintro v hv _ ⟨a, rfl⟩
    obtain ⟨μ, hμ⟩ := heig v hv a
    refine ⟨μ, ?_⟩
    change S.representation (restrictionInclusionHom K hres (inclusion c K E a)) v = μ • v
    rw [restrictionInclusionHom_apply, restrictionInclusion_inclusion]
    exact hμ
  have heigK' : ∀ v ∈ s', ∀ a ∈ N, ∃ μ : ℂ, ρ' a v = μ • v := by
    rintro v hv _ ⟨a, rfl⟩
    obtain ⟨μ, hμ⟩ := heig' v hv a
    refine ⟨μ, ?_⟩
    change S'.representation (restrictionInclusionHom K hres (inclusion c K E a)) v = μ • v
    rw [restrictionInclusionHom_apply, restrictionInclusion_inclusion]
    exact hμ
  have hΦS := cosetTrace_mem_continuousCharacterSpan hNo hm hgm hgen ρ
    (by
      let := moduleTopology ℂ (Module.End ℂ S)
      exact (show Continuous S.representation from hSc).comp
        (continuous_restrictionInclusion K hres))
    s hs hspan heigK
  have hΦS' := cosetTrace_mem_continuousCharacterSpan hNo hm hgm hgen ρ'
    (by
      let := moduleTopology ℂ (Module.End ℂ S')
      exact (show Continuous S'.representation from hS'c).comp
        (continuous_restrictionInclusion K hres))
    s' hs' hspan' heigK'
  have hzero := eq_zero_of_mem_continuousCharacterSpan hc (Submodule.sub_mem _ hΦS hΦS') ?_
  · have h0 := congrFun hzero g'
    have hmem : g'⁻¹ * g' ∈ N := by
      rw [inv_mul_cancel]
      exact N.one_mem
    simp only [Pi.sub_apply, Pi.zero_apply, hmem, ite_true] at h0
    have h1 := sub_eq_zero.mp h0
    change LinearMap.trace ℂ S (S.representation (restrictionInclusionHom K hres g')) =
      LinearMap.trace ℂ S' (S'.representation (restrictionInclusionHom K hres g')) at h1
    rw [restrictionInclusionHom_apply, hg'] at h1
    exact h1
  · have hev := (tendsto_under_cofinite (K := F) (L := K)).eventually hweq
    filter_upwards [hev] with w hw
    obtain ⟨P, hP, hP'⟩ := hw
    obtain ⟨t⟩ := finitePlacesAbove_nonempty (L := E) w
    have : t.1.asIdeal.LiesOver w.asIdeal := t.2
    have htv : t.1.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
      Ideal.LiesOver.trans t.1.asIdeal w.asIdeal (w.under (𝓞 F)).asIdeal
    let tv : FinitePlacesAbove E (w.under (𝓞 F)) := ⟨t.1, htv⟩
    obtain ⟨e, ι, hι⟩ := (hP tv).1
    obtain ⟨e', he', -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness
      (residuePrime w) (towerPadicField w t.1) (towerPadicField w t.1).canonicalTopologicalData
    obtain ⟨s0, ψ, hψ, hcomp⟩ :=
      localRelativeWeilMapTower c hres F K E (w.under (𝓞 F)) w t.1 e ι e' hι he'
    refine ⟨t, e', ψ, hψ, fun k hk => ?_⟩
    let Fr := Weil.Local.localGeometricFrobenius (padicField w)
    let z := completionWeilMap (w.under (𝓞 F)) w
      ((padicFieldAtWeilEquiv w (residuePrime_eq (w.under (𝓞 F)) w)).symm Fr)
    let f := Weil.Local.extensionResidueDegree (padicField (w.under (𝓞 F)))
      (towerPadicField (w.under (𝓞 F)) w) (completionPadicAlgHom (w.under (𝓞 F)) w)
    have hf : 0 < f := Weil.Local.extensionResidueDegree_pos _ _ _
    have hz : Weil.Local.localDegree (padicField (w.under (𝓞 F))) (z ^ k) =
        Multiplicative.ofAdd (((f * k : ℕ)) : ℤ) := by
      have hz1 : Weil.Local.localDegree (padicField (w.under (𝓞 F))) z =
          Multiplicative.ofAdd (1 : ℤ) ^ f := by
        change Weil.Local.localDegree (towerPadicField (w.under (𝓞 F)) w)
          ((padicFieldAtWeilEquiv w (residuePrime_eq (w.under (𝓞 F)) w)).symm Fr) ^ f = _
        rw [localDegree_padicFieldAtWeilEquiv_symm, Weil.Local.localGeometricFrobenius_degree]
      rw [map_pow, hz1, ← pow_mul, ← ofAdd_nsmul, nsmul_one]
    have hx : restrictionInclusionHom K hres (ψ Fr ^ k) = s0 * ι (z ^ k) * s0⁻¹ := by
      rw [map_pow, restrictionInclusionHom_apply, hcomp, conj_pow, map_pow]
    have htr : LinearMap.trace ℂ S (ρ (ψ Fr ^ k)) = LinearMap.trace ℂ S' (ρ' (ψ Fr ^ k)) := by
      change LinearMap.trace ℂ S
          (S.representation (restrictionInclusionHom K hres (ψ Fr ^ k))) =
        LinearMap.trace ℂ S' (S'.representation (restrictionInclusionHom K hres (ψ Fr ^ k)))
      have hs := FiniteRep.WeightSpaces.trace_conj S.representation s0⁻¹ (ι (z ^ k))
      have hs' := FiniteRep.WeightSpaces.trace_conj S'.representation s0⁻¹ (ι (z ^ k))
      simp only [inv_inv] at hs hs'
      rw [hx, hs, hs']
      exact trace_localMap_eq hP hP' tv hι (z ^ k) (Nat.mul_pos hf hk) hz
    simp only [Pi.sub_apply]
    split_ifs
    · rw [htr, sub_self]
    · rw [sub_self]

/-- Henniart (2000), §2.2: weakly equivalent continuous semisimple representations of the
relative Weil group of an arithmetic class family are equivalent. -/
theorem weakEquivalenceRigidity : WeakEquivalenceRigidityStatement.{u, uV, uW} := by
  intro c hc F E _ _ _ _ _ _ S S' hSc hS'c hSs hS's hweq
  exact GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hSs hS's
    (funext fun g => trace_eq_of_isWeaklyEquivalent hc hSc hS'c hSs hS's hweq g)

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
