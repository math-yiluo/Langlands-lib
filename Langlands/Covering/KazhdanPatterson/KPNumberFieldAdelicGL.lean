import Langlands.Covering.KazhdanPatterson.AdelicLinearComparison
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison
import Langlands.Covering.KazhdanPatterson.AdelicTopology
import Langlands.Group.GL.IntegralSubgroup
import Langlands.GroupTheory.RestrictedProductLocalCharts
import Langlands.Global.AdelicGL

/-! # The number field Kazhdan–Patterson cover over the adelic general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct

universe u v

section General

variable {ι : Type v} {E : ι → Type u} [∀ i, CommRing (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalRing (E i)]
  (O : ∀ i, Subring (E i)) {r : ℕ} (L : ∀ i, Subgroup (GeneralLinear r (E i)))
  (hL : ∀ᶠ i in cofinite, L i = GeneralLinearGroup.integralSubgroup (Fin r) (O i))

local notation "R" => (Πʳ i, [E i, O i])
local notation "G" => (Πʳ i, [GeneralLinear r (E i), L i])

omit [∀ i, IsTopologicalRing (E i)] in
include hL in
private theorem continuous_ofRestricted_entry (a b : Fin r) :
    Continuous (fun x : G =>
      (adelicLinearOfRestricted O L hL x : Matrix (Fin r) (Fin r) R) a b) := by
  have hmaps : ∀ᶠ i in cofinite, Set.MapsTo
      (fun g : GeneralLinear r (E i) => (g : Matrix (Fin r) (Fin r) (E i)) a b)
      (L i : Set (GeneralLinear r (E i))) (O i : Set (E i)) := by
    filter_upwards [hL] with i hi g hg
    rw [SetLike.mem_coe, hi] at hg
    exact ((GeneralLinearGroup.mem_integralSubgroup (Fin r) (O i) g).mp hg).1 a b
  exact RestrictedProduct.mapAlong_continuous (fun i => GeneralLinear r (E i)) E id tendsto_id
    (A₁ := fun i => (L i : Set (GeneralLinear r (E i)))) (A₂ := fun i => (O i : Set (E i)))
    (fun i (g : GeneralLinear r (E i)) => (g : Matrix (Fin r) (Fin r) (E i)) a b) hmaps
    (fun i => Units.continuous_val.matrix_elem a b)

omit [∀ i, IsTopologicalRing (E i)] in
include hL in
private theorem continuous_ofRestricted_inv_entry (a b : Fin r) :
    Continuous (fun x : G =>
      (((adelicLinearOfRestricted O L hL x)⁻¹ : GeneralLinear r R) :
        Matrix (Fin r) (Fin r) R) a b) := by
  have hmaps : ∀ᶠ i in cofinite, Set.MapsTo
      (fun g : GeneralLinear r (E i) => ((g⁻¹ : GeneralLinear r (E i)) :
        Matrix (Fin r) (Fin r) (E i)) a b)
      (L i : Set (GeneralLinear r (E i))) (O i : Set (E i)) := by
    filter_upwards [hL] with i hi g hg
    rw [SetLike.mem_coe, hi] at hg
    exact ((GeneralLinearGroup.mem_integralSubgroup (Fin r) (O i) g).mp hg).2 a b
  exact RestrictedProduct.mapAlong_continuous (fun i => GeneralLinear r (E i)) E id tendsto_id
    (A₁ := fun i => (L i : Set (GeneralLinear r (E i)))) (A₂ := fun i => (O i : Set (E i)))
    (fun i (g : GeneralLinear r (E i)) =>
      ((g⁻¹ : GeneralLinear r (E i)) : Matrix (Fin r) (Fin r) (E i)) a b) hmaps
    (fun i => Units.continuous_coe_inv.matrix_elem a b)

omit [∀ i, IsTopologicalRing (E i)] in
theorem continuous_adelicLinearOfRestricted : Continuous (adelicLinearOfRestricted O L hL) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun a b => continuous_ofRestricted_entry O L hL a b,
      continuous_matrix fun a b => continuous_ofRestricted_inv_entry O L hL a b⟩

omit [∀ i, IsTopologicalRing (E i)] in
private theorem continuous_generalLinearEval
    (hO : ∀ i, IsOpen (O i : Set (E i))) (i : ι) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin r)
      (RestrictedProduct.evalRingHom E i : R →+* E i)) := by
  have : Fact (∀ i, IsOpen (O i : Set (E i))) := ⟨hO⟩
  exact Continuous.units_map _ (continuous_id.matrix_map (RestrictedProduct.continuous_eval i))

include hL in
theorem continuous_adelicLinearToRestricted (hO : ∀ i, IsOpen (O i : Set (E i))) :
    Continuous (adelicLinearToRestricted O L hL) := by
  have : Fact (∀ i, IsOpen (O i : Set (E i))) := ⟨hO⟩
  have hLopen : ∀ᶠ i in cofinite, IsOpen (L i : Set (GeneralLinear r (E i))) :=
    hL.mono fun i hi => hi ▸ GeneralLinearGroup.isOpen_integralSubgroup (Fin r) (O i) (hO i)
  have : IsTopologicalGroup G := RestrictedProduct.isTopologicalGroup_of_eventually_open L hLopen
  apply continuous_of_continuousAt_one (adelicLinearToRestricted O L hL)
  let W : Set R := {x | ∀ i, x.1 i ∈ (O i : Set (E i))}
  have hW : IsOpen W := RestrictedProduct.isOpen_forall_mem hO
  let U : Set (GeneralLinear r R) := {g | ∀ a b,
    (g : Matrix (Fin r) (Fin r) R) a b ∈ W ∧
      ((g⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) a b ∈ W}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (hW.preimage (Units.continuous_val.matrix_elem a b)).inter
        (hW.preimage (Units.continuous_coe_inv.matrix_elem a b))
  have hW1 : ∀ a b : Fin r, (1 : Matrix (Fin r) (Fin r) R) a b ∈ W := by
    intro a b i
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq]
      exact (O i).one_mem
    · simp only [Matrix.one_apply_ne hab]
      exact (O i).zero_mem
  have h1 : (1 : GeneralLinear r R) ∈ U := fun a b => ⟨by
    simpa only [Units.val_one] using hW1 a b, by
    simpa only [inv_one, Units.val_one] using hW1 a b⟩
  let S : Set ι := {i | L i = GeneralLinearGroup.integralSubgroup (Fin r) (O i)}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr hL
  let f : U → Πʳ i, [GeneralLinear r (E i), L i]_[𝓟 S] := fun g =>
    ⟨fun i => Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom E i : R →+* E i) g.1,
      eventually_principal.mpr fun i hi => by
        change Matrix.GeneralLinearGroup.map _ g.1 ∈ L i
        rw [hi, GeneralLinearGroup.mem_integralSubgroup]
        refine ⟨fun a b => (g.2 a b).1 i, fun a b => ?_⟩
        rw [← map_inv]
        exact (g.2 a b).2 i⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun i => (continuous_generalLinearEval O hO i).comp continuous_subtype_val)
  have hc : Continuous (fun g : U => adelicLinearToRestricted O L hL g.1) :=
    (RestrictedProduct.continuous_inclusion hS).comp hf
  exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
    (hc.continuousAt (x := (⟨1, h1⟩ : U)))

/-- Matrix units over the restricted-product ring and the restricted product of the local
general linear groups are isomorphic as topological groups, when every local subring is open
and the levels are the integral levels at almost every place. -/
def adelicLinearRestrictedHomeomorph (hO : ∀ i, IsOpen (O i : Set (E i))) :
    G ≃ₜ* GeneralLinear r R :=
  { adelicLinearRestrictedEquiv O L hL with
    continuous_toFun := continuous_adelicLinearOfRestricted O L hL
    continuous_invFun := continuous_adelicLinearToRestricted O L hL hO }

@[simp]
theorem adelicLinearRestrictedHomeomorph_apply (hO : ∀ i, IsOpen (O i : Set (E i))) (x : G) :
    adelicLinearRestrictedHomeomorph O L hL hO x = adelicLinearOfRestricted O L hL x := rfl

end General

/-- A ring isomorphism that is a homeomorphism induces an isomorphism of topological groups
between the general linear groups. -/
def generalLinearContinuousMulEquiv {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) (r : ℕ) :
    GeneralLinear r A ≃ₜ* GeneralLinear r B :=
  { Units.mapEquiv (e.mapMatrix (m := Fin r)).toMulEquiv with
    continuous_toFun := Continuous.units_map _ (continuous_id.matrix_map he)
    continuous_invFun := Continuous.units_map _ (continuous_id.matrix_map he') }

@[simp]
theorem generalLinearContinuousMulEquiv_apply {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) (r : ℕ) (g : GeneralLinear r A) (a b : Fin r) :
    generalLinearContinuousMulEquiv e he he' r g a b = e (g a b) := rfl

section NumberField

open KTheory (placeCompletion finitePlaceCompletion_vle_iff)
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open ValuativeRel Langlands.Global GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- Every completion is a topological ring for its completion topology. -/
instance kpNumberFieldPlaceIsTopologicalRing : ∀ v : V, IsTopologicalRing (E v)
  | .inl v => inferInstanceAs (IsTopologicalRing (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (IsTopologicalRing w.Completion)

/-- The integral subring of every completion is open: the valuation ring at a finite place and
the whole completion at an infinite place. -/
theorem isOpen_kpNumberFieldIntegralRings : ∀ v : V, IsOpen (O v : Set (E v))
  | .inl v => by
      have h : (O (.inl v) : Set (E (.inl v))) = finitePlaceCompletionRingEquiv v ⁻¹'
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
        ext x
        exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
          ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
              (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)).symm
      rw [h]
      exact (Valued.isOpen_valuationSubring _).preimage
        (finitePlaceCompletionContinuousMulEquiv v).continuous
  | .inr w => by
      change IsOpen ((⊤ : Subring w.Completion) : Set w.Completion)
      rw [Subring.coe_top]
      exact isOpen_univ

/-- At the tame places the level is the integral general linear group. -/
theorem eventually_adelicTameLinearLevel_eq (n r : ℕ) [NeZero n] :
    ∀ᶠ v : V in cofinite, adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v =
      GeneralLinearGroup.integralSubgroup (Fin r) (O v) := by
  filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n] with v hv
  simp [adelicTameLinearLevel, hv]

variable (n r : ℕ) [NeZero n]

/-- The restricted product of the local general linear groups over all completions, with the
tame levels, is the general linear group of the adele ring as a topological group. -/
def kpNumberFieldAdelicLinearHomeomorph :
    (Πʳ v : V, [GeneralLinear r (E v), adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v])
      ≃ₜ* AdelicGL K r :=
  (adelicLinearRestrictedHomeomorph O (adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r)
    (eventually_adelicTameLinearLevel_eq n r) isOpen_kpNumberFieldIntegralRings).trans
    (generalLinearContinuousMulEquiv kpNumberFieldAdeleEquiv
      kpNumberFieldAdeleHomeomorph.continuous kpNumberFieldAdeleHomeomorph.symm.continuous r)

/-- Each matrix entry of the image is the adele with the given local entries. -/
theorem kpNumberFieldAdelicLinearHomeomorph_apply
    (x : Πʳ v : V, [GeneralLinear r (E v), adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v])
    (a b : Fin r) :
    kpNumberFieldAdelicLinearHomeomorph n r x a b =
      kpNumberFieldAdeleEquiv (adelicLinearOfRestricted O _ (eventually_adelicTameLinearLevel_eq n r) x a b) :=
  rfl

/-- The rational diagonal of the restricted product goes to the rational points. -/
theorem kpNumberFieldAdelicLinearHomeomorph_diagonal
    (hK : ∀ᶠ v in cofinite, GeneralLinearGroup.integralSubgroup (Fin r) (O v) ≤
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v) (g : GeneralLinear r K) :
    kpNumberFieldAdelicLinearHomeomorph n r (adelicLinearDiagonal O kpNumberFieldAdeleDiagonal hK g) =
      AdelicGL.rational K r g := by
  have h := adelicLinearRestrictedEquiv_diagonal O
    (adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r) (eventually_adelicTameLinearLevel_eq n r)
    kpNumberFieldAdeleDiagonal hK g
  apply Units.ext
  apply Matrix.ext
  intro a b
  change kpNumberFieldAdeleEquiv ((adelicLinearRestrictedEquiv O _
    (eventually_adelicTameLinearLevel_eq n r)
      (adelicLinearDiagonal O kpNumberFieldAdeleDiagonal hK g) :
        Matrix (Fin r) (Fin r) (KPNumberFieldRestrictedAdeles (K := K))) a b) = _
  rw [h]
  exact kpNumberFieldAdeleEquiv_diagonal (g a b)

end NumberField

section Cover

open Langlands.Global
open NormalizedTwoCocycle.Extension (projection inl sectionMap)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K]

variable {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The projection of an adelic cover with the tame levels to the general linear group of the
adele ring. -/
def kpNumberFieldAdelicProjection : D.cocycle.Extension →* AdelicGL K r :=
  (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toMulEquiv.toMonoidHom.comp
    (projection D.cocycle)

theorem kpNumberFieldAdelicProjection_apply (x : D.cocycle.Extension) :
    kpNumberFieldAdelicProjection D x = kpNumberFieldAdelicLinearHomeomorph (K := K) n r x.right :=
  rfl

/-- The coefficients lie in the kernel of the projection. -/
theorem kpNumberFieldAdelicProjection_inl (a : A) :
    kpNumberFieldAdelicProjection D (inl D.cocycle a) = 1 := by
  rw [kpNumberFieldAdelicProjection_apply, NormalizedTwoCocycle.Extension.inl_right, map_one]

/-- An element lies in the kernel of the projection exactly when it is a coefficient. -/
theorem kpNumberFieldAdelicProjection_eq_one_iff (x : D.cocycle.Extension) :
    kpNumberFieldAdelicProjection D x = 1 ↔ x = inl D.cocycle x.left := by
  rw [kpNumberFieldAdelicProjection_apply, map_eq_one_iff _
    (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).injective]
  constructor
  · intro h
    exact NormalizedTwoCocycle.Extension.ext rfl h
  · intro h
    rw [h]
    rfl

theorem kpNumberFieldAdelicProjection_surjective :
    Function.Surjective (kpNumberFieldAdelicProjection D) := fun g =>
  ⟨sectionMap D.cocycle ((kpNumberFieldAdelicLinearHomeomorph (K := K) n r).symm g), by
    rw [kpNumberFieldAdelicProjection_apply]
    exact (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).apply_symm_apply g⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- With the quotient topology on the adelic cover, the projection to the general linear group
of the adele ring is a local homeomorphism when the local projections are local homeomorphisms
and the lifted levels are open at almost every place. -/
theorem kpNumberFieldAdelicProjection_isLocalHomeomorph
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    @IsLocalHomeomorph _ _ D.adelicTopology _ (kpNumberFieldAdelicProjection D) := by
  let := D.adelicTopology
  exact (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toHomeomorph.isLocalHomeomorph.comp
    (D.adelicProjection_isLocalHomeomorph hOpen hπ)

theorem kpNumberFieldAdelicProjection_isOpenMap
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    @IsOpenMap _ _ D.adelicTopology _ (kpNumberFieldAdelicProjection D) := by
  let := D.adelicTopology
  exact (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).isOpenMap

theorem kpNumberFieldAdelicProjection_continuous
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) :
    @Continuous _ _ D.adelicTopology _ (kpNumberFieldAdelicProjection D) := by
  let := D.adelicTopology
  exact (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).continuous

end Cover

section ArithmeticRationalLift

open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Global

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

/-- The rational splitting of the arithmetic-symbol cover projects to the rational points of
the adelic general linear group. -/
theorem kpNumberFieldAdelicProjection_rationalLift (g : GeneralLinear r K) :
    kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor g) =
        AdelicGL.rational K r g := by
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicRationalLift_right]
  exact kpNumberFieldAdelicLinearHomeomorph_diagonal n r _ g

end ArithmeticRationalLift

namespace WeilHilbertSymbol

open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Global

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

/-- The rational splitting of the cover built from the source Hilbert symbol projects to the
rational points of the adelic general linear group. -/
theorem kpNumberFieldAdelicProjection_rationalLift (g : GeneralLinear r K) :
    kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor g) =
        AdelicGL.rational K r g := by
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicRationalLift_right]
  exact kpNumberFieldAdelicLinearHomeomorph_diagonal n r _ g

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
