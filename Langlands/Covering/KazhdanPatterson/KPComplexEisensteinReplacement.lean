import Langlands.Covering.KazhdanPatterson.KPComplexReplacementRegularity
import Langlands.Covering.KazhdanPatterson.KPArchimedeanCell
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-! # Replacement and spherical expansion in the Eisenstein section space -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear r ℂ
local notation "Families" => V → (Fin r → ℂ) → G → ℂ


variable [IsTotallyComplex K]
variable {D} {j : KPComplexPlaceLiftFamily D}
local notation "q" => kpSplitComplexCoordinates D
local notation "J" => kpAdelicComplexLift D j
set_option hygiene false in
local notation "Sec" => ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
  (projection (D.localCocycle (.inr v)) (j v g)) = g
local notation "B" => kpSplitFinitePart j
variable {k : NumberField.InfinitePlace K → Fin r → ℤ} {s : NumberField.InfinitePlace K → Fin r → ℂ}
local notation "liftAt" => (fun (v : V) => MonoidHom.comp (D.localEmbedding (Sum.inr v)) (j v))
local notation "localSpace" => (fun (v : V) => principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v)))
open Filter
local notation "repl" => kpReplaceComplexFactors j

omit [NumberField K] [IsTotallyComplex K] in
private theorem triangular_weight {b : G} (hb : b ∈ upperTriangularSubgroup r ℂ) (v : V) :
    ∃ c : ℂ, ∀ φ ∈ localSpace v, ∀ x, φ (b * x) = c * φ x := by
  obtain ⟨d, hd⟩ := exists_diagonalUnitsGL_diag hb
  let a (i : Fin r) : ℂˣ := ⟨d.val i, d.inv i, congrFun d.val_inv i, congrFun d.inv_val i⟩
  let u : upperUnipotent r ℂ := ⟨_, inv_diagonalUnitsGL_mul_mem_upperUnipotent hb hd⟩
  have he : b = Iwasawa.diagonalUnits a * u.val := (mul_inv_cancel_left (diagonalUnitsGL d) b).symm
  refine ⟨principalSeriesCharacter ℂ r (kpComplexCharacterFamily (k v) (s v)) a, ?_⟩
  intro φ hφ x
  rw [he]
  exact hφ.2 a u x

private theorem split_weight {f : E → ℂ}
    (hl : ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v)
    {m : E} (hm : (p m).val.IsUpperTriangular) :
    ∃ c : ℂ, (∀ g, f (J (q m) * g) = c * f g) ∧
      ∀ F : V → G → ℂ, (∀ v, F v ∈ localSpace v) → ∀ x : V → G,
        (∏ v, F v (q m v * x v)) = c * ∏ v, F v (x v) := by
  have htri (v : V) : q m v ∈ upperTriangularSubgroup r ℂ := by
    intro i l hil
    rw [kpSplitComplexCoordinates_apply]
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v))
      (kpAdeleEval (.inr v) ((p m).val i l)) = 0
    rw [hm hil, map_zero]
    exact map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v))
  choose a ha using fun v => triangular_weight (k := k) (s := s) (htri v) v
  refine ⟨∏ v, a v, ?_, ?_⟩
  · have hs (v : V) (g : E) : f (J (Pi.mulSingle v (q m v)) * g) = a v * f g := by
      have h := ha v _ (hl v g) 1
      rw [kpAdelicComplexLift_single]
      simpa only [mul_one, map_one, one_mul, MonoidHom.comp_apply] using h
    let cut (S : Finset V) (v : V) := if v ∈ S then q m v else 1
    have H (S : Finset V) (g : E) : f (J (cut S) * g) = (∏ v ∈ S, a v) * f g := by
      induction S using Finset.induction_on with
      | empty =>
        have he : cut ∅ = 1 := funext fun _ => by simp [cut]
        rw [he, map_one, one_mul, Finset.prod_empty, one_mul]
      | @insert v S hv ih =>
        have he : cut (insert v S) = Pi.mulSingle v (q m v) * cut S := by
          funext w
          by_cases hw : w = v
          · subst w; simp [cut, hv]
          · simp [cut, hw]
        rw [he, map_mul, mul_assoc, hs, ih, Finset.prod_insert hv, mul_assoc]
    have he : cut Finset.univ = q m := funext fun _ => by simp [cut]
    simpa only [he] using H Finset.univ
  · intro F hF x
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ha v _ (hF v) (x v)

theorem kpReplaceComplexFactors_left (hj : Sec) {f : E → ℂ}
    (hl : ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v)
    (y : V → G) {F : V → G → ℂ} (hF : ∀ v, F v ∈ localSpace v)
    {m : E} (hm : (p m).val.IsUpperTriangular) {z : ℂ} (hz : ∀ g, f (m * g) = z * f g) (g : E) :
    repl f y F (m * g) = z * repl f y F g := by
  obtain ⟨c, hc, hprod⟩ := split_weight hl hm
  have h : c * f (B m * B g * J y) = z * f (B g * J y) := by
    rw [← hc, ← mul_assoc, ← mul_assoc,
      (kpAdelicComplexLift_commute hj _ (kpSplitFinitePart_mem hj m)).eq,
      kpSplitFinitePart_mul_lift, mul_assoc, hz]
  rw [kpReplaceComplexFactors, kpReplaceComplexFactors, kpSplitFinitePart_mul hj, map_mul]
  simp only [Pi.mul_apply]
  rw [hprod F hF (q g), mul_left_comm, ← mul_assoc, h, mul_assoc]

/-- Stability under taking a finite slice and inserting arbitrary compact-finite
complex factors with the prescribed inducing parameters. -/
def KPComplexEisensteinReplacement (S : Submodule ℂ (E → ℂ)) (j : KPComplexPlaceLiftFamily D)
    (k : V → Fin r → ℤ) (s : V → Fin r → ℂ) : Prop :=
  ∀ f ∈ S, ∀ (y : V → G) (F : V → G → ℂ),
    (∀ v, F v ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v)))
      (unitaryCompact ℂ r)) → kpReplaceComplexFactors j f y F ∈ S


variable (D) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)
local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

variable {ε : A →* ℂˣ}

set_option maxHeartbeats 900000 in
theorem kpComplexEisensteinReplacement (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hj : IsKPComplexPlaceSplitting D j)
    (hl : ∀ f ∈ S, ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v) :
    KPComplexEisensteinReplacement S j k s := by
  let := D.adelicTopology
  intro f hf y F hF
  have hsec : Sec := fun v => (hj v).2
  have hmem : ∀ v, F v ∈ localSpace v := fun v => (hF v).1
  have hleft {m : E} := kpReplaceComplexFactors_left hsec (hl f hf) y hmem (m := m)
  have hgen := kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hf.1
  obtain ⟨hc, hs, hlev⟩ := kpComplexReplacementRegularity hOpen hπ hj hf.1.1.1 hf.1.1.2.2.1 y
    (fun v => (hmem v).1)
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨-, -, -, hm, hu⟩ := (mem_borelInducedFunctions p U _
    (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp hf.1.1
  refine ⟨⟨⟨hc, hs, hlev, fun m e => ?_, fun h x e => ?_⟩, ?_⟩,
    kpReplaceComplexFactors_compactFinite hsec hgen y (fun v => (hF v).2)⟩
  · exact hleft ((BlockShape.singletons_mem_parabolic_iff _ _).mp
      (kpPowerCenterPreimage_le_borelPreimage D c m.2)) (hm m) e
  · have hb : (p (U.lift h x)).val.IsUpperTriangular := by
      rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl,
        U.isUnipotentLift h (Multiplicative.toAdd x)]
      exact (blockUnipotent_mem_upperUnipotent h _).1
    simpa only [one_mul] using hleft (z := 1) hb (fun g => by rw [hu h x, one_mul]) e
  · apply (mem_rationalTorusInvariantFunctions σ _).mpr
    intro t e
    have hb : (p (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t))).val.IsUpperTriangular := by
      intro i l hil
      have hil' : i ≠ l := (ne_of_lt (show l < i from hil)).symm
      change p _ i l = 0
      rw [hσ, AdelicGL.rational_apply, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
        Matrix.diagonal_apply_ne _ hil', map_zero]
    simpa only [one_mul] using hleft (z := 1) hb (fun g => by rw [hf.1.2 t g, one_mul]) e

/-- Spherical sections are spanned by products with simultaneously replaceable
complex factors, assuming the one-place principal series laws. -/
theorem kpComplexSphericalExpansion_of_principalSeries (hr : 0 < r)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hj : IsKPComplexPlaceSplitting D j)
    (hl : ∀ f ∈ S, ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v) :
    KPComplexSphericalExpansion D S j k s := by
  intro X sph f hf
  dsimp only [sph] at hf ⊢
  have hsec : Sec := fun v => (hj v).2
  obtain ⟨T, F, hF, he⟩ := kpComplexSphericalInterpolation hr hsec hf.1.2 (hl f hf.1)
  have hrep := kpComplexEisensteinReplacement D c hOpen hπ hA σ hσ ω hω hj hl f hf.1
  have hsph (y : V → G) (C : Families) (hC : ∀ v, IsKPComplexKFiniteFlatFamily (k v) (C v)) :
      repl f y (fun v => C v (s v)) ∈ S ∧ ∀ t ∈ D.liftedLevelAway X, ∀ x,
        repl f y (fun v => C v (s v)) (x * t) = repl f y (fun v => C v (s v)) x :=
    ⟨hrep y _ (fun v => (hC v).2 _), kpReplaceComplexFactors_spherical hsec y _ hf.2⟩
  rw [he]
  refine Submodule.sum_mem _ fun y _ => Submodule.subset_span ?_
  exact ⟨hsph y (F y) (hF y), _, F y, hF y, kpReplaceComplexFactors_factorization hsec f y _,
    fun C hC => ⟨_, hsph y C hC, kpReplaceComplexFactors_factorization hsec f y _⟩⟩

end Langlands.KazhdanPatterson
