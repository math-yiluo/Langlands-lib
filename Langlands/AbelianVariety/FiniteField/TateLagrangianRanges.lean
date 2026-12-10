import Langlands.AbelianVariety.FiniteField.TateFiniteModels
import Langlands.AbelianVariety.FiniteField.TateLatticeLimit
import Langlands.AbelianVariety.FiniteField.TateLatticeReduction
import Langlands.AbelianVariety.FiniteField.TateQuotientPolarizationDegree
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.Tate.RationalPrimeQuasiSection
import Langlands.AbelianScheme.Tate.RestrictedProductProof
import Mathlib.Data.Fintype.Pigeonhole

/-! # The ranges of rational Tate endomorphisms from isotropic lattices -/

noncomputable section

universe u

set_option autoImplicit false
set_option maxRecDepth 8192

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Pointwise TensorProduct nonZeroDivisors

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel AbelianScheme.Tate.PrimeAdic
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))}
  (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))

local notation "V" => Rational A Tₖ ℓ
local notation "Λ" => Integral A Tₖ ℓ
local notation "i" => toRational A Tₖ ℓ

private theorem range_pow_lsmul (n : ℕ) :
    LinearMap.range (LinearMap.lsmul ℤ_[ℓ] Λ ((ℓ ^ n : ℕ) : ℤ_[ℓ])) =
      (ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] Λ) := by
  rw [Nat.cast_pow]
  ext x
  rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, Submodule.mem_top, hz⟩, fun ⟨z, _, hz⟩ => ⟨z, hz⟩⟩

set_option maxHeartbeats 1500000 in
private theorem image_rationalMap_eq_of_quotientIso {m n : ℕ}
    {M : Submodule ℤ_[ℓ] (Level A Tₖ ℓ m)} {N : Submodule ℤ_[ℓ] (Level A Tₖ ℓ n)}
    (Q : TatePrimeQuotient A ℓ m M) (Q' : TatePrimeQuotient A ℓ n N)
    (e : Q.D.B ≅ Q'.D.B) :
    let f := (((ℓ ^ m : ℕ) : ℚ_[ℓ])⁻¹) • rationalMap Tₖ ℓ (Q.D.q ≫ e.hom ≫ Q'.reverse)
    f '' (↑((LinearMap.range (map Tₖ ℓ Q.reverse)).map i) : Set V) =
      (↑((LinearMap.range (map Tₖ ℓ Q'.reverse)).map i) : Set V) := by
  let f := (((ℓ ^ m : ℕ) : ℚ_[ℓ])⁻¹) • rationalMap Tₖ ℓ (Q.D.q ≫ e.hom ≫ Q'.reverse)
  have hpow : ((ℓ ^ m : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
  have hf : f.comp (rationalMap Tₖ ℓ Q.reverse) = rationalMap Tₖ ℓ (e.hom ≫ Q'.reverse) := by
    change (_ • rationalMap Tₖ ℓ (Q.D.q ≫ e.hom ≫ Q'.reverse)).comp _ = _
    rw [LinearMap.smul_comp, ← rationalMap_comp, ← Category.assoc, Q.reverse_q,
      Preadditive.nsmul_comp, Category.id_comp, rationalMap_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, inv_mul_cancel₀ hpow, one_smul]
  have he : Function.Surjective (map Tₖ ℓ e.hom) := by
    intro x
    refine ⟨map Tₖ ℓ e.inv x, ?_⟩
    have hcomp : (map Tₖ ℓ e.hom).comp (map Tₖ ℓ e.inv) = LinearMap.id := by
      rw [← map_comp, e.inv_hom_id, map_id]
    exact congrArg (fun g : Integral Q'.D.B Tₖ ℓ →ₗ[ℤ_[ℓ]] _ => g x) hcomp
  have hi {B : AbelianScheme Sₖ} (v : B ⟶ A) (x : Integral B Tₖ ℓ) :
      rationalMap Tₖ ℓ v (toRational B Tₖ ℓ x) = i (map Tₖ ℓ v x) := rfl
  have h (x : Integral Q.D.B Tₖ ℓ) :
      f (i (map Tₖ ℓ Q.reverse x)) = i (map Tₖ ℓ Q'.reverse (map Tₖ ℓ e.hom x)) := by
    rw [← hi, ← LinearMap.comp_apply, hf, hi, map_comp]
    rfl
  change f '' (↑((LinearMap.range (map Tₖ ℓ Q.reverse)).map i) : Set V) = _
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨map Tₖ ℓ e.hom x, rfl⟩, (h x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := he x
    exact ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, h z⟩

set_option maxHeartbeats 3000000 in
/-- A Galois-stable isotropic subspace of half the Tate rank is the range of
an endomorphism in any linear subspace containing the actual Tate endomorphisms. -/
theorem exists_tateRange_of_isotropic
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (hℓ : (ℓ : k) ≠ 0) (hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)))
    (g : ℕ) (hg : A.HasRelativeDimension g) (L : LineBundle A.X.left) (hL : L.IsAmple)
    (hfin : TateFinitenessHypothesis P A (fieldMumfordDegreeIndex A L) ℓ)
    (U : Submodule ℚ_[ℓ] V) (hUdim : Module.finrank ℚ_[ℓ] U = g)
    (hiso : ∀ x ∈ U, ∀ y ∈ U,
      tateRationalWeilForm P W compatibility ℓ hℓ (lineBundleMumford P A W L) x y = 0)
    (hstable : ∀ (σ : Gal(AlgebraicClosure k/k)) (x : Λ),
      i (monodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ
        (primePower_isUnit ℓ hℓu) (galoisToFundamentalGroup σ) x) ∈ U ↔ i x ∈ U)
    (E : Submodule ℚ_[ℓ] (Module.End ℚ_[ℓ] V))
    (hE : ∀ f : A ⟶ A, rationalMap Tₖ ℓ f ∈ E) :
    ∃ f ∈ E, LinearMap.range f = U := by
  classical
  obtain ⟨⟨b⟩, hV, _⟩ := geometricPrimeAdicRank Sₖ A g hg ℓ hℓu (AlgebraicClosure k) sₖ
  let : Module.Finite ℚ_[ℓ] V := hV
  let : Module.Finite ℤ_[ℓ] Λ := Module.Finite.equiv b
  let : Module.Free ℤ_[ℓ] Λ := Module.Free.of_equiv b
  let : Module.IsTorsionFree ℤ_[ℓ] Λ := inferInstance
  let : IsLocalizedModule ℤ_[ℓ]⁰ i :=
    GroupScheme.Tate.PrimeAdic.isLocalizedModule_toRational A.toGrp Tₖ ℓ
  have hi : Function.Injective i :=
    GroupScheme.Tate.PrimeAdic.toRational_injective A.toGrp Tₖ ℓ
  let I := integralIntersection i U
  let H (n : ℕ) := (I ⊔ (ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] Λ)).map i
  have hH : Antitone H := by
    intro m n hmn
    apply Submodule.map_mono
    apply sup_le_sup_left
    intro x hx
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(ℓ : ℤ_[ℓ]) ^ r • z, Submodule.mem_top, by rw [smul_smul, ← pow_add]⟩
  let hLat (n : ℕ) : Submodule.IsLattice ℚ_[ℓ] (H n) := by
    refine ⟨(IsNoetherian.noetherian _).map i, ?_⟩
    rw [eq_top_iff, ← span_integralIntersection i (⊤ : Submodule ℚ_[ℓ] V), Submodule.span_le]
    rintro _ ⟨x, _, rfl⟩
    have hx : (ℓ : ℤ_[ℓ]) ^ n • x ∈ (ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] Λ) :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, Submodule.mem_top, rfl⟩
    have hmem : i ((ℓ : ℤ_[ℓ]) ^ n • x) ∈ Submodule.span ℚ_[ℓ] (H n : Set V) :=
      Submodule.subset_span ⟨_, Submodule.mem_sup_right hx, rfl⟩
    rw [map_smul, ← algebraMap_smul ℚ_[ℓ], map_pow, map_natCast] at hmem
    exact ((Submodule.span ℚ_[ℓ] (H n : Set V)).smul_mem_iff
      (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))).mp hmem
  let M (n : ℕ) := I.map (evaluation A Tₖ ℓ n)
  let lam := lineBundleMumford P A W L
  have hpol := lineBundleMumford_isPolarization_overField P W L hL
  let Q (n : ℕ) : TatePrimeQuotient A ℓ n (M n) :=
    Classical.choice (nonempty_tatePrimeQuotient_of_stable P W lam hpol ℓ hℓu n I hstable)
  have hHr (n : ℕ) : H n = (LinearMap.range (map Tₖ ℓ (Q n).reverse)).map i := by
    rw [(Q n).range_reverse_eq_sup I, range_pow_lsmul ℓ n]
  have hcard (n : ℕ) : Nat.card (M n) = (ℓ ^ n) ^ g := by
    rw [← hUdim]
    exact natCard_map_integralIntersection i hi U (evaluation A Tₖ ℓ n) n
      ((ker_tatePrimeEvaluation A ℓ n).trans (range_pow_lsmul ℓ n))
  have hM (n : ℕ) : ∀ x ∈ M n, ∀ y ∈ M n, tateFiniteWeilForm P W lam (ℓ ^ n) x y = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact tateFiniteWeilForm_eq_zero_of_tateRationalWeilForm_eq_zero P W compatibility ℓ hℓ
      lam n x y (hiso (i x) hx (i y) hy)
  obtain ⟨C, hC⟩ := hfin
  have hmodels (n : ℕ) : ∃ B : C, Nonempty ((Q n).D.B ≅ B.val) := by
    let W' := DualWitness.ofQuasiSeparated (Q n).D.B
    obtain ⟨μ, hμ, hdegree⟩ := (Q n).exists_polarization_same_degree
      P compatibility W L hL hg ℓ hℓ n W' (hM n) (hcard n)
    have hdeg : ∃ r : ℕ, ∀ a : A.X.left, (hom (Q n).reverse).finrank a = ℓ ^ r := by
      refine ⟨n * g, fun a => ?_⟩
      rw [pow_mul]
      exact (Q n).finrank_reverse_of_card hg hℓ (hcard n) a
    obtain ⟨B, hB, he⟩ := hC _ W' μ (Q n).reverse hμ hdegree
      ((Q n).reverse_isogeny_etale ℓ hℓ n).1 hdeg
    exact ⟨⟨B, hB⟩, he⟩
  choose model hm using hmodels
  obtain ⟨B, hB⟩ := Finite.exists_infinite_fiber model
  have hcofinal : ¬BddAbove (model ⁻¹' {B}) := (Set.infinite_coe_iff.mp hB).not_bddAbove
  obtain ⟨m, hmB, _⟩ := not_bddAbove_iff.mp hcofinal 0
  have himages : CofinalLatticeImages E H m := by
    intro n
    obtain ⟨j, hjB, hmn⟩ := not_bddAbove_iff.mp hcofinal (m + n)
    let e := (hm m).some.trans (eqToIso (congrArg Subtype.val
      ((Set.mem_singleton_iff.mp hmB).trans (Set.mem_singleton_iff.mp hjB).symm)) ≪≫ (hm j).some.symm)
    refine ⟨j, hmn.le, (((ℓ ^ m : ℕ) : ℚ_[ℓ])⁻¹) •
      rationalMap Tₖ ℓ ((Q m).D.q ≫ e.hom ≫ (Q j).reverse), E.smul_mem _ (hE _), ?_⟩
    rw [hHr m, hHr j]
    exact image_rationalMap_eq_of_quotientIso ℓ (Q m) (Q j) e
  let : ∀ n, Submodule.IsLattice ℚ_[ℓ] (H n) := hLat
  obtain ⟨f, hf, hfr⟩ := exists_range_eq_span_iInf_of_latticeImages E H hH m himages
  refine ⟨f, hf, hfr.trans ?_⟩
  change Submodule.span ℚ_[ℓ]
    (↑(⨅ n, (I ⊔ (ℓ : ℤ_[ℓ]) ^ n • ⊤).map i) : Set V) = U
  rw [← Submodule.map_iInf i hi, iInf_integralIntersection_sup_pow_smul]
  exact span_integralIntersection i U

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.range_pow_lsmul
#print axioms Langlands.AbelianVariety.image_rationalMap_eq_of_quotientIso
#print axioms Langlands.AbelianVariety.exists_tateRange_of_isotropic
