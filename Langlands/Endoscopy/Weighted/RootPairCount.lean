import Langlands.Endoscopy.Weighted.RootPairClasses

/-! # Class sums supported on one coroot line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open RationalLie GeometricLie StableOrbit LocalDuality Representation
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000
open scoped ENNReal

variable {D : BasedDatum} {Δ : Type*} [Group Δ] {M : Set D.I} {i : D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Finite Δ] {π : UnramifiedQuotient F Δ} {Z : ToralPoint D (SeparableClosure F)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {d : ℝ} {n : ℤ}
local notation "Ω" => SeparableClosure F

namespace LocalLieFamily.OrdinaryChart
variable {act : Δ →* D.datum.Aut} {C : LocalLevi π act M} {U : LocalLieFamily C e}
  {b : RegularParameter π act M} (A : U.OrdinaryChart b Z)

theorem root_fixed_of_square
    (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
    (ha : ∀ g, (act g).indexEquiv '' M = M)
    (ht : ToralPoint.OnePair F Z M i d) (r : ToralPoint.RootSquare F Z i n)
    (hs : IsSquare r.value) (τ : Gal(Ω/F)) :
    latticeAction A.characters τ (D.datum.root i) = D.datum.root i := by
  have hc := A.chart (conjugateToralChart _ _ _ _ _)
  apply (hc.root_pair hr ha ht τ).resolve_right
  intro h
  have he := (hc τ).2 (D.datum.root i)
  rw [h, map_neg, r.isSquare_iff.mp hs τ] at he
  have h₂ : (2 : Ω) ≠ 0 := PinnedOrbit.two_ne_zero (p := C.Q.toSplitPinning) C.weylG
    (C.A.index.symm ⟨i, Set.mem_univ _⟩)
  have hz := (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left h₂
  have ho := ht.order
  rw [hz, AddValuation.map_zero] at ho
  exact WithTop.top_ne_coe ho

/-- An invariant root pairs with every coroot lift of a torsion class by zero. -/
theorem corootClass_torsion_of_fixed
    (hf : ∀ τ, latticeAction A.characters τ (D.datum.root i) = D.datum.root i)
    (m : ℤ) (ht : A.corootClass i m ∈ Submodule.torsion ℤ _) : m = 0 := by
  let φ := (D.datum.toLinearMap (D.datum.root i)).comp A.cocharacters.symm.toLinearMap
  have hφ (τ : Gal(Ω/F)) : φ.comp (torusAction F Ω A.T τ) = φ := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := A.cocharacters.surjective x
    have h := A.dual_action τ (D.datum.root i) y
    rw [hf] at h
    simpa only [φ, cocharacterAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
      using h
  let ψ := Coinvariants.lift (torusAction F Ω A.T) φ hφ
  have he : ψ (A.corootClass i m) = m * 2 := by
    change φ (A.cocharacters (m • D.datum.coroot i)) = m * 2
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      map_zsmul, RootPairing.root_coroot_two, zsmul_eq_mul, Int.cast_id]
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp ht
  change (a : ℤ) • A.corootClass i m = 0 at ha
  have hz := congrArg ψ ha
  rw [map_zsmul, he, map_zero, zsmul_eq_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (nonZeroDivisors.coe_ne_zero a))).resolve_right
    two_ne_zero

theorem corootClasses_eq_singleton (hM : IsQuasiSplit C.M)
    (hf : ∀ τ, latticeAction A.characters τ (D.datum.root i) = D.datum.root i) :
    A.corootClasses i = {U.distinguished b} := by
  ext c
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hinj, hidx⟩ := A.ordinary_index hM
    have ht := ((hidx _).mp ⟨c, hm.symm⟩).1
    rw [A.corootClass_torsion_of_fixed hf m ht, A.corootClass_eq_smul, zero_smul] at hm
    exact hinj (hm.symm.trans A.index_distinguished.symm)
  · rintro (rfl : c = _)
    exact ⟨0, by rw [A.corootClass_eq_smul, zero_smul, A.index_distinguished]⟩

end LocalLieFamily.OrdinaryChart

attribute [local instance] affine_cell affine_cell_source finiteType_cell

namespace LocalLieFamily
variable {act : Δ →* D.datum.Aut} {C : LocalLevi π act M} (U : LocalLieFamily C e)
  (h : U.Normalized) (b : RegularParameter π act M)
local notation "R₀" => U.faceRow h.integral.pinning (C.chartVector 0) (Eq.ge (C.chart_zeros 0)) b

/-- Rational classes with an integral translate in the base Levi cell. -/
def baseSupport : Set (LeviClasses (U.y b)) :=
  {c | ∃ g : (R₀).row.G, g⁻¹ • (R₀).row.point c ∈ (R₀).row.U}

/-- The base coset count of one class with the standard normalizations. -/
def baseCosetCount (c : LeviClasses (U.y b)) : ℝ≥0∞ :=
  (R₀).cosetCount (U.faceMeasures_standard h.integral.pinning (C.chartVector 0)
    (Eq.ge (C.chart_zeros 0)) b h.standard) c

theorem baseCosetCount_zero {c : LeviClasses (U.y b)} (hc : c ∉ U.baseSupport h b) :
    U.baseCosetCount h b c = 0 := by
  unfold baseCosetCount RationalLie.CellRow.cosetCount LieSumData.cosetCount
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_) tsum_zero
  intro a
  rw [Set.indicator_of_notMem (fun ha => hc ⟨a.out, ha⟩), zero_mul]

theorem baseCount_on (χ : LeviClasses (U.y b) → ℂ) (s : Finset (LeviClasses (U.y b)))
    (hs : U.baseSupport h b ⊆ (s : Set _)) :
    U.baseCount h.integral.pinning h.standard b χ =
      ∑ c ∈ s, χ c * ((U.baseCosetCount h b c).toReal : ℂ) := by
  let := (U.orbit b).finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  symm
  refine Finset.sum_subset (Finset.subset_univ s) ?_
  intro c _ hc
  rw [U.baseCosetCount_zero h b (fun h' => hc (hs h')), ENNReal.toReal_zero, Complex.ofReal_zero,
    mul_zero]

theorem baseCount_congr_on (χ χ' : LeviClasses (U.y b) → ℂ)
    (he : Set.EqOn χ χ' (U.baseSupport h b)) :
    U.baseCount h.integral.pinning h.standard b χ = U.baseCount h.integral.pinning h.standard b χ' := by
  classical
  let := (U.orbit b).finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  have hs : U.baseSupport h b ⊆ (↑(Finset.univ : Finset (LeviClasses (U.y b))) : Set _) :=
    fun _ _ => Finset.mem_univ _
  rw [U.baseCount_on h b χ _ hs, U.baseCount_on h b χ' _ hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ U.baseSupport h b
  · rw [he hc]
  · rw [U.baseCosetCount_zero h b hc, ENNReal.toReal_zero, Complex.ofReal_zero, mul_zero, mul_zero]

end LocalLieFamily

namespace RootInduction
variable {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S : Set D.I}
  (E : RootInduction ρ σ S M) (f : Δ →* Γ) {C : LocalLevi π (σ.comp f) M}
  (U : LocalLieFamily C e) {b : RegularParameter π (ρ.comp f) S}
  (A : U.OrdinaryChart (E.localImage f b) Z)
  (h : U.Normalized)
local notation "bₘ" => E.localImage f b
local notation "χ" => Exists.choose (E.local_character f U b)
local notation "o" => U.distinguished (bₘ)

theorem baseCount_of_square (ht : ToralPoint.OnePair F Z M i d)
    (r : ToralPoint.RootSquare F Z i n) (hs : IsSquare r.value)
    (hc : U.baseSupport h (bₘ) ⊆ A.corootClasses i) :
    U.baseCount h.integral.pinning h.standard (bₘ) (χ) =
      ((U.baseCosetCount h (bₘ) (o)).toReal : ℂ) := by
  classical
  have hf := A.root_fixed_of_square (fun j hj k hk => (E.levi_reflects j hj k).mpr hk)
    (fun g => E.levi.2 (f g)) ht r hs
  rw [A.corootClasses_eq_singleton h.levi hf] at hc
  rw [U.baseCount_on h (bₘ) (χ) {(o)} (by simpa only [Finset.coe_singleton] using hc),
    Finset.sum_singleton]
  erw [E.local_character_distinguished f U b, one_mul]

theorem baseCount_of_nonsquare (hz : toralOrbit S Z = b.val) (hi : i ∉ S)
    (ht : ToralPoint.OnePair F Z M i d) (r : ToralPoint.RootSquare F Z i n)
    (hn : ¬ IsSquare r.value) (hc : U.baseSupport h (bₘ) ⊆ A.corootClasses i) :
    ∃ c, A.corootClass i 1 = A.index c ∧ c ≠ (o) ∧
      U.baseCount h.integral.pinning h.standard (bₘ) (χ) =
        ((U.baseCosetCount h (bₘ) (o)).toReal : ℂ) - ((U.baseCosetCount h (bₘ) c).toReal : ℂ) := by
  classical
  obtain ⟨c, hidx, he, hne, hw⟩ := E.classes_of_nonsquare f U A h.levi hz hi ht r hn
  rw [he] at hc
  refine ⟨c, hidx, hne, ?_⟩
  rw [U.baseCount_on h (bₘ) (χ) {(o), c}
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hc),
    Finset.sum_insert (by exact Finset.notMem_singleton.mpr hne.symm), Finset.sum_singleton]
  erw [E.local_character_distinguished f U b, hw, one_mul, neg_one_mul, sub_eq_add_neg]

theorem baseCount_of_internal (hz : toralOrbit S Z = b.val) (hi : i ∈ S)
    (hc : U.baseSupport h (bₘ) ⊆ A.corootClasses i) :
    U.baseCount h.integral.pinning h.standard (bₘ) (χ) =
      U.baseCount h.integral.pinning h.standard (bₘ) (fun _ => 1) := by
  apply U.baseCount_congr_on h
  intro c hmem
  obtain ⟨m, hm⟩ := hc hmem
  exact E.local_character_internal f U A hz hi hm

end RootInduction
end Langlands.Endoscopy.Weighted
