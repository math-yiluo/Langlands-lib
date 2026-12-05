import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerStatement
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesProof
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame

/-! # The standard genuine intertwiner on the spherical line -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection permutationInversions
  permutationInversionCount)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (residueUnit lt_of_succ lt_of_simpleReflection_lt)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Inversion sets and a right descent -/

section Inversions

variable {m : ℕ} {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) {w : Equiv.Perm (Fin (m + 1))}

include hk in
/-- If `s = s_{k k'}` is a right descent of `w s`, then `s` maps every root inverted by `w` to a
root other than `(k, k')` inverted by `w s`. -/
theorem simpleReflection_mem_permutationInversions_mul
    (hdesc : (w * simpleReflection k k') k' < (w * simpleReflection k k') k)
    {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ permutationInversions (m + 1) w) :
    (simpleReflection k k' ij.1, simpleReflection k k' ij.2) ∈
        permutationInversions (m + 1) (w * simpleReflection k k') ∧
      (simpleReflection k k' ij.1, simpleReflection k k' ij.2) ≠ (k, k') := by
  obtain ⟨i, j⟩ := ij
  have hss : ∀ a, simpleReflection k k' (simpleReflection k k' a) = a := fun a =>
    Equiv.swap_apply_self k k' a
  rw [GeneralLinear.mem_permutationInversions_iff] at hij ⊢
  obtain ⟨hij, hw⟩ := hij
  have hne : ¬(i = k ∧ j = k') := by
    rintro ⟨rfl, rfl⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hdesc
    exact lt_asymm hdesc hw
  refine ⟨⟨lt_of_simpleReflection_lt hk hij hne, ?_⟩, fun h => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hss, hss]
    exact hw
  · simp only [Prod.mk.injEq] at h
    have h1 := hss i
    have h2 := hss j
    rw [h.1, simpleReflection, Equiv.swap_apply_left] at h1
    rw [h.2, simpleReflection, Equiv.swap_apply_right] at h2
    rw [← h1, ← h2] at hij
    exact lt_asymm hij (lt_of_succ hk)

include hk in
/-- A product over the roots inverted by `w s`, for a right descent `s = s_{k k'}` of `w s`, is
the factor at `(k, k')` times the product over the roots inverted by `w`, transported by `s`. -/
theorem prod_permutationInversions_mul_simpleReflection {M : Type*} [CommMonoid M]
    (hdesc : (w * simpleReflection k k') k' < (w * simpleReflection k k') k)
    (φ : Fin (m + 1) → Fin (m + 1) → M) :
    ∏ ij ∈ permutationInversions (m + 1) (w * simpleReflection k k'), φ ij.1 ij.2 =
      φ k k' * ∏ ij ∈ permutationInversions (m + 1) w,
        φ (simpleReflection k k' ij.1) (simpleReflection k k' ij.2) := by
  classical
  have hss : ∀ a, simpleReflection k k' (simpleReflection k k' a) = a := fun a =>
    Equiv.swap_apply_self k k' a
  have hmem : (k, k') ∈ permutationInversions (m + 1) (w * simpleReflection k k') := by
    rw [GeneralLinear.mem_permutationInversions_iff]
    exact ⟨lt_of_succ hk, hdesc⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1
  symm
  refine Finset.prod_nbij' (fun ij => (simpleReflection k k' ij.1, simpleReflection k k' ij.2))
    (fun ij => (simpleReflection k k' ij.1, simpleReflection k k' ij.2)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨h1, h2⟩ := simpleReflection_mem_permutationInversions_mul hk hdesc hij
    exact Finset.mem_erase.mpr ⟨h2, h1⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨hne, hij⟩ := Finset.mem_erase.mp hij
    rw [GeneralLinear.mem_permutationInversions_iff] at hij ⊢
    obtain ⟨hij, hw⟩ := hij
    have hne' : ¬(i = k ∧ j = k') := fun h => hne (Prod.ext h.1 h.2)
    refine ⟨lt_of_simpleReflection_lt hk hij hne', ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hw
    exact hw
  · rintro ⟨i, j⟩ -
    simp only [hss]
  · rintro ⟨i, j⟩ -
    simp only [hss]
  · rintro ⟨i, j⟩ -
    rfl

end Inversions

/-! ### Weyl twists of canonical tame data -/

theorem comp_mem_scalarPiSubgroup {U : Type*} [CommGroup U] {r : ℕ} {Γ₁ Γ₂ : Subgroup U}
    {t : Fin r → U} (w : Equiv.Perm (Fin r)) :
    t ∘ w ∈ scalarPiSubgroup Γ₁ Γ₂ ↔ t ∈ scalarPiSubgroup Γ₁ Γ₂ := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun j => ?_⟩
    simpa using h (w.symm j)
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun j => h (w j)⟩

section WeylTwist

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by a lift of the permutation matrix of `w` permutes the diagonal coordinates. -/
theorem torusUnits_torusPermutationConj (hg : projection σ g = permutation (m + 1) F w)
    (x : leviPreimage (BlockShape.singletons (m + 1)) σ) :
    torusUnits σ (torusPermutationConj σ hg x) = torusUnits σ x ∘ w := by
  apply torusUnits_eq_of_projection_eq σ
  rw [torusPermutationConj_apply_coe, map_mul, map_mul, map_inv, hg,
    ← diagonalUnits_kpTorusCoordinates σ x]
  exact permutation_inv_conj_diagonalUnits w _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The tame inducing subgroup is stable under conjugation by lifts of permutation matrices. -/
theorem kpTameInducingSubgroup_comap_torusPermutationConj (c : ℤ)
    (hg : projection σ g = permutation (m + 1) F w) :
    (kpTameInducingSubgroup σ c).comap (torusPermutationConj σ hg).toMonoidHom =
      kpTameInducingSubgroup σ c := by
  ext x
  simp only [kpTameInducingSubgroup, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
  rw [torusUnits_torusPermutationConj, comp_mem_scalarPiSubgroup]

/-- The Weyl pullback of a canonical tame datum by a lift in the lifted integral subgroup is
canonical tame. -/
theorem KPPrincipalSeriesCharacter.IsCanonicalTame.weylTwist
    {P : KPPrincipalSeriesCharacter σ D ε} {c : ℤ} (hP : P.IsCanonicalTame σ D c)
    (hg : projection σ g = permutation (m + 1) F w) (hgK : g ∈ D.lift.range) :
    (P.weylTwist hg).IsCanonicalTame σ D c := by
  refine ⟨?_, fun x hx => ?_⟩
  · change P.subgroup.comap (torusPermutationConj σ hg).toMonoidHom = _
    rw [hP.1, kpTameInducingSubgroup_comap_torusPermutationConj]
  · change P.character _ = 1
    exact hP.2 _ (mul_mem (mul_mem (inv_mem hgK) hx) hgK)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Weyl twist of an unramified central character is unramified. -/
theorem IsKPUnramifiedCentralCharacter.kpWeylTwist {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
    {ω : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σ) →* ℂˣ}
    (hω : IsKPUnramifiedCentralCharacter σ H c hA hσ ω)
    (hg : projection σ g = permutation (m + 1) F w) :
    IsKPUnramifiedCentralCharacter σ H c hA hσ (kpWeylTwist σ hg ω) := by
  intro t ht
  have h := DFunLike.congr_fun (kpTorusPowerSection_weyl σ H c n hA hσ hg) t
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h
  rw [kpWeylTwist_apply, h]
  exact hω _ fun i => ht (w i)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The Weyl twist of a normalized central character is normalized. -/
theorem IsKPNormalizedCentralCharacter.kpWeylTwist
    {ω : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σ) →* ℂˣ}
    (hω : IsKPNormalizedCentralCharacter σ D ω) (hg : projection σ g = permutation (m + 1) F w) :
    IsKPNormalizedCentralCharacter σ D (kpWeylTwist σ hg ω) := by
  intro z hz hzK
  have he : Subgroup.centerCongr (torusPermutationConj σ hg) z = z := by
    apply Subtype.ext (Subtype.ext ?_)
    change g⁻¹ * z.val.val * g = z.val.val
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp hz g, inv_mul_cancel_left]
  rw [kpWeylTwist_apply, he]
  exact hω z hz hzK

/-- The central character of an inducing datum is continuous. -/
theorem KPPrincipalSeriesCharacter.centralCharacter_continuous
    (P : KPPrincipalSeriesCharacter σ D ε) : letI := D.topology; Continuous P.centralCharacter := by
  let : TopologicalSpace σ.Extension := D.topology
  exact P.continuous_character.comp (continuous_subtype_val.subtype_mk _)

/-- An intertwiner maps vectors fixed by a subgroup to vectors fixed by it. -/
theorem map_mem_fixedVectors_of_intertwiner {hn : (n : F) ≠ 0}
    {P Q : KPPrincipalSeriesCharacter σ D ε} (I : KPPrincipalSeriesIntertwiner hn P Q)
    {K : Subgroup σ.Extension} {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology; f ∈ fixedVectors (P.principalSeries hn).obj.representation K) :
    letI := D.topology; I f ∈ fixedVectors (Q.principalSeries hn).obj.representation K := by
  let : TopologicalSpace σ.Extension := D.topology
  refine (Representation.mem_invariants _ _).mpr fun x => ?_
  change (Q.principalSeries hn).obj.representation x.val (I f) = I f
  rw [← I.isIntertwining]
  exact congrArg I ((Representation.mem_invariants _ f).mp hf x)

end WeylTwist

/-! ### The spherical value of the standard intertwiner -/

section Factors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The rank-one factor `m (1 - q⁻¹ χ(π)) / (1 - χ(π))`, where `q` is the residue cardinality
and `m` a Haar mass of the valuation ring. -/
def kpSphericalRankOneFactor (mass : ℝ) (π : Fˣ) (χ : Fˣ →* ℂˣ) : ℂ :=
  (mass : ℂ) * ((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ * (χ π : ℂ)) / (1 - (χ π : ℂ)))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRootDiagonal_mem_unitGroup {r : ℕ} (i j : Fin r) {a : Fˣ} (ha : a ∈ FML.unitGroup F)
    (l : Fin r) : kpRootDiagonal i j a l ∈ FML.unitGroup F := by
  have hs : ∀ (p : Fin r), (Pi.mulSingle p a : Fin r → Fˣ) l ∈ FML.unitGroup F := by
    intro p
    by_cases h : l = p
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact ha
    · rw [Pi.mulSingle_eq_of_ne h]
      exact one_mem _
  change (Pi.mulSingle i a * (Pi.mulSingle j a)⁻¹ : Fin r → Fˣ) l ∈ FML.unitGroup F
  exact mul_mem (hs i) (inv_mem (hs j))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpInverseTateFactor_of_unramified (π : Fˣ) {χ : Fˣ →* ℂˣ}
    (hχ : ∀ a ∈ FML.unitGroup F, χ a = 1) : kpInverseTateFactor π χ = 1 - (χ π : ℂ) := by
  unfold kpInverseTateFactor
  split_ifs
  rfl

/-- For characters trivial on the integral units, the factor of Kazhdan–Patterson is the product
of the rank-one factors. -/
theorem kpSphericalIntertwiningScalar_eq_prod {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (mass : ℝ)
    {r : ℕ} (w : Equiv.Perm (Fin r)) (χ : Fin r → Fin r → Fˣ →* ℂˣ)
    (hχ : ∀ i j, ∀ a ∈ FML.unitGroup F, χ i j a = 1) :
    kpSphericalIntertwiningScalar π mass w χ =
      ∏ ij ∈ permutationInversions r w, kpSphericalRankOneFactor mass π (χ ij.1 ij.2) := by
  refine Finset.prod_congr rfl fun ij _ => ?_
  have habs : ∀ a ∈ FML.unitGroup F, (kpAbsoluteValueCharacter F * χ ij.1 ij.2) a = 1 := by
    intro a ha
    rw [MonoidHom.mul_apply, hχ _ _ a ha, mul_one]
    apply Units.ext
    rw [kpAbsoluteValueCharacter_apply, LocalField.residueNormalizedAbsoluteValue_unit F a ha]
    simp
  rw [kpInverseTateFactor_of_unramified π habs, kpInverseTateFactor_of_unramified π (hχ _ _),
    MonoidHom.mul_apply, Units.val_mul, kpAbsoluteValueCharacter_apply,
    LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, kpSphericalRankOneFactor,
    GeneralLinear.PositiveSpherical.residueUnit_val]
  push_cast
  ring

end Factors

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- For a lift of the identity in the lifted integral subgroup, the standard intertwiner does not
change the value at `1` of a spherical vector. -/
theorem scalarValue_one_of_hasKPIntertwiningIntegral_one
    {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F 1) (hgK : g ∈ D.lift.range)
    (μF : @Measure F (borel F)) {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) :
    (P.weylTwist hg).scalarValue hn (I f) 1 = P.scalarValue hn f 1 := by
  let : MeasurableSpace F := borel F
  have hlift : ∀ X, kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X = 1 := by
    intro X
    rw [kpInversionLift]
    exact (congrArg (kpUpperUnipotentLift σ hn)
      (Subtype.ext (GeneralLinear.PositiveSpherical.inversionCoordinates_symm_one X) :
        (_ : GeneralLinear.upperUnipotent (m + 1) F) = 1)).trans (map_one _)
  have hfun : (fun X => P.scalarValue hn f
      (g⁻¹ * (⟨kpInversionLift σ hn (1 : Equiv.Perm (Fin (m + 1))) X, kpInversionLift_mem hg X⟩ :
        kpIntertwiningSubgroup σ D hn g).val * 1)) = fun _ => P.scalarValue hn f 1 := by
    funext X
    change P.scalarValue hn f (g⁻¹ * kpInversionLift σ hn 1 X * 1) = _
    rw [hlift X, mul_one, mul_one]
    have h := P.scalarValue_mul_of_mem_fixedVectors hn hf 1 (inv_mem hgK)
    rwa [one_mul] at h
  rw [(hI f 1).2, integral_kpInversionMeasure hg μF, hfun,
    Measure.pi_of_empty (x := isEmptyElim), integral_const]
  simp

end KPPrincipalSeriesCharacter

/-- The value at `1` of the standard intertwiner of a lift `g` of `w` in the lifted integral
subgroup, on a spherical vector of a canonical tame datum, is the product over the roots inverted
by `w` of the rank-one factors, times the value of the vector at `1`. The proof is by induction on
the length of `w`, splitting off a right descent. -/
theorem scalarValue_one_of_hasKPIntertwiningIntegral_spherical {c : ℤ}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) :
    ∀ (N : ℕ) (w : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) w = N →
      ∀ (P : KPPrincipalSeriesCharacter σ D ε), P.IsCanonicalTame σ D c →
      ∀ (g : σ.Extension) (hg : projection σ g = permutation (m + 1) F w), g ∈ D.lift.range →
      (∀ ij ∈ permutationInversions (m + 1) w,
        ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter ij.1 ij.2 π : ℂ)‖ < 1) →
      ∀ (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)),
        HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I →
      ∀ f : (letI := D.topology; (P.principalSeries hn).obj),
        (letI := D.topology;
          f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range) →
        (P.weylTwist hg).scalarValue hn (I f) 1 =
          (∏ ij ∈ permutationInversions (m + 1) w,
            kpSphericalRankOneFactor (μF (FML.ringOfIntegers F : Set F)).toReal π
              (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter ij.1 ij.2)) *
            P.scalarValue hn f 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hN P hP g hg hgK hroot I hI f hf
    by_cases hw : w = 1
    · subst hw
      have hempty : permutationInversions (m + 1) (1 : Equiv.Perm (Fin (m + 1))) = ∅ := by
        ext ⟨i, j⟩
        rw [GeneralLinear.mem_permutationInversions_iff]
        simp only [Equiv.Perm.one_apply, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [hempty, Finset.prod_empty, one_mul]
      exact P.scalarValue_one_of_hasKPIntertwiningIntegral_one hn hf hg hgK μF hI
    · obtain ⟨k, k', hk, hdesc⟩ := GeneralLinear.PositiveSpherical.exists_descent hw
      obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ * simpleReflection k k' :=
        ⟨w * simpleReflection k k', by
          rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one]⟩
      have h1 := GeneralLinear.permutationInversionCount_mul_simpleReflection hk hdesc
      rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one] at h1
      have hlt : permutationInversionCount (m + 1) w₁ < N := by omega
      have hlen : permutationInversionCount (m + 1) (w₁ * simpleReflection k k') =
          permutationInversionCount (m + 1) w₁ +
            permutationInversionCount (m + 1) (simpleReflection k k') := by
        rw [GeneralLinear.permutationInversionCount_simpleReflection hk]
        omega
      obtain ⟨g₂, h₂, hg₂K⟩ : ∃ g₂ : σ.Extension,
          projection σ g₂ = permutation (m + 1) F (simpleReflection k k') ∧ g₂ ∈ D.lift.range :=
        ⟨sectionMap σ _, projection_sectionMap σ _, by
          rw [← hD.lift_baseElement_permutation (simpleReflection k k')]
          exact ⟨_, rfl⟩⟩
      obtain ⟨g₁, rfl⟩ : ∃ g₁, g = g₁ * g₂ := ⟨g * g₂⁻¹, by group⟩
      have h₁ : projection σ g₁ = permutation (m + 1) F w₁ := by
        have he : projection σ g₁ = projection σ (g₁ * g₂) * (projection σ g₂)⁻¹ := by
          rw [map_mul, mul_inv_cancel_right]
        rw [he, hg, h₂, map_mul, mul_inv_cancel_right]
      have hg₁K : g₁ ∈ D.lift.range := by
        have he : g₁ = g₁ * g₂ * g₂⁻¹ := by group
        rw [he]
        exact mul_mem hgK (inv_mem hg₂K)
      -- the two factors converge
      have hPw : P.PowerRootCondition hn π (w₁ * simpleReflection k k') :=
        P.powerRootCondition_of_norm hn H c hA hσ fun i j hij hwij =>
          hroot (i, j) ((GeneralLinear.mem_permutationInversions_iff _ _ _).mpr ⟨hij, hwij⟩)
      have hroot₂ : GeneralLinear.PositiveSpherical.rootValue F (P.exponentCharacter hn π) k k' <
          1 := by
        rw [P.rootValue_exponentCharacter_simple hn hk hπ]
        exact hPw k k' (lt_of_succ hk) hdesc
      obtain ⟨I₂, H₂⟩ := P.exists_hasKPIntertwiningIntegral_simple hn hk h₂ μF hF hπ hroot₂
      obtain ⟨I₁, H₁⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF hF hπ _ w₁ rfl
        (P.weylTwist h₂) g₁ h₁ (P.powerRootCondition_weylTwist hn hk hdesc h₂ hPw)
      have Hc := hasKPIntertwiningIntegral_comp_succ hn P h₁ h₂ hg hlen μF hF
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₁ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hF) I₂ I₁ H₂ H₁
      obtain rfl := HasKPIntertwiningIntegral.unique hn hI Hc
      rw [scalarValue_eqRec_comp hn]
      -- the simple reflection
      have hl : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂ)‖ < 1 :=
        hroot (k, k')
          ((GeneralLinear.mem_permutationInversions_iff _ _ _).mpr ⟨lt_of_succ hk, hdesc⟩)
      have hv₂ : (P.weylTwist h₂).scalarValue hn (I₂ f) 1 =
          kpSphericalRankOneFactor (μF (FML.ringOfIntegers F : Set F)).toReal π
            (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k') * P.scalarValue hn f 1 :=
        P.scalarValue_one_of_hasKPIntertwiningIntegral_simple hk hD hP hf h₂ hg₂K H hA hσ hunit
          htest hπ hl μF hF (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hF) H₂
      -- the shorter element, for the twisted datum
      have hχ : ∀ i j, kpRootPowerCharacter σ H c n hA hσ (P.weylTwist h₂).centralCharacter i j =
          kpRootPowerCharacter σ H c n hA hσ P.centralCharacter
            (simpleReflection k k' i) (simpleReflection k k' j) := by
        intro i j
        rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
          kpRootPowerCharacter_weylTwist σ H c n hA hσ h₂]
        simp only [simpleReflection, Equiv.symm_swap]
      have hroot' : ∀ ij ∈ permutationInversions (m + 1) w₁,
          ‖(kpRootPowerCharacter σ H c n hA hσ (P.weylTwist h₂).centralCharacter ij.1 ij.2 π :
            ℂ)‖ < 1 := by
        intro ij hij
        have h := hroot _ (simpleReflection_mem_permutationInversions_mul hk hdesc hij).1
        dsimp only at h
        rw [hχ]
        exact h
      have hv₁ := ih _ hlt w₁ rfl (P.weylTwist h₂) (hP.weylTwist h₂ hg₂K) g₁ h₁ hg₁K hroot' I₁ H₁
        (I₂ f) (map_mem_fixedVectors_of_intertwiner I₂ hf)
      rw [hv₁, hv₂, prod_permutationInversions_mul_simpleReflection hk hdesc
        (fun i j => kpSphericalRankOneFactor (μF (FML.ringOfIntegers F : Set F)).toReal π
          (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j))]
      simp only [hχ]
      ring

end Induction

/-! ### Proposition I.2.4 for one cover -/

section AtCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}

/-- Proposition I.2.4 for one cover, from Lemma I.1.3 for that cover and two properties of the
pairing `H`: integral units pair trivially, and an element whose order is not divisible by `n` pairs
nontrivially with some integral unit. -/
theorem kpSphericalIntertwinerAtCover_of_unramified
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    (hU : KPUnramifiedPrincipalSeriesAtCover σ hn H c hA hσ) :
    KPSphericalIntertwinerAtCover σ H c hn hA hσ := by
  intro D ε hD P hP hunr hnorm w g hg hgK π hπ χ hroot μF hF μ hμ Q X₀ Y₀
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  have hQ : Q.IsCanonicalTame σ D c := hP.weylTwist hg hgK
  have hUP : ∃! v : X₀, P.scalarValue hn v.val 1 = 1 :=
    ((hU D ε hD P.centralCharacter P.centralCharacter_continuous (fun a => P.coefficient a)
      hunr hnorm).2 P rfl).2 hP
  have hUQ : ∃! v : Y₀, Q.scalarValue hn v.val 1 = 1 :=
    ((hU D ε hD Q.centralCharacter Q.centralCharacter_continuous (fun a => Q.coefficient a)
      (hunr.kpWeylTwist hg) (hnorm.kpWeylTwist hg)).2 Q rfl).2 hQ
  refine ⟨hQ, hUP, hUQ, fun I hI v v' hv hv' => ?_⟩
  let : μF.IsAddHaarMeasure := hF
  obtain rfl := eq_kpInversionMeasure hg μF μ hμ
  have hχ : ∀ i j, ∀ a ∈ FML.unitGroup F, χ i j a = 1 := fun i j a ha =>
    hunr _ (kpRootDiagonal_mem_unitGroup i j ha)
  have hval : Q.scalarValue hn (I v.val) 1 =
      ∏ ij ∈ permutationInversions (m + 1) w,
        kpSphericalRankOneFactor (μF (FML.ringOfIntegers F : Set F)).toReal π (χ ij.1 ij.2) :=
    (scalarValue_one_of_hasKPIntertwiningIntegral_spherical hn hD H hA hσ hunit htest hπ μF hF _ w
      rfl P hP g hg hgK hroot I hI v.val v.property).trans (by rw [hv, mul_one])
  rw [kpSphericalIntertwiningScalar_eq_prod hπ _ w χ hχ]
  generalize (∏ ij ∈ permutationInversions (m + 1) w,
    kpSphericalRankOneFactor (μF (FML.ringOfIntegers F : Set F)).toReal π (χ ij.1 ij.2)) = s
    at hval ⊢
  have hIv : I v.val ∈ Y₀ := map_mem_fixedVectors_of_intertwiner I v.property
  let y : Y₀ := ⟨I v.val, hIv⟩ + (1 - s) • v'
  have hyv : y.val = I v.val + (1 - s) • v'.val := rfl
  have hy : Q.scalarValue hn y.val 1 = 1 := by
    rw [hyv, Q.scalarValue_add hn, Q.scalarValue_smul hn, Pi.add_apply, Pi.smul_apply, hval, hv',
      smul_eq_mul, mul_one]
    ring
  have h2 : I v.val + (1 - s) • v'.val = v'.val := by
    rw [← hyv, hUQ.unique hy hv']
  exact (eq_sub_of_add_eq h2).trans (by rw [sub_smul, one_smul, sub_sub_cancel])

end AtCover

/-! ### The Hilbert symbol on units -/

section Hilbert

open Langlands.ClassFieldTheory.Local (localUniformizer normalizedUnitOrder_eq_zero_iff)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover
  (orderHom mem_ker_orderHom orderHom_localUniformizer hilbertPairing_unit_iff)
open ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

omit [NeZero n] in
private theorem unitGroup_eq_ker_orderHom : FML.unitGroup F = (orderHom F).ker := by
  ext a
  change a ∈ (valuation F).valuationSubring.unitGroup ↔ a ∈ (orderHom F).ker
  rw [Valuation.mem_unitGroup_iff, mem_ker_orderHom, normalizedUnitOrder_eq_zero_iff]

omit [NeZero n] in
/-- If `|n|_F = 1`, then `n` is nonzero in the residue field. -/
private theorem natCast_residue_ne_zero_of_abs (hn : (n : F) ≠ 0)
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) : (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) hn
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) := (Valuation.integer.integers (valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

include hH in
/-- For `n` prime to the residue characteristic, integral units pair trivially under the Hilbert
symbol and its inverse. -/
private theorem hilbert_eq_one_of_mem_unitGroup (hres : (n : 𝓀[F]) ≠ 0) (u v : Fˣ)
    (hu : u ∈ FML.unitGroup F) (hv : v ∈ FML.unitGroup F) : H u v = 1 := by
  rw [unitGroup_eq_ker_orderHom] at hu hv
  have he := (hilbertPairing_unit_iff hζ hres u).mpr (by
    rw [MonoidHom.mem_ker.mp hu, toAdd_one]
    exact dvd_zero _)
  have h1 : KTheory.hilbertNormResiduePairing hζ u v = 1 := he v hv
  rcases hH with rfl | rfl
  · exact h1
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, h1, inv_one]

include hH in
/-- For `n` prime to the residue characteristic, an element whose order is not divisible by `n`
pairs nontrivially with some integral unit under the Hilbert symbol and its inverse. -/
private theorem exists_hilbert_ne_one_of_not_dvd (hres : (n : 𝓀[F]) ≠ 0) (a : Fˣ) (e : ℤ)
    (ha : FML.ord F (a : F) = e) (he : ¬ (n : ℤ) ∣ e) : ∃ u ∈ FML.unitGroup F, H u a ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hs : ∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ a u = 1 := by
    intro u hu
    rw [← unitGroup_eq_ker_orderHom] at hu
    have h := hcon u hu
    have hskew : KTheory.hilbertNormResiduePairing hζ a u =
        (KTheory.hilbertNormResiduePairing hζ u a)⁻¹ := by
      rw [KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResiduePairing_apply]
      exact eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ u a)
    rcases hH with rfl | rfl
    · rw [hskew, h, inv_one]
    · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, inv_eq_one] at h
      rw [hskew, h, inv_one]
  obtain ⟨k, hk⟩ := (hilbertPairing_unit_iff hζ hres a).mp hs
  let b : Fˣ := localUniformizer F ^ k
  have hw : a * (b ^ n)⁻¹ ∈ FML.unitGroup F := by
    rw [unitGroup_eq_ker_orderHom, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_zpow,
      orderHom_localUniformizer]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, hk, toAdd_one, smul_eq_mul,
      mul_one, nsmul_eq_mul, add_neg_cancel]
  have hb0 : (b : F) ≠ 0 := b.ne_zero
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hb0)
  have haF : (a : F) = ((a * (b ^ n)⁻¹ : Fˣ) : F) * (b : F) ^ n := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      inv_mul_cancel_right₀ (pow_ne_zero _ hb0)]
  have hord : FML.ord F (a : F) = ((n * j : ℤ) : WithTop ℤ) := by
    rw [haF, FML.ord_mul, FML.ord_unitGroup F _ hw, zero_add, (FML.ord F).map_pow, ← hj,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [ha, WithTop.coe_inj] at hord
  exact he ⟨j, hord⟩

end Hilbert

/-- Kazhdan–Patterson, Proposition I.2.4: on the normalized spherical vector, the standard
intertwiner of a lift of `w` in the lifted integral subgroup acts in its convergence chamber by the
product over the roots inverted by `w` of `m (1 - q⁻¹ χ_{ij}(π)) / (1 - χ_{ij}(π))`. -/
theorem kpSphericalIntertwiner : KPSphericalIntertwinerStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr habs hA σ hσ
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hres := natCast_residue_ne_zero_of_abs hn habs
  exact kpSphericalIntertwinerAtCover_of_unramified
    (hilbert_eq_one_of_mem_unitGroup hζ hH hres) (exists_hilbert_ne_one_of_not_dvd hζ hH hres)
    (kpUnramifiedPrincipalSeries F (m + 1) n hζ hn H hH c hc ψ hψ hr habs hσ)

end Langlands.KazhdanPatterson
