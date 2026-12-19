import Langlands.Endoscopy.Weighted.HenselianFixedCoset
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.Functoriality
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The torus case of the fixed-coset assertion over a strictly Henselian ring -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme IsLocalRing

/-- In a Noetherian valuation domain `R` with fraction field `K`, either every unit of `K` comes
from a unit of `R` (`R` is a field), or there is a unit `c` of `K` such that every unit of `K` is
an integral unit times a power of `c`, and no nontrivial power of `c` is an integral unit. -/
theorem units_integral_or_exists_uniformizer (R K : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ x : Kˣ, ∃ v : Rˣ, Units.map (algebraMap R K : R →* K) v = x) ∨
      ∃ c : Kˣ, (∀ x : Kˣ, ∃ (n : ℤ) (v : Rˣ), x = Units.map (algebraMap R K : R →* K) v * c ^ n) ∧
        ∀ (n : ℤ) (v : Rˣ), Units.map (algebraMap R K : R →* K) v = c ^ n → n = 0 := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  by_cases hR : IsField R
  · left
    intro x
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (x : K)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hab
      exact x.ne_zero hab.symm
    let _ := hR.toField
    refine ⟨Units.mk0 a ha0 * (Units.mk0 b hb0)⁻¹, ?_⟩
    ext
    simp only [Units.coe_map, Units.val_mul, MonoidHom.coe_ofClass, map_mul, Units.val_mk0,
      ← hab, div_eq_mul_inv]
    congr 1
    exact map_units_inv (algebraMap R K : R →* K) (Units.mk0 b hb0)
  · right
    have : IsDiscreteValuationRing R :=
      ((IsDiscreteValuationRing.TFAE R hR).out 1 2).mpr ‹ValuationRing R›
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hϖK : algebraMap R K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
    let c : Kˣ := Units.mk0 _ hϖK
    have key : ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (v : Rˣ),
        algebraMap R K a = ((Units.map (algebraMap R K : R →* K) v * c ^ n : Kˣ) : K) := by
      intro a ha
      obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      exact ⟨n, v, by simp [c]⟩
    refine ⟨c, fun x => ?_, fun n v hv => ?_⟩
    · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (x : K)
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_div] at hab
        exact x.ne_zero hab.symm
      obtain ⟨n, v, hv⟩ := key a ha0
      obtain ⟨m, w, hw⟩ := key b hb0
      refine ⟨(n : ℤ) - m, v * w⁻¹, ?_⟩
      ext
      rw [← hab, hv, hw, ← Units.val_div_eq_div_val]
      congr 1
      rw [mul_div_mul_comm, map_mul, map_inv, ← div_eq_mul_inv, zpow_sub, zpow_natCast,
        zpow_natCast, div_eq_mul_inv (c ^ n)]
    · by_contra hn
      have hpos : ∃ (k : ℕ) (w : Rˣ), Units.map (algebraMap R K : R →* K) w = c ^ (k + 1) := by
        rcases lt_or_gt_of_ne hn with h | h
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
          refine ⟨k, v⁻¹, ?_⟩
          rw [map_inv, hv, hk, zpow_neg, inv_inv]
          norm_cast
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
          refine ⟨k, v, ?_⟩
          rw [hv, hk]
          norm_cast
      obtain ⟨k, w, hw⟩ := hpos
      have h1 : (w : R) = ϖ ^ (k + 1) := by
        apply hinj
        have := congrArg Units.val hw
        simpa [c] using this
      exact hϖ.not_isUnit
        (isUnit_of_dvd_unit (dvd_pow_self ϖ k.succ_ne_zero) (h1 ▸ w.isUnit))

/-- Precomposing a morphism that represents a subgroup functor with an isomorphism gives a
morphism that still represents it. -/
theorem SubgroupFunctor.IsRepresentedBy.iso_hom_comp {S : Scheme.{u}} {H H' G : GroupScheme S}
    {F : SubgroupFunctor G} (e : H' ≅ H) {i : H ⟶ G} (hi : F.IsRepresentedBy i) :
    F.IsRepresentedBy (e.hom ≫ i) := by
  refine ⟨?_, (SubgroupFunctor.range_iso_comp e i).trans hi.2⟩
  have := hi.1
  have : IsIso e.hom.hom.hom :=
    ⟨⟨e.inv.hom.hom, by rw [← Grp.comp_hom_hom, e.hom_inv_id]; rfl,
      by rw [← Grp.comp_hom_hom, e.inv_hom_id]; rfl⟩⟩
  rw [Grp.comp_hom_hom]
  exact mono_comp _ _

/-- **The torus case of the fixed-coset assertion.** Proof of
`HenselianFixedCosetTorusStatement`. -/
theorem henselianFixedCosetTorus : HenselianFixedCosetTorusStatement.{u} := by
  intro R K _ _ _ _ _ _ _ _ _ _ G hG M hM α hf D i hi χ lam hlam hαlam hT z hz hzα
  obtain ⟨f, -⟩ := hf
  obtain ⟨T, t, ⟨I, hI, ⟨e⟩⟩, htc, hrep⟩ := hT
  -- The closed split torus, with the split torus on `I` as source.
  obtain ⟨j, hjdef⟩ : ∃ j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group, j = e.inv ≫ t :=
    ⟨_, rfl⟩
  have hj : IsClosedSubgroup j := by
    have : IsIso e.inv.hom.hom.left :=
      ⟨⟨e.hom.hom.hom.left, by rw [← Over.comp_left, ← Grp.comp_hom_hom, e.inv_hom_id]; rfl,
        by rw [← Over.comp_left, ← Grp.comp_hom_hom, e.hom_inv_id]; rfl⟩⟩
    have : IsClosedImmersion t.hom.hom.left := htc
    change IsClosedImmersion j.hom.hom.left
    rw [hjdef, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = M.genericSplitTorusHom j := ⟨_, rfl⟩
  have hψ : (Dynamic.centralizer lam).IsRepresentedBy ψ := by
    have hψeq : ψ = ((splitTorus.baseChangeIso (Spec.algebraMap R K) I).symm ≪≫
        (GroupScheme.baseChange (Spec.algebraMap R K)).mapIso e.symm).hom ≫
        ((GroupScheme.baseChange (Spec.algebraMap R K)).map t ≫ M.genericIso.hom) := by
      simp only [hψdef, hjdef, IntegralModel.genericSplitTorusHom, IntegralModel.genericHom,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [hψeq]
    exact SubgroupFunctor.IsRepresentedBy.iso_hom_comp _ hrep
  -- The generic points of the torus, as a homomorphism from `(Kˣ)^I`.
  let Pm : (I → Kˣ) →* rationalPoints G :=
    (rationalPoints.map ψ).comp ((splitTorus.pointsEquiv I
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))).symm.toMonoidHom.comp
        ((Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom).compLeft I))
  have hP : ∀ s, M.genericSplitTorusValue j s = Pm s := fun s => by
    simp only [Pm, hψdef]
    rfl
  have hPint : ∀ s, Pm s ∈ M.integralPoints ↔
      ∀ k, ∃ v : Rˣ, Units.map (algebraMap R K : R →* K) v = s k := fun s => by
    rw [← hP]
    exact M.genericSplitTorusValue_mem_integralPoints_iff j hj s
  have hPrange : ∀ s, Pm s ∈ (Dynamic.centralizer lam).carrier (Over.mk (𝟙 _)) := fun s => by
    rw [← hψ.2]
    exact SubgroupFunctor.mem_range.2 ⟨_, (rationalPoints.map_apply ψ _).symm⟩
  -- `z` is a generic point of the torus.
  obtain ⟨s, rfl⟩ : ∃ s, Pm s = z := by
    rw [← hψ.2] at hz
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hz
    refine ⟨fun k => Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom
      (splitTorus.pointsEquiv I _ y k), ?_⟩
    change rationalPoints.map ψ _ = _
    rw [rationalPoints.map_apply]
    congr 1
    refine (splitTorus.pointsEquiv I _).symm_apply_eq.2 (funext fun k => Units.ext ?_)
    simp
  rcases units_integral_or_exists_uniformizer R K with hfield | ⟨c, hc, hc0⟩
  · -- `R` is a field: `z` itself is integral.
    refine ⟨1, ?_, ?_⟩
    · rw [map_one]
      exact Subgroup.one_mem _
    · rw [map_one, inv_one, one_mul]
      exact (hPint s).2 fun k => hfield (s k)
  -- Write `s = c^n · a` with `a` integral.
  let cn : (I → ℤ) → I → Kˣ := fun m k => c ^ m k
  obtain ⟨nn, vv, rfl⟩ : ∃ (nn : I → ℤ) (vv : I → Rˣ),
      s = cn nn * fun k => Units.map (algebraMap R K : R →* K) (vv k) := by
    choose n v hnv using hc
    refine ⟨fun k => n (s k), fun k => v (s k), funext fun k => ?_⟩
    rw [Pi.mul_apply, hnv (s k), mul_comm]
  set a : I → Kˣ := fun k => Units.map (algebraMap R K : R →* K) (vv k) with ha_def
  have ha : Pm a ∈ M.integralPoints := (hPint a).2 fun k => ⟨vv k, rfl⟩
  have hαa : rationalPoints.map α.asIso.hom (Pm a) ∈ M.integralPoints :=
    f.map_mem_integralPoints ha
  -- The point of `𝔾ₘ` with coordinate `c`, and the cocharacters of the torus through it.
  let x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (Gm (Spec (CommRingCat.of K))).X :=
    (Gm.pointsEquiv _ _).symm (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom c)
  have hxν : ∀ m : I → ℤ, x ≫ (CommGroupScheme.groupHom
      ((splitTorus.cocharacterLatticeEquiv K I).symm m) ≫ ψ).hom.hom = Pm (cn m) := by
    intro m
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change _ = rationalPoints.map ψ _
    rw [rationalPoints.map_apply]
    congr 1
    apply (splitTorus.pointsEquiv I _).injective
    rw [splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
    change _ = (splitTorus.pointsEquiv I _) ((splitTorus.pointsEquiv I _).symm _)
    rw [MulEquiv.apply_symm_apply]
    funext k
    simp [cn, map_zpow]
  let ν := (splitTorus.cocharacterLatticeEquiv K I).symm nn
  let w : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G := CommGroupScheme.groupHom ν ≫ ψ
  have hw0 : x ≫ w.hom.hom = Pm (cn nn) := hxν nn
  -- `α ∘ w` is again a cocharacter of the torus.
  have hle : SubgroupFunctor.range (w ≫ α.asIso.hom) ≤ Dynamic.centralizer lam := by
    intro T' y hy
    obtain ⟨y', rfl⟩ := SubgroupFunctor.mem_range.1 hy
    have h1 : y' ≫ w.hom.hom ∈ (Dynamic.centralizer lam).carrier T' := by
      rw [← hψ.2]
      exact SubgroupFunctor.mem_range.2 ⟨y' ≫ (CommGroupScheme.groupHom ν).hom.hom, by
        simp only [w, Grp.comp_hom_hom, Category.assoc]⟩
    have h2 := Dynamic.centralizer_le_comap lam α.asIso.hom T' h1
    rw [SubgroupFunctor.mem_comap, hαlam] at h2
    simpa only [Grp.comp_hom_hom, Category.assoc] using h2
  let ν'' := hψ.factorHom (w ≫ α.asIso.hom) hle
  have hν'' : ν'' ≫ ψ = w ≫ α.asIso.hom := hψ.factorHom_comp _ _
  let ν' : cocharacterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I) :=
    Additive.ofMul ν''
  let mm : I → ℤ := splitTorus.cocharacterLatticeEquiv K I ν'
  have hν'eq : ν' = (splitTorus.cocharacterLatticeEquiv K I).symm mm :=
    ((splitTorus.cocharacterLatticeEquiv K I).symm_apply_apply ν').symm
  have hαw0 : rationalPoints.map α.asIso.hom (Pm (cn nn)) = Pm (cn mm) := by
    rw [rationalPoints.map_apply, ← hw0, Category.assoc, ← Grp.comp_hom_hom, ← hν'', ← hxν mm,
      ← hν'eq]
    rfl
  -- The exponents of `α ∘ w` and `w` agree.
  have key : Pm ((cn nn)⁻¹ * cn mm) ∈ M.integralPoints := by
    have e1 : Pm ((cn nn)⁻¹ * cn mm) = Pm a * ((Pm (cn nn * a))⁻¹ *
        rationalPoints.map α.asIso.hom (Pm (cn nn * a))) *
          (rationalPoints.map α.asIso.hom (Pm a))⁻¹ := by
      simp only [map_mul, map_inv, hαw0]
      group
    rw [e1]
    exact mul_mem (mul_mem ha hzα) (inv_mem hαa)
  have hmn : mm = nn := by
    funext k
    obtain ⟨v, hv⟩ := (hPint _).1 key k
    have := hc0 (mm k - nn k) v (by
      rw [hv]
      simp only [Pi.mul_apply, Pi.inv_apply, cn]
      rw [zpow_sub, mul_comm])
    omega
  have hwα : w ≫ α.asIso.hom = w := by
    rw [← hν'']
    change CommGroupScheme.groupHom ν' ≫ ψ = CommGroupScheme.groupHom ν ≫ ψ
    rw [hν'eq, hmn]
  -- `w` is a cocharacter of the fixed group, so its value at `c` comes from `D`.
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).X.left := isSplitTorus_gm.connectedSpace
  obtain ⟨d, hd⟩ := hi.exists_eq_of_connected (P := (Gm (Spec (CommRingCat.of K))).X) w.hom.hom
    (by rw [← Grp.comp_hom_hom, hwα]) MonObj.one (IsMonHom.one_hom _) x
  refine ⟨d, ?_, ?_⟩
  · rw [hd, hw0]
    exact hPrange _
  · rw [hd, hw0, map_mul, inv_mul_cancel_left]
    exact ha

end Langlands.Endoscopy.Weighted
