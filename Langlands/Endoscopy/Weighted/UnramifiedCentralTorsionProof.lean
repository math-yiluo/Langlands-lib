import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsion
import Langlands.GroupScheme.IntegralModel.UnramifiedSpecialStabilizerProof
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaProof
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.Galois.Local.PrimeToResidueTorsionUnramified
import Langlands.GroupScheme.GaloisPointRationalTower

/-! # Integral central torsion over the maximal unramified extension: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison LocalGalois.Separable

universe u

section Center

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Over an infinite extension field `K`, a point of the abstract center of `H(K)` lies in the
scheme-theoretic center of `H` on the test scheme `Spec K`. -/
theorem mem_center_carrier_of_mem_center [Infinite K]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    {x : H.affinePoints (CommAlgCat.of k K)}
    (hx : x ∈ Subgroup.center (H.affinePoints (CommAlgCat.of k K))) :
    x ∈ (center H).carrier ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))) := by
  let e := baseChangeCoeffEquiv k K H
  have hy : e.symm x ∈ Subgroup.center (rationalPoints (baseChanged k K H)) := by
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hx (e g)
  have hHK : IsConnectedReductive (baseChanged k K H) :=
    connectedReductiveFieldExtensionStatement k K H hH
  rw [← infiniteFieldCenterComparison K _ hHK] at hy
  change e.symm x ∈ (center (baseChanged k K H)).carrier _ at hy
  rw [center_baseChange, SubgroupFunctor.mem_baseChange] at hy
  let c : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      (Over.map (baseMap k K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
    Over.homMk (𝟙 _) (by simp; exact Category.id_comp _)
  have hc := (center H).comp_mem c hy
  have hxc : x = c ≫ baseChangePointsEquiv (baseMap k K) H _ (e.symm x) := by
    conv_lhs => rw [← e.apply_symm_apply x]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, baseChangeCoeffEquiv_left, baseChangePointsEquiv_left]
    simp [c]
    exact (Category.id_comp _).symm
  rw [hxc]
  exact hc

end Center

/-- An `r`-torsion element of a valued field has valuation one. -/
theorem valuation_eq_one_of_pow_eq_one {L : Type*} [Field L] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {x : L} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) : v x = 1 := by
  have h : v x ^ n = 1 := by rw [← map_pow, hx, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h

/-- A root of unity in the separable closure whose order is prime to the residue
characteristic lies in the inertia fixed field. -/
theorem mem_inertiaFixedField_of_pow_eq_one_of_coprime (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : SeparableClosure F} {r : ℕ}
    (hr : 0 < r) (hp : (residueChar F).Coprime r) (hx : x ^ r = 1) :
    x ∈ inertiaFixedField F := by
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  exact (finiteUnramifiedMaximality F _).mpr (primeToResidueTorsionUnramified F x r hr hp hx)
    (IntermediateField.mem_adjoin_simple_self F x)

section Torus

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Let `i` be a split maximal torus of a connected reductive group `H` over `k`, and let `K`
be an infinite extension of `k` in which every `r`-th root of unity comes from `k`. Then a
central `r`-torsion point of `H(K)` is the image of an `r`-torsion rational point of the
torus. -/
theorem exists_torsion_torusPoint_of_mem_center [Infinite K]
    {H : GroupScheme (Spec (CommRingCat.of k))} (hH : IsConnectedReductive H)
    {I : Type u} [Fintype I]
    (i : (Geometry.Building.SplitIntegralPinning.coordTorus k I).toGrp ⟶ H)
    (hi : IsMaximalTorus i) [Mono i.hom.hom.left] {r : ℕ}
    (hroots : ∀ c : K, c ^ r = 1 → c ∈ (algebraMap k K).range)
    {x : H.affinePoints (CommAlgCat.of k K)}
    (hx : x ∈ Subgroup.center (H.affinePoints (CommAlgCat.of k K))) (hxr : x ^ r = 1) :
    ∃ t : rationalPoints (Geometry.Building.SplitIntegralPinning.coordTorus k I).toGrp,
      t ^ r = 1 ∧
        GaloisPoint.extend k K H (rationalCoeffEquiv k H (rationalPoints.map i t)) = x := by
  classical
  let U : Over (Spec (CommRingCat.of k)) :=
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  have hxc : x ∈ (center H).carrier U := mem_center_carrier_of_mem_center hH hx
  have hle : center H ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer k H hH _ i hi]
    exact fun _ _ hg V a t => hg V a (t ≫ i.hom.hom)
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (hle U hxc)
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let a : U ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk U.hom (by simp)
  have hext : ∀ g : rationalPoints H,
      GaloisPoint.extend k K H (rationalCoeffEquiv k H g) = a ≫ g := by
    intro g
    apply Over.OverMorphism.ext
    change baseMap k K ≫ (rationalCoeffEquiv k H g).left = U.hom ≫ g.left
    rw [rationalCoeffEquiv_left]
    rfl
  have htr : t ^ r = 1 := by
    apply (cancel_mono i.hom.hom).mp
    let φ := GroupScheme.affinePointsTarget
      (Geometry.Building.SplitIntegralPinning.coordTorus k I).toGrp i (CommAlgCat.of k K)
    have hφ : φ t = x := ht
    have h1 : φ (t ^ r) = φ 1 := by rw [map_pow, hφ, hxr, map_one]
    exact h1
  let c := splitTorus.pointsEquiv I U t
  have hcr : ∀ j, c j ^ r = 1 := by
    intro j
    have h := congrFun (congrArg (splitTorus.pointsEquiv I U) htr) j
    rw [map_pow, map_one] at h
    simpa using h
  let ev : Γ(U.left, ⊤) →+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
  have hu : ∀ j, ∃ d : kˣ, algebraMap k K d = ev (c j) := by
    intro j
    obtain ⟨d, hd⟩ := hroots (ev (c j))
      (by rw [← map_pow, ← Units.val_pow_eq_pow_val, hcr j, Units.val_one, map_one])
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd
      exact ((c j).isUnit.map ev).ne_zero hd.symm
    exact ⟨Units.mk0 d hd0, hd⟩
  choose u hu using hu
  let tL : rationalPoints (Geometry.Building.SplitIntegralPinning.coordTorus k I).toGrp :=
    (splitTorus.pointsEquiv I (Over.mk (𝟙 (Spec (CommRingCat.of k))))).symm
      (fun j => Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom (u j))
  have hur : ∀ j, u j ^ r = 1 := by
    intro j
    apply Units.ext
    apply (algebraMap k K).injective
    rw [Units.val_pow_eq_pow_val, map_pow, hu j, Units.val_one, map_one, ← map_pow,
      ← Units.val_pow_eq_pow_val, hcr j, Units.val_one, map_one]
  have htLr : tL ^ r = 1 := by
    apply (splitTorus.pointsEquiv I (Over.mk (𝟙 (Spec (CommRingCat.of k))))).injective
    rw [map_pow, MulEquiv.apply_symm_apply, map_one]
    funext j
    simp only [Pi.pow_apply, Pi.one_apply]
    rw [← map_pow, hur j, map_one]
  have htL : a ≫ tL = t := by
    apply (splitTorus.pointsEquiv I U).injective
    rw [splitTorus.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
    funext j
    apply Units.ext
    have hnat := congrArg (fun φ => φ.hom (u j : k))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat
    change (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (u j : k)) = (c j : Γ(U.left, ⊤))
    rw [← hnat, hu j]
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id_apply _
  refine ⟨tL, htLr, ?_⟩
  rw [hext, rationalPoints.map_apply, ← Category.assoc, htL, ht]

end Torus

/-- **Integral central torsion over the maximal unramified extension.** -/
theorem unramifiedCentralTorsion : UnramifiedCentralTorsionStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM z hz r hr hcop hzr
  classical
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨I, _, _, i, -, hmax, hmono, P, hPK, -⟩ :=
    M.exists_splitIntegralPinning_baseChangeUnramified hG
      (M.isConnectedReductive_special_of_isReductive hM)
  have : Infinite F := Infinite.of_injective ((↑) : ℕ → F) Nat.cast_injective
  have : Infinite (SeparableClosure F) :=
    Infinite.of_injective (algebraMap F (SeparableClosure F))
      (algebraMap F (SeparableClosure F)).injective
  have hGL : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    connectedReductiveFieldExtensionStatement F (inertiaFixedField F) G hG
  let e := coefficientBaseChangeEquiv F (inertiaFixedField F) (SeparableClosure F) G
  have hzL : e.symm z ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hz (e g)
  have hzLr : e.symm z ^ r = 1 := by rw [← map_pow, hzr, map_one]
  have hroots : ∀ c : SeparableClosure F, c ^ r = 1 →
      c ∈ (algebraMap (inertiaFixedField F) (SeparableClosure F)).range := fun c hc =>
    ⟨⟨c, mem_inertiaFixedField_of_pow_eq_one_of_coprime F hr hcop hc⟩, rfl⟩
  obtain ⟨t, htr, hte⟩ := exists_torsion_torusPoint_of_mem_center hGL i hmax hroots hzL hzLr
  have hgr : rationalPoints.map i t ^ r = 1 := by rw [← map_pow, htr, map_one]
  have hg : rationalPoints.map i t ∈ M.baseChangeUnramified.integralPoints := by
    rw [← hPK]
    apply P.torus_mem_K t
    · intro a _
      have hw : (Geometry.Building.torusCharEval _ a t) ^ r = 1 := by
        rw [← map_pow, htr, map_one]
      rw [Geometry.Building.IntegerValuation.order,
        (Geometry.Building.IntegerValuation.orderUnits_eq_one_iff _ _).2
          (valuation_eq_one_of_pow_eq_one _ hr.ne'
            (by rw [← Units.val_pow_eq_pow_val, hw, Units.val_one]))]
      simp
    · rw [Geometry.Building.mem_characterValuationKernel]
      intro χ
      exact valuation_eq_one_of_pow_eq_one _ hr.ne'
        (by rw [← Units.val_pow_eq_pow_val, ← map_pow, hgr, map_one, Units.val_one])
  refine ⟨rationalPoints.map i t, hg, ?_⟩
  change G.affinePointMap _ (baseChangeCoeffEquiv F (inertiaFixedField F) G
    (rationalPoints.map i t)) = z
  rw [← e.apply_symm_apply z, ← hte, coefficientBaseChangeEquiv_extend,
    coefficientBaseChangeEquiv_rationalCoeffEquiv]
  rfl

end Langlands.Endoscopy.Weighted
