import Langlands.BaseChange.Unitary.SimilitudeTwistedConjugateNorm
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.PowerRoots
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedCentralizer
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar

/-! # Closed twisted orbits of unitary similitudes with regular norm

Let `D` be an unramified similitude datum with cyclic action `θ` of order `d` on the upper
similitude group `G_L`. The twisted orbit `{g⁻¹ δ θ(g)}` of an element `δ` whose norm `N(δ)` is
regular semisimple is closed. It lies in the closed set `Φ` of elements whose norm is conjugate
to `N(δ)`, and every twisted orbit in `Φ` is relatively open there: for `x ∈ Φ` near `z ∈ Φ`,
`N(x)` is a conjugate of `N(z)` by an element near one, which moves `x` to `x'` near `z` with
`N(x') = N(z)`. Then `t = x' z⁻¹` has norm one for `Ad(z) ∘ θ` and commutes with `N(z)`; a
`d`-th root of `t` near one in the commutative centralizer of `N(z)` gives, by a Hilbert 90
cochain, an `s` with `x' = s⁻¹ z θ(s)`. Closedness gives integrability of twisted orbital
integrals. -/

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory
open Langlands.Shimura Langlands.TraceFormula Langlands.QuotientIntegration

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-! ### Twisted conjugation by elements near one -/

section OrbitMap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] [LocallyCompactSpace G] [T2Space G] (θ : G ≃ₜ* G) (r : G)

/-- Near its base point, a locally closed twisted orbit is reached by twisted conjugation by
elements of any neighborhood of one. -/
theorem eventually_exists_twistedConj_mem (h : IsLocallyClosed (TwistedOrbit θ r))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ x in 𝓝[TwistedOrbit θ r] r, ∃ k ∈ U, twistedConj θ k r = x := by
  obtain ⟨U', hU'U, hU'o, h1⟩ := mem_nhds_iff.mp hU
  let e := twistedOrbitHomeomorph θ r h
  let Zc := twistedCentralizer θ r
  have hopen : IsOpen (e '' (leftQuotientMap Zc '' U')) :=
    e.isOpenMap _ ((leftQuotient_isOpenQuotientMap Zc).isOpenMap _ hU'o)
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hopen
  have hmem (k : G) : (e (leftQuotientMap Zc k) : G) = twistedConj θ k r :=
    twistedOrbitHomeomorph_mk θ r h k
  have hrV : r ∈ V := by
    have hr : (⟨r, 1, twistedConj_one θ r⟩ : TwistedOrbit θ r) ∈
        e '' (leftQuotientMap Zc '' U') :=
      ⟨leftQuotientMap Zc 1, ⟨1, h1, rfl⟩, Subtype.ext ((hmem 1).trans (twistedConj_one θ r))⟩
    rw [← hVeq] at hr
    exact hr
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hVo.mem_nhds hrV] with x hxV hxO
  have hx : (⟨x, hxO⟩ : TwistedOrbit θ r) ∈ e '' (leftQuotientMap Zc '' U') := by
    rw [← hVeq]
    exact hxV
  obtain ⟨_, ⟨k, hk, rfl⟩, hke⟩ := hx
  exact ⟨k, hU'U hk, (hmem k).symm.trans (congrArg Subtype.val hke)⟩

end OrbitMap

/-! ### Restriction to a centralizer -/

private theorem apply_mul_comm_of_fixed {H : Type*} [Group H] (ρ : MulAut H) {g y : H}
    (hg : ρ g = g) (hy : y * g = g * y) : ρ y * g = g * ρ y := by
  rw [← hg, ← map_mul, ← map_mul, hy]

/-- An automorphism fixing `g` restricts to the centralizer of `g`. -/
def centralizerAut {H : Type*} [Group H] (ρ : MulAut H) {g : H} (hg : ρ g = g) :
    MulAut (Subgroup.centralizer ({g} : Set H)) where
  toFun x := ⟨ρ x.val, Subgroup.mem_centralizer_singleton_iff.mpr
    (apply_mul_comm_of_fixed ρ hg (Subgroup.mem_centralizer_singleton_iff.mp x.property))⟩
  invFun x := ⟨ρ.symm x.val, Subgroup.mem_centralizer_singleton_iff.mpr
    (apply_mul_comm_of_fixed ρ.symm (ρ.symm_apply_eq.mpr hg.symm)
      (Subgroup.mem_centralizer_singleton_iff.mp x.property))⟩
  left_inv x := Subtype.ext (ρ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (ρ.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul ρ x.val y.val)

theorem centralizerAut_pow_val {H : Type*} [Group H] (ρ : MulAut H) {g : H} (hg : ρ g = g)
    (k : ℕ) (x : Subgroup.centralizer ({g} : Set H)) :
    ((centralizerAut ρ hg ^ k) x).val = (ρ ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, pow_succ', MulAut.mul_apply, ← ih]
    rfl

/-! ### Scalars over a commutative ring -/

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

theorem continuous_ringScalarMatrix : Continuous (C.scalarMatrix : S → C.unitary.R) := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp only [scalarMatrix_apply, h, ite_true]
    exact (continuous_apply w).comp C.scalar_closedEmbedding.continuous
  · simp [h, continuous_const]

theorem continuous_scalarUnits :
    Continuous (AlgebraInvolution.scalarUnits : Sˣ → C.unitary.Rˣ) :=
  Units.continuous_map C.continuous_ringScalarMatrix

end SimilitudeModel

/-! ### The twisted orbit is closed -/

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

theorem continuous_norm : Continuous D.norm :=
  continuous_orderedNorm D.action D.continuous_action D.degree

set_option maxHeartbeats 1600000 in
/-- **Local triviality of the twisted classes with a given norm.** Let `z` have regular
semisimple norm. Every `t z` with `t` near one and `N(t z) = N(z)` is a twisted conjugate of
`z`. -/
theorem eventually_exists_twistedConj_of_norm_eq {z : D.upper.G}
    (hz : D.upper.IsRegularSemisimple (D.norm z)) :
    ∀ᶠ t in 𝓝 (1 : D.upper.G), D.norm (t * z) = D.norm z →
      ∃ s : D.upper.G, t * z = s⁻¹ * z * D.action s := by
  classical
  let C := D.upper
  let d := D.degree
  have hd : d ≠ 0 := D.cyclic.pos.ne'
  let Z := C.matrixUnit z
  let Y := C.matrixUnit (D.norm z)
  have hYN : Y = orderedNorm D.ambientAction d Z := D.norm_matrixUnit z
  let ρH : MulAut C.H := MulAut.conj Z * D.ambientAction
  have hρY : ρH Y = Y := by
    rw [hYN]
    exact conj_mul_apply_orderedNorm _ D.ambientAction_period Z
  have hρd : ρH ^ d = MulAut.conj Y := by
    rw [hYN]
    exact conj_mul_pow_of_period _ D.ambientAction_period Z
  have hρcont : Continuous ρH :=
    (continuous_const.mul D.continuous_ambientAction).mul continuous_const
  -- The commutative centralizer of the norm and its automorphisms.
  let A := C.unitary.unitCommutant Y
  let := C.unitary.unitCommutantCommGroup hz
  let ρA : MulAut A := centralizerAut ρH hρY
  have hρAcont : Continuous ρA := (hρcont.comp continuous_subtype_val).subtype_mk _
  have hρAper (x : A) : (ρA ^ d) x = x := Subtype.ext (by
    rw [centralizerAut_pow_val, hρd, MulAut.conj_apply,
      ← (C.unitary.mem_unitCommutant_iff.mp x.property).eq, mul_inv_cancel_right])
  let adjA := C.commutantAdjoint hz
  let cA (x : A) : A := x * adjA x
  have hcA : Continuous cA := continuous_id.mul (C.continuous_commutantAdjoint hz)
  have hc1 : cA 1 = 1 := by simp only [cA, map_one, mul_one]
  have hcApow (x : A) : cA (x ^ d) = cA x ^ d := by
    simp only [cA, map_pow, mul_pow]
  let jA : D.extension.Lˣ →* A := AlgebraInvolution.scalarUnits.codRestrict A fun l =>
    C.unitary.mem_unitCommutant_iff.mpr (AlgebraInvolution.scalarUnits_commute l Y)
  have hjA : Continuous jA := (C.continuous_scalarUnits).subtype_mk _
  have hev := eventually_exists_root_of_orderedNorm_eq_one
    (C.unitary.unitCommutant_powRootData hd hz) (D.extension.powRootData_units hd)
    ρA hρAcont cA hcA hc1 hcApow jA hjA
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hpp⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨RH, hRH, hRHsub⟩ := (mem_nhds_induced Subtype.val (1 : A) _).mp hpa
  have hTH : ∀ᶠ t in 𝓝 (1 : C.G), C.matrixUnit t ∈ RH := by
    have ht := C.continuous_matrixUnit.tendsto (1 : C.G)
    rw [map_one] at ht
    exact ht hRH
  have hTS : ∀ᶠ t in 𝓝 (1 : C.G), pb (C.multiplier t) := by
    have hm : Continuous C.multiplier := continuous_snd.comp continuous_subtype_val
    have ht := hm.tendsto (1 : C.G)
    rw [map_one] at ht
    exact ht hpb
  filter_upwards [hTH, hTS] with t htH htS hN
  -- The matrix `T` of `t` has norm one for `Ad(Z) ∘ θ` and commutes with `Y`.
  let T := C.matrixUnit t
  have hNZ : orderedNorm D.ambientAction d (T * Z) = orderedNorm D.ambientAction d Z := by
    have h := congrArg C.matrixUnit hN
    rwa [D.norm_matrixUnit, D.norm_matrixUnit, map_mul] at h
  have hNT : orderedNorm ρH d T = 1 := orderedNorm_conj_mul_eq_one _ d hNZ
  have hTc : Commute T Y := by
    rw [hYN]
    exact commute_orderedNorm_of_mul_eq _ D.ambientAction_period hNZ
  let τ : A := ⟨T, C.unitary.mem_unitCommutant_iff.mpr hTc⟩
  have hτN : orderedNorm ρA d τ = 1 :=
    Subtype.ext ((orderedNorm_hom A.subtype ρA ρH (fun _ => rfl) d τ).trans hNT)
  have hτc : cA τ = jA (C.multiplier t) := Subtype.ext (C.matrixUnit_mul_adjointUnits t)
  -- A `d`-th root `u` of `τ` of norm one, which is a similitude.
  obtain ⟨u, l, hu, hNu, hcu⟩ :=
    hpp (hRHsub (show (τ : C.H) ∈ RH from htH)) htS hτN hτc
  let uG : C.G := ⟨(u.val, l), (C.adjoint.mem_similitudes_iff_units _).mpr
    (congrArg Subtype.val hcu)⟩
  -- The Hilbert 90 cochain of `u` is the matrix of a similitude `s`.
  let Rg : Subgroup A := C.matrixUnit.range.comap A.subtype
  have hRgρ (x : A) (hx : x ∈ Rg) : ρA x ∈ Rg := by
    obtain ⟨g, hg⟩ := hx
    refine ⟨z * D.action g * z⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, D.action_matrixUnit, hg]
    rfl
  have hiter (k : ℕ) (x : A) (hx : x ∈ Rg) : (ρA ^ k) x ∈ Rg := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply]
      exact hRgρ _ ih
  have huRg : u ∈ Rg := ⟨uG, rfl⟩
  have hsRg : hilbertCochain ρA d u ∈ Rg :=
    Subgroup.prod_mem _ fun k _ => pow_mem (hiter k u huRg) k
  obtain ⟨s, hs⟩ := hsRg
  have h90 := inv_mul_apply_hilbertCochain ρA d u (hρAper u) hNu
  rw [hu] at h90
  have h := congrArg Subtype.val h90
  change (hilbertCochain ρA d u).val⁻¹ *
    (Z * D.ambientAction (hilbertCochain ρA d u).val * Z⁻¹) = T at h
  refine ⟨s, C.matrixUnit_injective ?_⟩
  change C.matrixUnit (t * z) = C.matrixUnit (s⁻¹ * z * D.action s)
  rw [map_mul, map_mul, map_mul, map_inv, D.action_matrixUnit]
  change T * Z = (C.matrixUnit s)⁻¹ * Z * D.ambientAction (C.matrixUnit s)
  rw [hs, ← h]
  change _ = (hilbertCochain ρA d u).val⁻¹ * Z * D.ambientAction (hilbertCochain ρA d u).val
  group

/-- The norm of a Levi element aligned with a regular semisimple base element is regular
semisimple. -/
theorem isRegularSemisimple_norm (P : StandardLeviShape D.base.unitary)
    {γ : D.base.standardLevi P} {δ : D.upper.standardLevi (D.upperLeviShape P)}
    (hreg : D.base.IsRegularSemisimple γ.val) (hN : D.IsLeviNormOf P γ δ) :
    D.upper.IsRegularSemisimple (D.norm δ.val) := by
  obtain ⟨-, h, -, hconj⟩ := hN
  change D.upper.unitary.IsRegularSemisimple (D.upper.matrixUnit (D.norm δ.val))
  rw [← hconj]
  exact D.upper.unitary.isRegularSemisimple_conj (D.regular_baseChange hreg) h

/-- The norm of a twisted conjugate of `δ` is a conjugate of the norm of `δ`. -/
theorem norm_twistedConj_mem_conjugacyClass (x δ : D.upper.G) :
    D.norm (twistedConj D.actionHomeomorph x δ) ∈
      TwistedOrbit (ContinuousMulEquiv.refl D.upper.G) (D.norm δ) :=
  ⟨x, (D.norm_twistedConj x δ).symm⟩

/-- **Twisted classes with a given norm class are relatively open.** Let `z` have regular
semisimple norm. Every `x` near `z` whose norm is conjugate to `N(z)` is a twisted conjugate of
`z`. -/
theorem eventually_mem_twistedOrbit {z : D.upper.G}
    (hz : D.upper.IsRegularSemisimple (D.norm z)) :
    ∀ᶠ x in 𝓝 z, D.norm x ∈ TwistedOrbit (ContinuousMulEquiv.refl D.upper.G) (D.norm z) →
      x ∈ TwistedOrbit D.actionHomeomorph z := by
  let m : D.upper.G × D.upper.G → D.upper.G := fun p => p.2 * p.1 * (D.action p.2)⁻¹ * z⁻¹
  have hm : Continuous m :=
    ((continuous_snd.mul continuous_fst).mul (D.continuous_action.comp continuous_snd).inv).mul
      continuous_const
  have hev : ∀ᶠ p in 𝓝 z ×ˢ 𝓝 (1 : D.upper.G), D.norm (m p * z) = D.norm z →
      ∃ s : D.upper.G, m p * z = s⁻¹ * z * D.action s := by
    have ht := hm.tendsto (z, 1)
    have h1 : m (z, 1) = 1 := by
      change 1 * z * (D.action 1)⁻¹ * z⁻¹ = 1
      rw [map_one, inv_one, mul_one, one_mul, mul_inv_cancel]
    rw [h1, nhds_prod_eq] at ht
    exact ht.eventually (D.eventually_exists_twistedConj_of_norm_eq hz)
  obtain ⟨pa, hpa, pb, hpb, hpp⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨Q, hQ, hQsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (eventually_exists_twistedConj_mem (ContinuousMulEquiv.refl D.upper.G) (D.norm z)
      (D.upper.isClosed_conjugacyClass hz).isLocallyClosed hpb)
  filter_upwards [hpa, D.continuous_norm.continuousAt.preimage_mem_nhds hQ] with x hxa hxQ hxO
  obtain ⟨k, hk, hkx⟩ := hQsub ⟨hxQ, hxO⟩
  change k⁻¹ * D.norm z * k = D.norm x at hkx
  have hx' : m (x, k) * z = k⁻¹⁻¹ * x * D.action k⁻¹ := by
    change k * x * (D.action k)⁻¹ * z⁻¹ * z = k⁻¹⁻¹ * x * D.action k⁻¹
    rw [map_inv, inv_inv, inv_mul_cancel_right]
  have hNx' : D.norm (m (x, k) * z) = D.norm z := by
    rw [hx', D.norm_twistedConj, ← hkx]
    group
  obtain ⟨s, hs⟩ := hpp hxa hk hNx'
  rw [hx'] at hs
  have hx : x = k⁻¹ * (s⁻¹ * z * D.action s) * D.action k := by
    rw [← hs, map_inv]
    group
  refine ⟨s * k, ?_⟩
  rw [hx]
  change (s * k)⁻¹ * z * D.action (s * k) = _
  rw [map_mul]
  group

/-- **The twisted orbit of an element with regular semisimple norm is closed.** -/
theorem isClosed_twistedOrbit {δ : D.upper.G} (hδ : D.upper.IsRegularSemisimple (D.norm δ)) :
    IsClosed (TwistedOrbit D.actionHomeomorph δ) := by
  have hΦ : IsClosed (D.norm ⁻¹' TwistedOrbit (ContinuousMulEquiv.refl D.upper.G) (D.norm δ)) :=
    (D.upper.isClosed_conjugacyClass hδ).preimage D.continuous_norm
  have hsub : TwistedOrbit D.actionHomeomorph δ ⊆
      D.norm ⁻¹' TwistedOrbit (ContinuousMulEquiv.refl D.upper.G) (D.norm δ) := by
    rintro _ ⟨x, rfl⟩
    exact D.norm_twistedConj_mem_conjugacyClass x δ
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨k₀, hk₀⟩ := hΦ.closure_subset_iff.mpr hsub hz
  have hk₀' : twistedConj (ContinuousMulEquiv.refl D.upper.G) k₀ (D.norm δ) = D.norm z := hk₀
  have hzreg : D.upper.IsRegularSemisimple (D.norm z) := by
    rw [← hk₀']
    change D.upper.unitary.IsRegularSemisimple (D.upper.matrixUnit (k₀⁻¹ * D.norm δ * k₀))
    rw [map_mul, map_mul, map_inv]
    have h := D.upper.unitary.isRegularSemisimple_conj hδ (D.upper.matrixUnit k₀)⁻¹
    rwa [MulAut.conj_apply, inv_inv] at h
  obtain ⟨_, ⟨g, rfl⟩, hx⟩ :=
    ((mem_closure_iff_frequently.mp hz).and_eventually (D.eventually_mem_twistedOrbit hzreg)).exists
  have hxN : D.norm (twistedConj D.actionHomeomorph g δ) ∈
      TwistedOrbit (ContinuousMulEquiv.refl D.upper.G) (D.norm z) := by
    obtain ⟨y, hy⟩ := D.norm_twistedConj_mem_conjugacyClass g δ
    replace hy : twistedConj (ContinuousMulEquiv.refl D.upper.G) y (D.norm δ) =
        D.norm (twistedConj D.actionHomeomorph g δ) := hy
    refine ⟨k₀⁻¹ * y, ?_⟩
    change twistedConj (ContinuousMulEquiv.refl D.upper.G) (k₀⁻¹ * y) (D.norm z) = _
    rw [← twistedConj_mul, ← hk₀', twistedConj_mul _ k₀ k₀⁻¹, mul_inv_cancel, twistedConj_one]
    exact hy
  obtain ⟨h, hh⟩ := hx hxN
  replace hh : twistedConj D.actionHomeomorph h z = twistedConj D.actionHomeomorph g δ := hh
  refine ⟨g * h⁻¹, ?_⟩
  change twistedConj D.actionHomeomorph (g * h⁻¹) δ = z
  rw [← twistedConj_mul, ← hh, twistedConj_mul, mul_inv_cancel, twistedConj_one]

/-- Twisted orbit functions of continuous compactly supported functions at elements with
regular semisimple norm are integrable for every quotient measure finite on compact sets. -/
theorem integrable_twistedOrbitFunction {δ : D.upper.G}
    (hδ : D.upper.IsRegularSemisimple (D.norm δ))
    [mq : MeasurableSpace
      (Langlands.Induction.LeftQuotient (twistedCentralizer D.action.toMonoidHom δ))]
    [bq : BorelSpace
      (Langlands.Induction.LeftQuotient (twistedCentralizer D.action.toMonoidHom δ))]
    (ν : Measure (Langlands.Induction.LeftQuotient (twistedCentralizer D.action.toMonoidHom δ)))
    [hν : IsFiniteMeasureOnCompacts ν] (φ : D.upper.G → ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Integrable (twistedOrbitFunction D.action.toMonoidHom δ φ) ν :=
  @twistedOrbitFunction_integrable_of_isClosed _ _ _ D.actionHomeomorph δ _ _ _ _
    (D.isClosed_twistedOrbit hδ) mq bq ν hν φ hφ hc

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
