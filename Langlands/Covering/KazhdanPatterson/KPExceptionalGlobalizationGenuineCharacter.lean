import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationStar
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCommutator
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Topology.ComplexCharacterExtension

/-! # A genuine exceptional character of the power center -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

/-- The homomorphism `z ↦ z / |z|` of `ℂˣ` onto the unit circle. -/
def complexUnitsNormalize : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))
    (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul]
    field_simp

theorem complexUnitsNormalize_apply (z : ℂˣ) :
    (complexUnitsNormalize z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := rfl

theorem norm_complexUnitsNormalize (z : ℂˣ) : ‖(complexUnitsNormalize z : ℂ)‖ = 1 := by
  rw [complexUnitsNormalize_apply, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr z.ne_zero)]

theorem complexUnitsNormalize_of_norm_eq_one {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    complexUnitsNormalize z = z := by
  apply Units.ext
  rw [complexUnitsNormalize_apply, hz, Complex.ofReal_one, div_one]

theorem continuous_complexUnitsNormalize : Continuous complexUnitsNormalize := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous fun z : ℂˣ => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
    refine Units.continuous_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)) ?_
    intro z
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  · change Continuous fun z : ℂˣ => ((complexUnitsNormalize z)⁻¹ : ℂˣ).val
    simp only [← map_inv]
    change Continuous fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) / (‖((z⁻¹ : ℂˣ) : ℂ)‖ : ℂ)
    refine Units.continuous_coe_inv.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_coe_inv)) ?_
    intro z
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (z⁻¹).ne_zero)

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σ₀" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

local notation "dK" => GroupScheme.GeneralLinear.diagonalMatrixUnits K

set_option hygiene false in
local notation "Z₀" => kpPowerCenterPreimage D₀ c

include hcoeff in
/-- Elements of the power-center preimage commute with the covered diagonal torus. -/
theorem kpPowerCenterPreimage_mul_comm {m x : (D₀).cocycle.Extension} (hm : m ∈ Z₀)
    (hx : x ∈ kpAdelicTorusPreimage D₀) : m * x = x * m := by
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  refine kpPowerCenterPreimage_central D₀ c (ideleHilbertPairing hζ)⁻¹ hskew
    coefficient_pow_eq_one ?_ hm hx
  intro x y t w hx hy
  exact kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
    (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
    (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy

/-- The commutative group structure of the power-center preimage. -/
abbrev kpPowerCenterCommGroup : CommGroup Z₀ :=
  { (inferInstance : Group Z₀) with
    mul_comm := fun a b => Subtype.ext (kpPowerCenterPreimage_mul_comm hc ρ hJ s hs hcoeff a.2
      (kpPowerCenterPreimage_le_kpAdelicTorusPreimage D₀ c b.2)) }

/-- The elements of the adelic cover whose local components all have determinant one. -/
def kpDetOneSubgroup : Subgroup (D₀).cocycle.Extension where
  carrier := {x | ∀ v, Matrix.GeneralLinearGroup.det (x.right v) = 1}
  one_mem' v := map_one _
  mul_mem' {x y} hx hy v := by
    change Matrix.GeneralLinearGroup.det (x.right v * y.right v) = 1
    rw [map_mul, hx v, hy v, one_mul]
  inv_mem' {x} hx v := by
    change Matrix.GeneralLinearGroup.det (x.right v)⁻¹ = 1
    rw [map_inv, hx v, inv_one]

/-- The subgroup of the power-center preimage generated by its rational diagonal elements, its
elements in the box product of `n`-th powers with local determinants one, and its elements in the
box product. -/
def kpExceptionalKernel (S T : Finset V) : Subgroup Z₀ :=
  ((σ₀).comp dK).range.subgroupOf Z₀ ⊔
      (kpPowerBoxProduct hc ρ hJ s hs hcoeff ⊓ kpDetOneSubgroup hc ρ hJ s hs).subgroupOf Z₀ ⊔
    (kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T).subgroupOf Z₀

omit [NumberField K] in
theorem diagonalMatrixUnits_injective_of_commRing {R : Type*} [CommRing R] :
    Function.Injective
      (GroupScheme.GeneralLinear.diagonalMatrixUnits R : (Fin r → Rˣ) → GL (Fin r) R) := by
  intro t t' h
  funext i
  apply Units.ext
  have hi := congrArg (fun x : GL (Fin r) R => (x : Matrix (Fin r) (Fin r) R) i i) h
  simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
    using hi

/-- A rational diagonal lift in the power-center preimage has its tuple of principal ideles in
the power center. -/
theorem unitEmbedding_mem_of_rationalLift_mem (t : Fin r → Kˣ) (h : σ₀ (dK t) ∈ Z₀) :
    (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t k)) ∈
      torusScalarPowerSubgroup (U := Ideles K) c n r := by
  obtain ⟨t₂, ht₂, he⟩ := h
  rw [kpNumberFieldAdelicProjection_rationalLift, adelicGL_rational_diagonalMatrixUnits] at he
  obtain rfl := diagonalMatrixUnits_injective_of_commRing he
  exact ht₂

/-- The adelic coroot lifts lie over matrices of determinant one at every place. -/
theorem kpAdelicCorootLift_mem_kpDetOneSubgroup {i j : Fin r} (hij : i ≠ j) (b : Ideles K) :
    kpAdelicCorootLift D₀ hij b ∈ kpDetOneSubgroup hc ρ hJ s hs := by
  obtain ⟨x, hx, hxv⟩ := exists_kpAdelicCorootLift_family D₀ coefficient_pow_eq_one hij b
  intro v
  rw [← hx, (D₀).coverMap_right_apply, hxv v]
  change Matrix.GeneralLinearGroup.det (projection _ (kpLocalCorootLift _ n hij _)) = 1
  rw [projection_kpLocalCorootLift _ (natCast_ne_zero_placeCompletion v (NeZero.ne n)) hij,
    det_diagonalUnits]
  simp [kpRootDiagonal, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- Under the hypotheses of `eq_one_of_inl_eq_mul_rationalLift`, the coefficients meet the
subgroup `kpExceptionalKernel` only in `1`. -/
theorem eq_one_of_inl_mem_kpExceptionalKernel (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (T' : Finset (HeightOneSpectrum (𝓞 K))) (hTT' : ∀ w ∈ T', (.inl w : V) ∈ T)
    (hT'S : ∀ w ∈ T', (.inl w : V) ∉ S)
    (hT' : ∀ u : (𝓞 K)ˣ, (∀ w ∈ T', Global.Arithmetic.LocalGlobalUnitPowers.IsLocalPower
        (2 * n ^ 2) w (Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap u)) →
      ∃ y : (𝓞 K)ˣ, y ^ (n ^ 2) = u)
    {a : rootsOfUnity n K}
    (ha : (⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ : Z₀) ∈
      kpExceptionalKernel hc ρ hJ s hs hcoeff hTor S T) : a = 1 := by
  let _ : CommGroup Z₀ := kpPowerCenterCommGroup (c := c) hc ρ hJ s hs hcoeff
  obtain ⟨y, hy, w, hw, hyw⟩ := Subgroup.mem_sup.mp ha
  obtain ⟨q, hq, x, hx, hqx⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨t, ht⟩ := Subgroup.mem_subgroupOf.mp hq
  have hxm := Subgroup.mem_subgroupOf.mp hx
  have hwm := Subgroup.mem_subgroupOf.mp hw
  have htq : σ₀ (dK t) = q := ht
  have hmem := unitEmbedding_mem_of_rationalLift_mem hc ρ hJ s hs hcoeff hTor t (htq ▸ q.2)
  refine eq_one_of_inl_eq_mul_rationalLift hc ρ hJ s hs hcoeff hTor S T hS T' hTT' hT'S hT' t
    hwm hmem hxm.1 hxm.2 ?_
  have h : (⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ : Z₀) = w * q * x := by
    rw [← hyw, ← hqx, mul_comm (q * x) w, mul_assoc]
  rw [htq]
  exact congrArg Subtype.val h

/-- A character of the power-center preimage extending `ε` on the coefficients and trivial on
`kpExceptionalKernel`. -/
theorem exists_kpGenuineCharacter (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (T' : Finset (HeightOneSpectrum (𝓞 K))) (hTT' : ∀ w ∈ T', (.inl w : V) ∈ T)
    (hT'S : ∀ w ∈ T', (.inl w : V) ∉ S)
    (hT' : ∀ u : (𝓞 K)ˣ, (∀ w ∈ T', Global.Arithmetic.LocalGlobalUnitPowers.IsLocalPower
        (2 * n ^ 2) w (Global.Arithmetic.LocalGlobalUnitPowers.integerUnitsMap u)) →
      ∃ y : (𝓞 K)ˣ, y ^ (n ^ 2) = u)
    (ε : rootsOfUnity n K →* ℂˣ) :
    ∃ κ : Z₀ →* ℂˣ,
      (∀ a, κ ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a) ∧
        ∀ m ∈ kpExceptionalKernel hc ρ hJ s hs hcoeff hTor S T, κ m = 1 := by
  let _ : CommGroup Z₀ := kpPowerCenterCommGroup (c := c) hc ρ hJ s hs hcoeff
  let N := kpExceptionalKernel (c := c) hc ρ hJ s hs hcoeff hTor S T
  let ι₀ : rootsOfUnity n K →* Z₀ :=
    (inl (D₀).cocycle).codRestrict Z₀ (inl_mem_kpPowerCenterPreimage D₀ c)
  let f : rootsOfUnity n K →* Z₀ ⧸ N := (QuotientGroup.mk' N).comp ι₀
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    exact eq_one_of_inl_mem_kpExceptionalKernel hc ρ hJ s hs hcoeff hTor S T hS T' hTT' hT'S hT'
      ((QuotientGroup.eq_one_iff (ι₀ a)).mp ha)
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension f hf ε
  refine ⟨χ.comp (QuotientGroup.mk' N), fun a => DFunLike.congr_fun hχ a, fun m hm => ?_⟩
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm,
    map_one]

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]

/-- A unitary quasicharacter of Kazhdan and Patterson extending `ε` on the coefficients and
trivial on the adelic power coroots. -/
theorem exists_kpUnitaryGenuineCharacter
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) :
    ∃ κ : Z₀ →* ℂˣ, IsKPEisensteinCharacter D₀ c σ₀ ε κ ∧ (∀ m, ‖(κ m : ℂ)‖ = 1) ∧
      ∀ {i j : Fin r} (hij : i ≠ j) (x : Ideles K), κ (kpAdelicPowerCoroot D₀ c hij x) = 1 := by
  classical
  have hfin := Filter.eventually_cofinite.mp ((eventually_kpNumberFieldTamePlaces (K := K) n).and hOpen)
  let S : Finset V := hfin.toFinset
  have hSv : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n ∧
      IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension) := by
    intro v hv
    by_contra h
    exact hv (hfin.mem_toFinset.mpr h)
  obtain ⟨T', hdisj, hT'⟩ :=
    Global.Arithmetic.LocalGlobalUnitPowers.exists_finset_unit_pow_of_isLocalPower (K := K)
      (m := n ^ 2) (pow_ne_zero 2 (NeZero.ne n)) (S.preimage Sum.inl Sum.inl_injective.injOn)
  let T : Finset V := T'.map ⟨Sum.inl, Sum.inl_injective⟩
  have hTT' : ∀ w ∈ T', (.inl w : V) ∈ T := fun w hw =>
    Finset.mem_map_of_mem ⟨Sum.inl, Sum.inl_injective⟩ hw
  have hT'S : ∀ w ∈ T', (.inl w : V) ∉ S := fun w hw hS =>
    Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mpr hS) hw
  obtain ⟨κ, hκε, hκ⟩ := exists_kpGenuineCharacter hc ρ hJ s hs hcoeff hTor S T
    (fun v hv => (hSv v hv).1) T' hTT' hT'S hT' ε
  let κ' : Z₀ →* ℂˣ := complexUnitsNormalize.comp κ
  have hκ' : ∀ m ∈ kpExceptionalKernel (c := c) hc ρ hJ s hs hcoeff hTor S T, κ' m = 1 := by
    intro m hm
    rw [MonoidHom.comp_apply, hκ m hm, map_one]
  have hεn : ∀ a : rootsOfUnity n K, ‖((ε a : ℂˣ) : ℂ)‖ = 1 := by
    intro a
    refine Complex.norm_eq_one_of_pow_eq_one ?_ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    have ha : a ^ n = 1 := coefficient_pow_eq_one a
    rw [ha, map_one, Units.val_one]
  refine ⟨κ', ⟨?_, fun a => ?_, fun t m hm => hκ' m ?_⟩, fun m => norm_complexUnitsNormalize _,
    fun {i j} hij x => hκ' _ ?_⟩
  · let _ : TopologicalSpace (D₀).cocycle.Extension := (D₀).adelicTopology
    have _ : IsTopologicalGroup (D₀).cocycle.Extension := (D₀).adelic_isTopologicalGroup hOpen
    let N : Subgroup Z₀ := (kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T).subgroupOf Z₀
    have hbox : IsOpen ((kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T).subgroupOf
        (kpAdelicTorusPreimage D₀) : Set (kpAdelicTorusPreimage D₀)) :=
      isOpen_kpExceptionalBoxProduct hc ρ hJ s hs hcoeff hOpen hπ S T (fun v hv => (hSv v hv).2)
    have hι : Continuous (fun x : Z₀ => (⟨x.1, kpPowerCenterPreimage_le_kpAdelicTorusPreimage D₀ c
        x.2⟩ : kpAdelicTorusPreimage D₀)) :=
      continuous_subtype_val.subtype_mk _
    have hN : IsOpen (N : Set Z₀) := hbox.preimage hι
    refine Langlands.Topology.continuous_monoidHom_of_open_subgroup N hN κ' ?_
    have h1 : κ'.comp N.subtype = 1 :=
      MonoidHom.ext fun m => hκ' _ (Subgroup.mem_sup_right m.2)
    rw [h1]
    exact continuous_const
  · rw [MonoidHom.comp_apply, hκε a]
    exact complexUnitsNormalize_of_norm_eq_one (hεn a)
  · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mpr ⟨t, hm.symm⟩))
  · refine Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr ?_))
    exact ⟨kpAdelicCorootLift_pow_mem_kpPowerBoxProduct hc ρ hJ s hs hcoeff hij x,
      kpAdelicCorootLift_mem_kpDetOneSubgroup hc ρ hJ s hs hij (x ^ n)⟩

/-- An exceptional quasicharacter of Kazhdan and Patterson extending `ε`, with a real exponent:
the unramified twist of a unitary genuine character trivial on the power coroots by the Borel
character with `ν i = -i / n`. -/
theorem exists_kpExceptionalBaseCharacter
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) :
    ∃ (ω : Z₀ →* ℂˣ) (l : Fin r → ℝ), IsKPEisensteinCharacter D₀ c σ₀ ε ω ∧
      IsKPEisensteinExponent D₀ c ω l ∧ IsKPAdelicExceptionalCharacter D₀ c ω := by
  obtain ⟨κ, hκ, hnorm, hcor⟩ :=
    exists_kpUnitaryGenuineCharacter hc ρ hJ s hs hcoeff hTor hOpen hπ ε
  let ν : Fin r → ℂ := fun k => -((k.val : ℂ)) / (n : ℂ)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp0 : IsKPEisensteinExponent D₀ c κ (fun _ => 0) := by
    intro m t _
    simp [hnorm m]
  refine ⟨kpEisensteinTwist D₀ c ν κ, _, hκ.twist D₀ c hOpen hπ
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor) ν,
    IsKPEisensteinExponent.twist D₀ c hexp0 ν, ?_⟩
  intro i j hj x m m' hpm hpm' hm
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  have heq : m ^ n * (m * m' * m⁻¹ * m'⁻¹) ^ (n * (n - 1) / 2) =
      kpAdelicCorootLift D₀ hij (x ^ n) := by
    rw [← kpRootPowerLift_eq_kpAdelicCorootLift hζ c hc ρ hJ s hs hcoeff hij x]
    have h1 : kpSignMatrix K i = kpNumberFieldAdelicProjection D₀ m' := hpm'.symm
    have h2 : kpCorootMatrix i j x = kpNumberFieldAdelicProjection D₀ m := hpm.symm
    rw [h1, h2, kpRootPowerLift_eq D₀ coefficient_pow_eq_one m m', commutatorElement_def]
  have hω : (⟨_, hm⟩ : Z₀) = kpAdelicPowerCoroot D₀ c hij x := Subtype.ext heq
  have hν : (n : ℂ) * (ν i - ν j) = ((1 : ℝ) : ℂ) := by
    simp only [ν]
    rw [hj]
    push_cast
    field_simp
    ring
  rw [hω, kpEisensteinTwist_powerCoroot D₀ c ν κ hij x, hcor hij x, one_mul, hν,
    HeckeCharacter.normPower_ofReal_apply, Real.rpow_one]
  rfl

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
