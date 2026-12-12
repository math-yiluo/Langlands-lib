import Langlands.Covering.KazhdanPatterson.KPTraceAdelicScalarPower
import Langlands.Global.Arithmetic.LocalGlobalUnitPowers

/-! # The kernel of the adelic scalar power modulo principal ideles -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory IsDedekindDomain
open GeneralLinear (scalar)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

open private eval_kpPlaceIdeleInclusion from Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower

theorem kpTraceIdeleComponent_inclusion (v w : V) (a : (F v)ˣ) :
    kpTraceIdeleComponent w (kpPlaceIdeleInclusion v a) =
      Pi.mulSingle (M := fun q : V => (F q)ˣ) v a w := by
  apply Units.ext
  rw [kpTraceIdeleComponent_val]
  exact congrArg Units.val (eval_kpPlaceIdeleInclusion v w a)

private theorem tendsto_val_placeProd (x : Ideles K) :
    Tendsto (fun s : Finset V => (∏ v ∈ s, kpPlaceIdeleInclusion v
      (kpTraceIdeleComponent v x)).val) atTop (𝓝 x.val) := by
  let y := kpNumberFieldAdeleEquiv.symm x.val
  let S : Set V := {v | y v ∈ O v}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr y.2
  let z : RestrictedProduct F (fun v => O v) (𝓟 S) := ⟨y, eventually_principal.mpr fun _ h => h⟩
  let t (s : Finset V) : RestrictedProduct F (fun v => O v) (𝓟 S) :=
    ⟨fun v => if v ∈ s then y v else 1, eventually_principal.mpr fun v hv => by
      change (if v ∈ s then y v else 1) ∈ O v
      split
      · exact hv
      · exact (O v).one_mem⟩
  have ht : Tendsto t atTop (𝓝 z) := by
    apply RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({v} : Finset V)] with s hs
    exact (ite_eq_left (show v ∈ s from hs (Finset.mem_singleton_self v))).symm
  have hu := (RestrictedProduct.continuous_inclusion (R := F) (A := fun v => O v) hS).continuousAt.tendsto.comp ht
  apply kpNumberFieldAdeleHomeomorph.symm.isEmbedding.tendsto_nhds_iff.mpr
  refine hu.congr' (Eventually.of_forall fun s => ?_)
  ext w
  change (if w ∈ s then y w else 1) = (kpNumberFieldAdeleEquiv.symm _ ) w
  rw [← kpTraceIdeleComponent_val w (∏ v ∈ s, kpPlaceIdeleInclusion v (kpTraceIdeleComponent v x)),
    map_prod]
  by_cases hw : w ∈ s
  · rw [ite_eq_left hw, Finset.prod_eq_single_of_mem w hw, kpTraceIdeleComponent_inclusion,
      Pi.mulSingle_eq_same, kpTraceIdeleComponent_val]
    · intro v _ hv
      rw [kpTraceIdeleComponent_inclusion, Pi.mulSingle_eq_of_ne (Ne.symm hv)]
  · rw [ite_eq_right hw, Finset.prod_eq_one]
    · rfl
    · intro v hv
      rw [kpTraceIdeleComponent_inclusion, Pi.mulSingle_eq_of_ne (show w ≠ v by grind)]

/-- The directed products of the individual components converge in the idele topology. -/
theorem hasProd_kpPlaceIdeleInclusion (x : Ideles K) :
    HasProd (fun v => kpPlaceIdeleInclusion v (kpTraceIdeleComponent v x)) x := by
  apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
  refine (tendsto_val_placeProd x).prodMk_nhds ?_
  have hi := tendsto_val_placeProd x⁻¹
  simp only [map_inv, Finset.prod_inv_distrib] at hi
  exact (MulOpposite.continuous_op.tendsto _).comp hi

omit [NeZero n] in
/-- A continuous homomorphism trivial on the local roots of unity kills idelic torsion
of the same exponent, including ideles with infinitely many nontrivial components. -/
theorem map_eq_one_of_idele_pow_eq_one {G : Type*} [CommMonoid G] [TopologicalSpace G]
    [T2Space G] (f : Ideles K →* G) (hf : Continuous f)
    (hloc : ∀ (v : V) (a : (F v)ˣ), a ^ n = 1 → f (kpPlaceIdeleInclusion v a) = 1)
    {x : Ideles K} (hx : x ^ n = 1) : f x = 1 := by
  have h := (hasProd_kpPlaceIdeleInclusion x).map f hf
  have he (v : V) : f (kpPlaceIdeleInclusion v (kpTraceIdeleComponent v x)) = 1 := by
    apply hloc
    rw [← map_pow, hx, map_one]
  simp only [Function.comp_def, he] at h
  exact h.unique hasProd_one

/-- If an idelic power is principal then the underlying rational element is a power. -/
theorem exists_pow_eq_of_idele_pow_eq_principal (hζ : (primitiveRoots n K).Nonempty)
    {x : Ideles K} {a : Kˣ} (hx : x ^ n = Global.diagonalUnits K a) : ∃ b : Kˣ, b ^ n = a := by
  apply Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow (NeZero.ne n) hζ
  apply Eventually.of_forall
  intro v
  refine ⟨(finiteIdeleProjection K v x).val, ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← map_pow, hx]
  rfl

/-- A continuous character killing all local roots of unity of order dividing `n` takes
on any idelic `n`-th root of a principal idele its value on a rational root. -/
theorem map_eq_of_idele_pow_eq_principal (hζ : (primitiveRoots n K).Nonempty)
    {G : Type*} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (f : Ideles K →* G) (hf : Continuous f)
    (hloc : ∀ (v : V) (b : (F v)ˣ), b ^ n = 1 → f (kpPlaceIdeleInclusion v b) = 1)
    {x : Ideles K} {a : Kˣ} (hx : x ^ n = Global.diagonalUnits K a) :
    ∃ b : Kˣ, b ^ n = a ∧ f x = f (Global.diagonalUnits K b) := by
  obtain ⟨b, hb⟩ := exists_pow_eq_of_idele_pow_eq_principal hζ hx
  refine ⟨b, hb, div_eq_one.mp ?_⟩
  rw [← map_div]
  apply map_eq_one_of_idele_pow_eq_one f hf hloc
  rw [div_pow, ← map_pow, hb, hx]
  exact div_eq_one.mpr rfl

open NormalizedTwoCocycle.Extension (projection sectionMap)
namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "L" => adelicScalarPower hζ c hc ρ hJ s hs
variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  [∀ v, T2Space ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]

include hOpen hπ hcoeff in
/-- The lift of an idelic root of a principal idele agrees with the rational splitting
on the corresponding scalar, independently of the choice of idelic root. -/
theorem adelicScalarPower_of_pow_eq_principal (σ : RationalGL K r →* E)
    (hσ : ∀ γ, P (σ γ) = AdelicGL.rational K r γ)
    {x : Ideles K} {a : Kˣ} (hx : x ^ n = Global.diagonalUnits K a) : L x = σ (scalar a) := by
  let _ := (D₀).adelicTopology
  let _ := (D₀).adelic_t2Space hOpen hπ
  let _ : CommGroup (Subgroup.center E) :=
    { (inferInstance : Group (Subgroup.center E)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let f := adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff
  have hloc (v : V) (b : (F v)ˣ) (hb : b ^ n = 1) : f (kpPlaceIdeleInclusion v b) = 1 := by
    apply Subtype.ext
    change L (kpPlaceIdeleInclusion v b) = 1
    rw [adelicScalarPower_place hζ c hc ρ hJ s hs hcoeff, scalarPowerLift, hb, map_one,
      show sectionMap (kpNumberFieldLocalBruhatCocycle hζ c hc ρ v) 1 = 1 from rfl, map_one, map_one]
  obtain ⟨b, hb, he⟩ := map_eq_of_idele_pow_eq_principal hζ f
    (continuous_adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff hOpen hπ) hloc hx
  have he' : L x = L (Global.diagonalUnits K b) := congrArg Subtype.val he
  rw [he', adelicScalarPower_principal hζ c hc ρ hJ s hs σ hσ, hb]

open NormalizedTwoCocycle.Extension (inl inl_injective)
local notation "I" => inl (RestrictedProductCocycleData.cocycle D₀)

/-- The homomorphism imposing both coefficient and scalar constraints on the adelic center. -/
def adelicCoefficientScalarPower (hcoeff : ∀ (v : V) (α : TypeARoot (r + 1)) (a b : (F v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) :
    rootsOfUnity n K × Ideles K →* Subgroup.center E where
  toFun p := ⟨I p.1 * L p.2, (Subgroup.center _).mul_mem ((D₀).cocycle.inl_mem_center _)
    (adelicScalarPower_mem_center hζ c hc ρ hJ s hs _)⟩
  map_one' := by
    apply Subtype.ext
    change I 1 * L 1 = 1
    rw [map_one, one_mul]
    exact congrArg Subtype.val (map_one (adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff))
  map_mul' p q := by
    apply Subtype.ext
    change I (p.1 * q.1) * L (p.2 * q.2) = I p.1 * L p.2 * (I q.1 * L q.2)
    rw [map_mul, adelicScalarPower_mul hζ c hc ρ hJ s hs hcoeff]
    exact (show Commute (I q.1) (L p.2) from
      (Subgroup.mem_center_iff.mp ((D₀).cocycle.inl_mem_center q.1) _).symm).mul_mul_mul_comm _ _

local notation "j" => adelicCoefficientScalarPower hζ c hc ρ hJ s hs hcoeff

include hOpen hπ hcoeff in
/-- On the preimage of split rational scalars, the coefficient is trivial and the idelic
character takes value one. -/
theorem adelicCoefficientScalarPower_rational (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ γ, P (σ γ) = AdelicGL.rational K r γ)
    (ω : Ideles K →* ℂˣ) (hω : Continuous ω)
    (hRat : ∀ b : Kˣ, ω (Global.diagonalUnits K b) = 1)
    (hLoc : ∀ (v : V) (b : (F v)ˣ), b ^ n = 1 → ω (kpPlaceIdeleInclusion v b) = 1)
    {p : rootsOfUnity n K × Ideles K} {a : Kˣ} (hp : (j p).val = σ (scalar a)) :
    p.1 = 1 ∧ ω p.2 = 1 := by
  change I p.1 * L p.2 = σ (scalar a) at hp
  have hx : p.2 ^ n = Global.diagonalUnits K a := by
    apply (GeneralLinear.scalarEmbedding (R := Adeles K) hr).injective
    change scalar (p.2 ^ n) = scalar (n := r) (Global.diagonalUnits K a)
    have he := congrArg P hp
    rw [map_mul, kpNumberFieldAdelicProjection_inl, one_mul, projection_adelicScalarPower, hσ] at he
    change _ = AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun _ => a)) at he
    rw [rational_diagonalMatrixUnits] at he
    exact he
  constructor
  · rw [adelicScalarPower_of_pow_eq_principal hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ hx] at hp
    apply inl_injective (D₀).cocycle
    rw [map_one]
    exact mul_right_cancel (hp.trans (one_mul _).symm)
  · obtain ⟨b, _, he⟩ := map_eq_of_idele_pow_eq_principal hζ ω hω hLoc hx
    exact he.trans (hRat b)

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
