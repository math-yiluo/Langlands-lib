import Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitSections
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Existence of the data `H̃_{*,𝔸}` and `ω_*`

Kazhdan and Patterson (*Metaplectic forms*, §II.1, pp. 107–109) realize the sections `𝓕₀(ω)` of
the Eisenstein series through the restricted product `H̃_{*,𝔸}` of local maximal commutative
subgroups `H̃_{*,v}` of the torus covers and a quasicharacter `ω_*` of `H̃_{*,𝔸}` extending `ω` and
trivial on the rational points. This module proves that such data exist.

* `exists_maximal_commutative_between`: a commutative subgroup of a subgroup `T` lies in a
  maximal commutative subgroup of `T` (Zorn's lemma).
* `exists_isKPLocalMaximalAbelianFamily`: every cover over the tame linear level has a family as
  in `IsKPLocalMaximalAbelianFamily`, containing at every place the lifted integral diagonal group
  (which is commutative, `liftedLevel_inf_kpLocalTorusPreimage_commute`).
* `kpPowerCenterPreimage_le_kpAdelicLocalProduct`: if `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸`, it lies
  in the restricted product of every such family.
* `exists_monoidHom_extension`: a character with values in `ℂˣ` of a subgroup of a commutative
  group extends to the group, since `ℂˣ` is divisible (`complexUnitsDivisibleBy`).
* `exists_isKPStarCharacter`: if `𝓕₀(ω)` contains a nonzero function, then `ω` extends to a
  continuous character `ω_*` of `H̃_{*,𝔸}` trivial on its rational elements (`IsKPStarCharacter`).
  The extension `ω₀` of `ω` to `H*_k H̃_{n,𝔸} Z̃_𝔸` is continuous there, because for a section `f`
  with `f(g₀) ≠ 0` it equals `s ↦ f(s g₀) / (δ_B^{1/2}(s) f(g₀))`. Let `L` be a subgroup of small
  elements with trivial archimedean component (`kpAdelicTorus_small`); by the absence of small
  subgroups in `ℂˣ`, `ω₀` is trivial on the intersection `L ∩ H*_k H̃_{n,𝔸} Z̃_𝔸` (it is defined
  only on `H*_k H̃_{n,𝔸} Z̃_𝔸`). Hence `s l ↦ ω₀(s)` is a well-defined character `χ₁` of the open
  subgroup `(H*_k H̃_{n,𝔸} Z̃_𝔸 ∩ H̃_{*,𝔸}) (L ∩ H̃_{*,𝔸})`, and `χ₁` extends, by divisibility, to
  a character of `H̃_{*,𝔸}`. It is continuous at `1`: by a second application of
  `kpAdelicTorus_small`, an element near `1` is `a l` with `a ∈ H̃_{n,𝔸} Z̃_𝔸` near `1` and `l ∈ L`,
  and the value there is `ω(a)`.
-/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology NumberField KTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Extension

/-- The additive group of `ℂˣ` is divisible: every unit has an `n`-th root for `n ≠ 0`. -/
@[instance_reducible]
def complexUnitsDivisibleBy : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    refine ⟨Additive.ofMul (Units.mk0 (Complex.exp (Complex.log ((Additive.toMul x : ℂˣ) : ℂ) / n))
      (Complex.exp_ne_zero _)), ?_⟩
    change Additive.ofMul (_ ^ n) = x
    apply Additive.toMul.injective
    apply Units.ext
    rw [toMul_ofMul, Units.val_zpow_eq_zpow_val, toMul_ofMul, Units.val_mk0, ← Complex.exp_int_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn), Complex.exp_log (Units.ne_zero _)]

/-- A character of a subgroup of a commutative group with values in `ℂˣ` extends to the whole
group, since `ℂˣ` is divisible. -/
theorem exists_monoidHom_extension {G : Type*} [CommGroup G] (Q : Subgroup G) (χ : Q →* ℂˣ) :
    ∃ ψ : G →* ℂˣ, ∀ q : Q, ψ q = χ q := by
  let _ := complexUnitsDivisibleBy
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible _)
    (MonoidHom.toAdditive Q.subtype) (fun a b hab => Additive.toMul.injective
      (Subtype.ext (Additive.ofMul.injective hab))) (MonoidHom.toAdditive χ)
  refine ⟨MonoidHom.toAdditive.symm h, fun q => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hh (Additive.ofMul q))

/-- The same extension for a group whose multiplication is commutative, without a
`CommGroup` instance. -/
theorem exists_monoidHom_extension_of_commute {G : Type*} [Group G]
    (hG : ∀ a b : G, a * b = b * a) (Q : Subgroup G) (χ : Q →* ℂˣ) :
    ∃ ψ : G →* ℂˣ, ∀ q : Q, ψ q = χ q := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hG }
  exact exists_monoidHom_extension Q χ

end Extension

section Star

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "T" => kpAdelicTorusPreimage D
local notation "M" => kpPowerCenterPreimage D c
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "p" => kpNumberFieldAdelicProjection D

include hOpen hπ in
/-- **Existence of `ω_*`.** Let `ω` be a character of `H̃_{n,𝔸} Z̃_𝔸`, with `H̃_{n,𝔸} Z̃_𝔸`
central in `H̃_𝔸`, `ω₀` its extension to
`H*_k H̃_{n,𝔸} Z̃_𝔸` trivial on the rational torus, and `H` a family of local maximal commutative
subgroups whose restricted product `H̃_{*,𝔸}` contains `H̃_{n,𝔸} Z̃_𝔸`. If `𝓕₀(ω)` contains a
function `f` with `f(g₀) ≠ 0`, then `ω` extends to a continuous character `ω_*` of `H̃_{*,𝔸}`
trivial on its rational elements (`IsKPStarCharacter`). -/
theorem exists_isKPStarCharacter
    (hcent : ∀ m ∈ M, ∀ x ∈ T, m * x = x * m)
    {ω : M →* ℂˣ}
    {ω₀ : S →* ℂˣ} (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H)
    (hc : M ≤ kpAdelicLocalProduct D H)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {g₀ : D.cocycle.Extension} (hf₀ : f g₀ ≠ 0) :
    ∃ ω' : kpAdelicLocalProduct D H →* ℂˣ,
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' := by
  let : TopologicalSpace D.cocycle.Extension := D.adelicTopology
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  set Hs := kpAdelicLocalProduct D H
  have hHT : Hs ≤ T := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  have hTB : T ≤ borelPreimage p := kpAdelicTorusPreimage_le_borelPreimage D
  have hST : S ≤ T := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
  have hMS : M ≤ S := le_sup_right
  have hHcomm : ∀ a ∈ Hs, ∀ b ∈ Hs, a * b = b * a :=
    fun a ha b hb => kpAdelicLocalProduct_commute D H hH.2.1 ha hb
  obtain ⟨⟨hfc, -, -, hfM, -⟩, hfrat⟩ := Submodule.mem_inf.mp hf
  have hp : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  -- the continuous function `φ(u) = f(u g₀) / (δ_B^{1/2}(u) f(g₀))` on `H̃_𝔸`
  let δT : T → ℂ := fun u => (borelHalfModulus p ⟨u, hTB u.2⟩ : ℂ)
  have hδc : Continuous δT :=
    continuous_borelHalfModulus_of_le_borelTorusPreimage hp (fun _ h => h) hTB
  have hδ0 (u : T) : δT u ≠ 0 := Units.ne_zero _
  let φ : T → ℂ := fun u => f (u * g₀) * (δT u)⁻¹ * (f g₀)⁻¹
  have hφc : Continuous φ :=
    ((hfc.comp (continuous_subtype_val.mul continuous_const)).mul (hδc.inv₀ hδ0)).mul
      continuous_const
  have hδ1 : δT 1 = 1 := by
    change (borelHalfModulus p ⟨1, hTB (one_mem _)⟩ : ℂ) = 1
    rw [show (⟨1, hTB (one_mem _)⟩ : borelPreimage p) = 1 from rfl, map_one, Units.val_one]
  have hφ1 : φ 1 = 1 := by
    change f (1 * g₀) * (δT 1)⁻¹ * (f g₀)⁻¹ = 1
    rw [one_mul, hδ1, inv_one, mul_one, mul_inv_cancel₀ hf₀]
  -- on `H*_k H̃_{n,𝔸} Z̃_𝔸`, `φ` is `ω₀`
  have hφS : ∀ (s : D.cocycle.Extension) (hsS : s ∈ S), φ ⟨s, hST hsS⟩ = ω₀ ⟨s, hsS⟩ := by
    intro s hsS
    obtain ⟨t, m, hm, rfl⟩ := (mem_kpRationalPowerCenterSubgroup_iff σ hσ hcent).mp hsS
    have hdT : σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ S :=
      Subgroup.mem_sup_left ⟨t, rfl⟩
    have hω₀s : ω₀ ⟨_, hsS⟩ = ω ⟨m, hm⟩ := by
      rw [show (⟨_, hsS⟩ : S) = ⟨_, hdT⟩ * ⟨m, hMS hm⟩ from rfl, map_mul, hω₀.2 t _ rfl,
        hω₀.1 ⟨m, hm⟩, one_mul]
    have hδs : δT ⟨_, hST hsS⟩ = (borelHalfModulus p ⟨m, hTB (hST (hMS hm))⟩ : ℂ) := by
      change (borelHalfModulus p ⟨_, hTB (hST hsS)⟩ : ℂ) = _
      rw [show (⟨_, hTB (hST hsS)⟩ : borelPreimage p) = ⟨_, hTB (hST hdT)⟩ * ⟨m, hTB (hST (hMS hm))⟩
        from rfl, map_mul, borelHalfModulus_eq_one_of_map_eq_rational (hTB (hST hdT)) t (hσ _),
        one_mul]
    have hf1 : f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m * g₀) =
        (ω ⟨m, hm⟩ : ℂ) * (borelHalfModulus p ⟨m, hTB (hST (hMS hm))⟩ : ℂ) * f g₀ := by
      rw [mul_assoc, hfrat t, hfM ⟨m, hm⟩ g₀]
    change f (_ * g₀) * (δT ⟨_, hST hsS⟩)⁻¹ * (f g₀)⁻¹ = (ω₀ ⟨_, hsS⟩ : ℂ)
    rw [hf1, hδs, hω₀s]
    field_simp
  have hWmem (ε : ℝ) (hε : 0 < ε) : φ ⁻¹' {z : ℂ | ‖z - 1‖ < ε} ∈ 𝓝 (1 : T) := by
    refine hφc.continuousAt.preimage_mem_nhds ?_
    rw [hφ1]
    have h := Metric.ball_mem_nhds (1 : ℂ) hε
    simpa only [Metric.ball, dist_eq_norm] using h
  -- a small subgroup `L` of elements with trivial archimedean component; `ω₀` is trivial on `S ∩ L`
  obtain ⟨L, hLU, hLinf, N₀, hN₀, hN₀'⟩ :=
    kpAdelicTorus_small D hOpen c hπ _ (hWmem (1 / 2) (by norm_num))
  have hSL : ∀ (s : D.cocycle.Extension) (hsS : s ∈ S), (⟨s, hST hsS⟩ : T) ∈ L →
      ω₀ ⟨s, hsS⟩ = 1 := by
    intro s hsS hsL
    apply Units.ext
    rw [Units.val_one]
    refine complex_eq_one_of_forall_norm_pow_sub_one_le (ε := 1 / 2) (by norm_num) fun k => ?_
    have hk : (⟨s, hST hsS⟩ : T) ^ k ∈ L := pow_mem hsL k
    have h1 : ‖φ ((⟨s, hST hsS⟩ : T) ^ k) - 1‖ < 1 / 2 := hLU hk
    have h2 : (⟨s, hST hsS⟩ : T) ^ k = ⟨s ^ k, hST (pow_mem hsS k)⟩ := Subtype.ext (by simp)
    rw [h2, hφS (s ^ k) (pow_mem hsS k)] at h1
    have h4 : (ω₀ ⟨s ^ k, pow_mem hsS k⟩ : ℂ) = (ω₀ ⟨s, hsS⟩ : ℂ) ^ k := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      rfl
    rw [h4] at h1
    exact h1.le
  -- the subgroup `Q = (H*_k H̃_{n,𝔸} Z̃_𝔸 ∩ H̃_{*,𝔸}) (L ∩ H̃_{*,𝔸})` of `H̃_{*,𝔸}`
  let Q : Subgroup Hs :=
    { carrier := {h | ∃ s ∈ S, s ∈ Hs ∧ ∃ l : T, l ∈ L ∧ (l : D.cocycle.Extension) ∈ Hs ∧
        (h : D.cocycle.Extension) = s * l}
      one_mem' := ⟨1, one_mem _, one_mem _, 1, one_mem _, one_mem _, by simp⟩
      mul_mem' := by
        rintro a b ⟨s, hs, hsH, l, hl, hlH, ha⟩ ⟨s', hs', hs'H, l', hl', hl'H, hb⟩
        refine ⟨s * s', mul_mem hs hs', mul_mem hsH hs'H, l * l', mul_mem hl hl',
          mul_mem hlH hl'H, ?_⟩
        change (a : D.cocycle.Extension) * b = s * s' * ((l : D.cocycle.Extension) * l')
        rw [ha, hb, mul_assoc, ← mul_assoc (l : D.cocycle.Extension), hHcomm _ hlH _ hs'H]
        group
      inv_mem' := by
        rintro a ⟨s, hs, hsH, l, hl, hlH, ha⟩
        refine ⟨s⁻¹, inv_mem hs, inv_mem hsH, l⁻¹, inv_mem hl, inv_mem hlH, ?_⟩
        change (a : D.cocycle.Extension)⁻¹ = s⁻¹ * (l : D.cocycle.Extension)⁻¹
        rw [ha, mul_inv_rev, hHcomm _ (inv_mem hlH) _ (inv_mem hsH)] }
  have hQ (q : Q) : ∃ s ∈ S, s ∈ Hs ∧ ∃ l : T, l ∈ L ∧ (l : D.cocycle.Extension) ∈ Hs ∧
      ((q : Hs) : D.cocycle.Extension) = s * l := q.2
  choose sQ hsQ hsQH lQ hlQ hlQH hqQ using hQ
  have hwd : ∀ (q : Q) (s : D.cocycle.Extension) (hs : s ∈ S) (l : T), l ∈ L →
      ((q : Hs) : D.cocycle.Extension) = s * l → ω₀ ⟨s, hs⟩ = ω₀ ⟨sQ q, hsQ q⟩ := by
    intro q s hs l hl hq
    have he : (sQ q)⁻¹ * s = ((lQ q * l⁻¹ : T) : D.cocycle.Extension) := by
      have h := (hqQ q).symm.trans hq
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      calc (sQ q)⁻¹ * s = (sQ q)⁻¹ * (s * l) * (l : D.cocycle.Extension)⁻¹ := by group
        _ = (sQ q)⁻¹ * (sQ q * lQ q) * (l : D.cocycle.Extension)⁻¹ := by rw [h]
        _ = lQ q * (l : D.cocycle.Extension)⁻¹ := by group
    have hmem : (sQ q)⁻¹ * s ∈ S := mul_mem (inv_mem (hsQ q)) hs
    have hL : (⟨(sQ q)⁻¹ * s, hST hmem⟩ : T) ∈ L := by
      rw [show (⟨(sQ q)⁻¹ * s, hST hmem⟩ : T) = lQ q * l⁻¹ from Subtype.ext he]
      exact mul_mem (hlQ q) (inv_mem hl)
    have h1 := hSL _ hmem hL
    rw [show (⟨(sQ q)⁻¹ * s, hmem⟩ : S) = (⟨sQ q, hsQ q⟩ : S)⁻¹ * ⟨s, hs⟩ from rfl, map_mul,
      map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  let χ₁ : Q →* ℂˣ :=
    { toFun := fun q => ω₀ ⟨sQ q, hsQ q⟩
      map_one' := by
        refine (hwd 1 1 (one_mem _) 1 (one_mem _) (by simp)).symm.trans ?_
        exact map_one ω₀
      map_mul' := fun q q' => by
        have hprod : ((q * q' : Q) : Hs).val =
            (sQ q * sQ q') * ((lQ q * lQ q' : T) : D.cocycle.Extension) := by
          change ((q : Hs) : D.cocycle.Extension) * ((q' : Hs) : D.cocycle.Extension) = _
          rw [hqQ q, hqQ q', Subgroup.coe_mul, mul_assoc, ← mul_assoc (lQ q : D.cocycle.Extension),
            hHcomm _ (hlQH q) _ (hsQH q')]
          group
        rw [← hwd (q * q') _ (mul_mem (hsQ q) (hsQ q')) _ (mul_mem (hlQ q) (hlQ q')) hprod]
        exact map_mul ω₀ ⟨sQ q, hsQ q⟩ ⟨sQ q', hsQ q'⟩ }
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_extension_of_commute
    (fun a b => Subtype.ext (hHcomm _ a.2 _ b.2)) Q χ₁
  have hψQ : ∀ (h : Hs) (s : D.cocycle.Extension) (hs : s ∈ S) (hsH : s ∈ Hs) (l : T) (hl : l ∈ L)
      (hlH : (l : D.cocycle.Extension) ∈ Hs) (he : (h : D.cocycle.Extension) = s * l),
      ψ h = ω₀ ⟨s, hs⟩ := by
    intro h s hs hsH l hl hlH he
    have hq : h ∈ Q := ⟨s, hs, hsH, l, hl, hlH, he⟩
    rw [show h = ((⟨h, hq⟩ : Q) : Hs) from rfl, hψ ⟨h, hq⟩]
    exact (hwd ⟨h, hq⟩ s hs l hl he).symm
  refine ⟨ψ, ?_, fun m => ?_, fun t h ht => ?_⟩
  · -- continuity
    have hψ1 : Tendsto (fun h : Hs => (ψ h : ℂ)) (𝓝 1) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨V, hV, hVW⟩ := exists_nhds_split_inv (hWmem ε hε)
      obtain ⟨L', hL'U, hL'inf, N₀', hN₀₁, hN₀₂⟩ :=
        kpAdelicTorus_small D hOpen c hπ (V ∩ N₀) (Filter.inter_mem hV hN₀)
      let ι : Hs → T := fun h => ⟨h, hHT h.2⟩
      have hι : Continuous ι := continuous_subtype_val.subtype_mk _
      have hι1 : V ∩ N₀' ∈ 𝓝 (ι 1) := Filter.inter_mem hV hN₀₁
      filter_upwards [hι.continuousAt.preimage_mem_nhds hι1] with h hh
      obtain ⟨hhV, hhN⟩ := hh
      obtain ⟨-, a, ha, l', hl', hy⟩ := hN₀₂ (ι h) hhN
      have hl'VN := hL'U hl'
      have hl'L : l' ∈ L := (hN₀' l' hl'VN.2).1 (hL'inf l' hl')
      have hyv : (h : D.cocycle.Extension) = a * l' := congrArg Subtype.val hy
      have hl'H : (l' : D.cocycle.Extension) ∈ Hs := by
        have : (l' : D.cocycle.Extension) = (a : D.cocycle.Extension)⁻¹ * h := by
          rw [hyv, inv_mul_cancel_left]
        rw [this]
        exact mul_mem (inv_mem (hc ha)) h.2
      have hψh := hψQ h a (hMS ha) (hc ha) l' hl'L hl'H hyv
      have haW : (⟨a, hST (hMS ha)⟩ : T) ∈ φ ⁻¹' {z : ℂ | ‖z - 1‖ < ε} := by
        have h1 := hVW (ι h) hhV l' hl'VN.1
        rwa [show ι h / l' = ⟨a, hST (hMS ha)⟩ from by
          rw [hy, mul_div_cancel_right]] at h1
      have h2 : ‖φ ⟨a, hST (hMS ha)⟩ - 1‖ < ε := haW
      rw [hφS a (hMS ha)] at h2
      rw [dist_eq_norm, hψh]
      exact h2
    apply continuous_of_continuousAt_one ψ
    rw [ContinuousAt, map_one, Units.isEmbedding_val₀.tendsto_nhds_iff]
    exact hψ1
  · exact (hψQ _ m (hMS m.2) (hc m.2) 1 (one_mem _) (one_mem _) (by simp)).trans (hω₀.1 m)
  · have htS : σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ S :=
      Subgroup.mem_sup_left ⟨t, rfl⟩
    have htH : σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ Hs := ht ▸ h.2
    exact (hψQ h _ htS htH 1 (one_mem _) (one_mem _) (by simp [ht])).trans (hω₀.2 t _ rfl)

end Star

section Family

/-- **Maximal commutative subgroups between two subgroups.** A commutative subgroup `B` of a
subgroup `T` lies in a subgroup of `T` that is maximal among the commutative subgroups of `T`
(Zorn's lemma). -/
theorem exists_maximal_commutative_between {G : Type*} [Group G] (T B : Subgroup G) (hBT : B ≤ T)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) :
    ∃ S : Subgroup G, B ≤ S ∧ S ≤ T ∧ (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) ∧
      ∀ S' : Subgroup G, S ≤ S' → S' ≤ T → (∀ x ∈ S', ∀ y ∈ S', x * y = y * x) → S' ≤ S := by
  let P : Set (Subgroup G) := {S | S ≤ T ∧ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x}
  obtain ⟨S, hBS, hS⟩ := zorn_le_nonempty₀ P (fun c hcP hc y hy => by
    refine ⟨sSup c, ⟨sSup_le fun S hS => (hcP hS).1, fun x hx y' hy' => ?_⟩,
      fun z hz => le_sSup hz⟩
    have hne : c.Nonempty := ⟨y, hy⟩
    obtain ⟨S₁, hS₁, hx₁⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hx
    obtain ⟨S₂, hS₂, hy₂⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hy'
    rcases hc.total hS₁ hS₂ with h | h
    · exact (hcP hS₂).2 _ (h hx₁) _ hy₂
    · exact (hcP hS₁).2 _ hx₁ _ (h hy₂)) B ⟨hBT, hB⟩
  exact ⟨S, hBS, hS.prop.1, hS.prop.2, fun S' hSS' hS'T hS' => hS.2 ⟨hS'T, hS'⟩ hSS'⟩

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

omit [NeZero n] in
/-- The lift of the integral diagonal group at a place is commutative: the lift of the level is a
homomorphic section. -/
theorem liftedLevel_inf_kpLocalTorusPreimage_commute (v : KTheory.NumberFieldPlace K) :
    ∀ x ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v,
      ∀ y ∈ D.liftedLevel v ⊓ kpLocalTorusPreimage D v, x * y = y * x := by
  rintro _ ⟨⟨a, rfl⟩, t, ht⟩ _ ⟨⟨b, rfl⟩, u, hu⟩
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  have ha : a.val = GroupScheme.GeneralLinear.diagonalMatrixUnits _ t := ht.symm
  have hb : b.val = GroupScheme.GeneralLinear.diagonalMatrixUnits _ u := hu.symm
  rw [ha, hb, ← map_mul, ← map_mul, mul_comm t u]

omit [NeZero n] in
/-- Every cover over the tame linear level has a family of local maximal commutative subgroups of
the torus preimages containing the lifted integral diagonal groups (`IsKPLocalMaximalAbelianFamily`).
-/
theorem exists_isKPLocalMaximalAbelianFamily :
    ∃ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H ∧
      ∀ v, D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v := by
  have h (v : KTheory.NumberFieldPlace K) := exists_maximal_commutative_between
    (kpLocalTorusPreimage D v) (D.liftedLevel v ⊓ kpLocalTorusPreimage D v) inf_le_right
    (liftedLevel_inf_kpLocalTorusPreimage_commute D v)
  choose H hBH hHT hHc hHm using h
  exact ⟨H, ⟨hHT, hHc, fun v H' hH' hH'T hH'c => hHm v H' hH' hH'T hH'c,
    Filter.Eventually.of_forall hBH⟩, hBH⟩

/-- If `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸`, it lies in the restricted product of every family of
local maximal commutative subgroups: each component of an element commutes with the whole local
torus preimage. -/
theorem kpPowerCenterPreimage_le_kpAdelicLocalProduct (c : ℤ)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H)
    (hcent : ∀ m ∈ kpPowerCenterPreimage D c, ∀ x ∈ kpAdelicTorusPreimage D, m * x = x * m) :
    kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H := by
  classical
  intro m hm
  obtain ⟨b, rfl⟩ := D.coverMap_surjective m
  refine ⟨b, fun w => ?_, rfl⟩
  have hmT := kpPowerCenterPreimage_le_kpAdelicTorusPreimage D c hm
  have hbT : b w ∈ kpLocalTorusPreimage D w := by
    have := (mem_kpAdelicTorusPreimage_iff D _).mp hmT w
    rwa [D.coverMap_right_apply] at this
  refine mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH hbT fun z hz => ?_
  have hzT : D.localEmbedding w z ∈ kpAdelicTorusPreimage D :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
      (localEmbedding_mem_kpAdelicLocalProduct D H w hz)
  have hcomm := hcent _ hm _ hzT
  have hC := D.coverMap_mul_inv_mulSingle_mem_localCommutant b w
  rw [D.coverMap_eq_mul_localEmbedding b w, mul_assoc, ← mul_assoc (D.localEmbedding w z),
    D.mem_localCommutant.mp hC z, mul_assoc] at hcomm
  have h2 := mul_left_cancel hcomm
  rw [← map_mul, ← map_mul] at h2
  exact (D.localEmbedding_injective w h2).symm

end Family

end Langlands.KazhdanPatterson
