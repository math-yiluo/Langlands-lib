import Langlands.GroupTheory.CocycleExtensionTransfer
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCommutator
import Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition
import Langlands.GroupTheory.CentralCocycle

/-!
# Central subgroups of the adelic torus cover of Kazhdan and Patterson

For the adelic cover of `GL_r(𝔸_K)` given by a restricted-product cocycle `D` over the tame levels,
this module studies the subgroups entering the global Stone–von Neumann comparison of Kazhdan and
Patterson (1984, §0.3 and pp. 107–109): the image `Z̃` of the coefficient group
(`kpCoefficientSubgroup`), which contains all commutators of the preimage `H̃_𝔸` of the diagonal
torus; the subgroup `H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c`, which is central in `H̃_𝔸` when the
commutators of diagonal lifts are given by the commutator pairing of a skew-symmetric pairing with
values of exponent `n`; and the subgroup `H*_k H̃_{n,𝔸} Z̃_𝔸 = kpRationalPowerCenterSubgroup D c σ`,
which is then the set of products `σ(t) m`. A quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` that is trivial
on its intersection with `σ(T(K))` extends to a character `ω₀` trivial on `σ(T(K))`
(`IsKPRationalExtension`). On their common domain, `ω₀` agrees with every quasicharacter `ω'` of
`H̃_{*,𝔸}` satisfying `IsKPStarCharacter`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory NumberField Langlands.Global Langlands.Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

section Radical

variable {U A : Type*} [CommGroup U] [CommGroup A] {r : ℕ}

/-- The image of a tuple in `torusScalarPowerSubgroup` under a coordinatewise homomorphism lies in
`torusScalarPowerSubgroup`. -/
theorem piMap_mem_torusScalarPowerSubgroup {V : Type*} [CommGroup V] (f : U →* V) (c : ℤ)
    (n : ℕ) {t : Fin r → U} (ht : t ∈ torusScalarPowerSubgroup c n r) :
    (fun i => f (t i)) ∈ torusScalarPowerSubgroup c n r := by
  obtain ⟨δ, ⟨a, ha⟩, hδ⟩ := ht
  refine ⟨f δ, ⟨f a, ?_⟩, fun i => ?_⟩
  · change f a ^ n = f δ ^ ((r : ℤ) - 1 + 2 * r * c)
    change a ^ n = δ ^ ((r : ℤ) - 1 + 2 * r * c) at ha
    rw [← map_pow, ha, map_zpow]
  · obtain ⟨b, hb⟩ := hδ i
    refine ⟨f b, ?_⟩
    change b ^ n = t i / δ at hb
    change f b ^ n = f (t i) / f δ
    rw [← map_pow, hb, map_div]

/-- Tuples of the form `(δ, …, δ) v^n` with `δ^{r - 1 + 2rc}` an `n`-th power lie in the radical of
the commutator pairing of a skew-symmetric pairing with values of exponent `n`. -/
theorem torusScalarPowerSubgroup_le_torusRadical (H : U →* U →* A)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1) :
    torusScalarPowerSubgroup c n r ≤ torusRadical (r := r) H c := by
  rintro t ⟨δ, ⟨a, ha⟩, hδ⟩
  choose b hb using hδ
  have ht : t = (fun _ => δ) * (b ^ n) := by
    funext i
    change t i = δ * b i ^ n
    have hbi := hb i
    change b i ^ n = t i / δ at hbi
    rw [hbi, mul_div_cancel]
  rw [ht]
  refine Subgroup.mul_mem _ ?_ ?_
  · apply (mem_torusRadical_iff H c _).mpr
    intro s
    rw [torusCommutatorPairing_const_left H hskew]
    change (H.flip (diagonalDeterminant s) δ) ^ ((r : ℤ) - 1 + 2 * r * c) = 1
    rw [← map_zpow]
    change a ^ n = δ ^ ((r : ℤ) - 1 + 2 * r * c) at ha
    rw [← ha, map_pow, hA]
  · apply (mem_torusRadical_iff H c _).mpr
    intro s
    rw [map_pow, MonoidHom.pow_apply, hA]

end Radical

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- The image `Z̃` of the coefficient group `A` in the adelic cover. -/
def kpCoefficientSubgroup : Subgroup D.cocycle.Extension :=
  NormalizedTwoCocycle.ExtensionTransfer.coefficientSubgroup D.cocycle

omit [NeZero n] in
theorem mem_kpCoefficientSubgroup_iff {z : D.cocycle.Extension} :
    z ∈ kpCoefficientSubgroup D ↔ ∃ a : A, inl D.cocycle a = z :=
  Iff.rfl

/-- `Z̃` lies in `H̃_{n,𝔸} Z̃_𝔸`. -/
theorem kpCoefficientSubgroup_le_kpPowerCenterPreimage :
    kpCoefficientSubgroup D ≤ kpPowerCenterPreimage D c := by
  rintro _ ⟨a, rfl⟩
  exact inl_mem_kpPowerCenterPreimage D c a

omit [NeZero n] in
/-- `Z̃` is finite when `A` is. -/
theorem kpCoefficientSubgroup_finite [Finite A] :
    (kpCoefficientSubgroup D : Set D.cocycle.Extension).Finite :=
  Set.finite_range _

omit [NeZero n] in
/-- `Z̃` is central. -/
theorem kpCoefficientSubgroup_central {z : D.cocycle.Extension}
    (hz : z ∈ kpCoefficientSubgroup D) (x : D.cocycle.Extension) : z * x = x * z := by
  obtain ⟨a, rfl⟩ := hz
  exact (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center D.cocycle a) x).symm

/-- The commutator of two elements of `H̃_𝔸` lies in `Z̃`, since diagonal matrices commute. -/
theorem commutatorElement_mem_kpCoefficientSubgroup {x y : D.cocycle.Extension}
    (hx : x ∈ kpAdelicTorusPreimage D) (hy : y ∈ kpAdelicTorusPreimage D) :
    ⁅x, y⁆ ∈ kpCoefficientSubgroup D := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨s, hs⟩ := hy
  have h : kpNumberFieldAdelicProjection D ⁅x, y⁆ = 1 := by
    rw [map_commutatorElement]
    change ⁅kpNumberFieldAdelicProjection D x, kpNumberFieldAdelicProjection D y⁆ = 1
    rw [← ht, ← hs, ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr
      (mul_comm t s), map_one]
  exact ⟨_, ((kpNumberFieldAdelicProjection_eq_one_iff D _).mp h).symm⟩

variable (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

include hσ in
/-- `σ(T(K))` lies in `H̃_𝔸`. -/
theorem rational_diagonal_mem_kpAdelicTorusPreimage (t : Fin r → Kˣ) :
    σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ kpAdelicTorusPreimage D :=
  kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D 0 σ hσ
    (Subgroup.mem_sup_left ⟨t, rfl⟩)

variable {D c}

include hσ in
/-- If `H̃_{n,𝔸} Z̃_𝔸` is central in `H̃_𝔸`, then `H*_k H̃_{n,𝔸} Z̃_𝔸` is the set of products
`σ(t) m` with `t ∈ T(K)` and `m ∈ H̃_{n,𝔸} Z̃_𝔸`. -/
theorem mem_kpRationalPowerCenterSubgroup_iff
    (hcent : ∀ m ∈ kpPowerCenterPreimage D c, ∀ x ∈ kpAdelicTorusPreimage D, m * x = x * m)
    {s : D.cocycle.Extension} :
    s ∈ kpRationalPowerCenterSubgroup D c σ ↔ ∃ (t : Fin r → Kˣ) (m : D.cocycle.Extension),
      m ∈ kpPowerCenterPreimage D c ∧ s = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m := by
  constructor
  · intro hs
    let W : Subgroup D.cocycle.Extension :=
      { carrier := {s | ∃ (t : Fin r → Kˣ) (m : D.cocycle.Extension),
          m ∈ kpPowerCenterPreimage D c ∧
            s = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m}
        one_mem' := ⟨1, 1, Subgroup.one_mem _, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨t, m, hm, rfl⟩ ⟨t', m', hm', rfl⟩
          refine ⟨t * t', m * m', Subgroup.mul_mem _ hm hm', ?_⟩
          have hc := hcent m hm _ (rational_diagonal_mem_kpAdelicTorusPreimage D σ hσ t')
          rw [map_mul, map_mul, mul_assoc (σ _) m, ← mul_assoc m, hc]
          simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨t, m, hm, rfl⟩
          refine ⟨t⁻¹, m⁻¹, Subgroup.inv_mem _ hm, ?_⟩
          have hc := hcent m⁻¹ (Subgroup.inv_mem _ hm) _
            (rational_diagonal_mem_kpAdelicTorusPreimage D σ hσ t⁻¹)
          rw [mul_inv_rev, ← hc, map_inv, map_inv] }
    have hle : kpRationalPowerCenterSubgroup D c σ ≤ W := by
      refine sup_le ?_ ?_
      · rintro _ ⟨t, rfl⟩
        exact ⟨t, 1, Subgroup.one_mem _, by simp⟩
      · intro m hm
        exact ⟨1, m, hm, by simp⟩
    exact hle hs
  · rintro ⟨t, m, hm, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨t, rfl⟩) (Subgroup.mem_sup_right hm)

end General

section PowerCenter

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- A commutator formula in terms of a skew Hilbert pairing of exponent dividing `n`
puts the power-center preimage in the center of the covered torus. -/
theorem kpPowerCenterPreimage_central
    (H : IdeleGroup K →* IdeleGroup K →* A)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hA : ∀ a : A, a ^ n = 1)
    (hcomm : ∀ {x y : D.cocycle.Extension} {t w : Fin r → IdeleGroup K},
      kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K r t →
      kpNumberFieldAdelicProjection D y = kpIdelicDiagonal K r w →
      (Commute x y ↔ torusCommutatorPairing H c t w = 1))
    {m : D.cocycle.Extension} (hm : m ∈ kpPowerCenterPreimage D c)
    {x : D.cocycle.Extension} (hx : x ∈ kpAdelicTorusPreimage D) : m * x = x * m := by
  obtain ⟨t, ht, hmt⟩ := hm
  obtain ⟨w, hxw⟩ := hx
  let e := IdeleGroup.equivAdeleRingUnits (K := K)
  have hlift (z : Fin r → Ideles K) :
      kpIdelicDiagonal K r (fun i => e.symm (z i)) =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) z := by
    change GroupScheme.GeneralLinear.diagonalMatrixUnits _ (fun i => e (e.symm (z i))) = _
    simp
  have ht' := piMap_mem_torusScalarPowerSubgroup e.symm.toMonoidHom c n ht
  have hrad := torusScalarPowerSubgroup_le_torusRadical H hskew c n hA ht'
  exact (hcomm ((hlift t).trans hmt).symm ((hlift w).trans hxw).symm).mpr
    ((mem_torusRadical_iff H c _).mp hrad _)

end PowerCenter

section Characters

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ}

local notation "P" => kpPowerCenterPreimage D c
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "δ" => σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)

/-- A genuine central quasicharacter extends to `H*_k H̃_{n,𝔸} Z̃_𝔸` by taking the
value on the power-center factor of a product. -/
theorem exists_kpRationalExtension
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (hcent : ∀ m ∈ P, ∀ x ∈ kpAdelicTorusPreimage D, m * x = x * m)
    (hω : IsKPEisensteinCharacter D c σ ε ω) :
    ∃ ω₀ : S →* ℂˣ, IsKPRationalExtension D c σ ω ω₀ := by
  have hex (s : S) : ∃ t : Fin r → Kˣ, ∃ m : P, (s : D.cocycle.Extension) = δ t * m := by
    obtain ⟨t, m, hm, he⟩ := (mem_kpRationalPowerCenterSubgroup_iff σ hσ hcent).mp s.2
    exact ⟨t, ⟨m, hm⟩, he⟩
  choose t m htm using hex
  have hvalue (s : S) (a : Fin r → Kˣ) (z : P)
      (hs : (s : D.cocycle.Extension) = δ a * z) : ω (m s) = ω z := by
    have he : δ (t s) * (m s : D.cocycle.Extension) = δ a * z := (htm s).symm.trans hs
    have hquot : ((m s * z⁻¹ : P) : D.cocycle.Extension) = δ ((t s)⁻¹ * a) := by
      rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        (m s : D.cocycle.Extension) * (z : D.cocycle.Extension)⁻¹ =
            (δ (t s))⁻¹ * (δ (t s) * m s) * (z : D.cocycle.Extension)⁻¹ := by
          rw [inv_mul_cancel_left]
        _ = (δ (t s))⁻¹ * δ a := by rw [he, ← mul_assoc, mul_inv_cancel_right]
    simpa only [map_mul, map_inv, mul_inv_eq_one] using hω.2.2 _ _ hquot
  let ω₀ : S →* ℂˣ :=
    { toFun := fun s => ω (m s)
      map_one' := by simpa using hvalue 1 1 1 (by simp)
      map_mul' := by
        intro s s'
        have hcomm := hcent (m s) (m s).2 _ (rational_diagonal_mem_kpAdelicTorusPreimage D σ hσ (t s'))
        change (m s : D.cocycle.Extension) * δ (t s') = δ (t s') * m s at hcomm
        rw [← map_mul ω]
        apply hvalue (s * s') (t s * t s') (m s * m s')
        rw [Subgroup.coe_mul, htm s, htm s', map_mul, Subgroup.coe_mul]
        rw [mul_assoc (δ _), ← mul_assoc (m s : D.cocycle.Extension), hcomm]
        simp only [mul_assoc] }
  refine ⟨ω₀, ?_, ?_⟩
  · intro z
    exact hvalue ⟨z, Subgroup.mem_sup_right z.2⟩ 1 z (by simp)
  · intro a s hs
    change ω (m s) = 1
    simpa using hvalue s a 1 (by simpa using hs)

variable {D c σ}

/-- The rational extension and the factorizable character agree on the intersection of
their domains. Both agree with `ω` on the power center and are trivial on the rational factor. -/
theorem kpRationalExtension_eq_kpStarCharacter
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (hcent : ∀ m ∈ P, ∀ x ∈ kpAdelicTorusPreimage D, m * x = x * m)
    {ω₀ : S →* ℂˣ} (hω₀ : IsKPRationalExtension D c σ ω ω₀)
    {H : Subgroup D.cocycle.Extension} {hc : P ≤ H}
    {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
    (x : D.cocycle.Extension) (hxS : x ∈ S) (hxH : x ∈ H) : ω₀ ⟨x, hxS⟩ = ω' ⟨x, hxH⟩ := by
  obtain ⟨t, m, hm, rfl⟩ := (mem_kpRationalPowerCenterSubgroup_iff σ hσ hcent).mp hxS
  have htS : δ t ∈ S := Subgroup.mem_sup_left ⟨t, rfl⟩
  have htH : δ t ∈ H := by
    simpa only [MonoidHom.comp_apply, mul_inv_cancel_right] using H.mul_mem hxH (H.inv_mem (hc hm))
  change ω₀ (⟨δ t, htS⟩ * ⟨m, Subgroup.mem_sup_right hm⟩) = ω' (⟨δ t, htH⟩ * ⟨m, hc hm⟩)
  rw [map_mul, map_mul, hω₀.2 t _ rfl, hω'.2.2 t _ rfl, hω₀.1 ⟨m, hm⟩, hω'.2.1 ⟨m, hm⟩]

/-- The factorizable character detects nonidentity elements in the coefficient subgroup
when the coefficient character is faithful. -/
theorem kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup
    (hε : Function.Injective ε) (hω : IsKPEisensteinCharacter D c σ ε ω)
    {H : Subgroup D.cocycle.Extension} {hc : P ≤ H}
    {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
    {z : D.cocycle.Extension} (hz : z ∈ kpCoefficientSubgroup D)
    (he : ω' ⟨z, hc (kpCoefficientSubgroup_le_kpPowerCenterPreimage D c hz)⟩ = 1) : z = 1 := by
  obtain ⟨a, rfl⟩ := hz
  have ha : ε a = 1 := (hω.2.1 a).symm.trans ((hω'.2.1 ⟨_, _⟩).symm.trans he)
  rw [show a = 1 from hε (ha.trans (map_one ε).symm), map_one]

end Characters

end Langlands.KazhdanPatterson
