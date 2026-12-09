import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationVector
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus

/-!
# Sums over the rational torus of separating sections

For a function `f` on the adelic cover and the lift `σ` of the rational points, this module
studies the sum `kpRationalTorusSum D c σ f g = ∑_t f(σ(t) g)` over the quotient of the rational
diagonal torus `T(K)` by `H*_{n,k} Z*_k = kpRationalPowerCenterTorus D c σ`, the sum by which
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 109) pass from
sections `f ∈ 𝓕_*(ω')` to elements of `𝓕₀(ω)`.

Let `H_s ⊇ H̃_{n,𝔸} Z̃_𝔸` be a subgroup of the preimage of the Borel subgroup, `ω'` a character
of `H_s` as in `IsKPStarCharacter`, and `f` a function with `f(m e) = ω'(m) δ_B^{1/2}(m) f(e)` for
`m ∈ H_s`. Then each term of the sum depends only on the class of `t`
(`kpRationalTorusSum_term_mk`). Assume moreover the separation property: there is a neighbourhood
`Y` of the identity such that `f(g) ≠ 0` and `f(σ(t) g y) ≠ 0` with `y ∈ Y` force `σ(t) ∈ H_s`.
Then near every point the sum is a constant multiple of a left translate `x ↦ f(σ(t₀) x)`
(`eventually_kpRationalTorusSum_eq`): the terms which do not vanish near the point come from one
coset of the rational elements of `H_s`, and on that coset they are all equal. The sum is Lean's
totalized `tsum`, which is `0` for a family that is not summable. If that coset meets infinitely
many classes, the constant `Nat.card C` is `0`. At a point where the common value of the terms
on the coset is nonzero the ordinary sum then diverges and the totalized sum is `0`; at a zero of
the common value the ordinary sum converges to `0`. In both cases the formula holds for the
totalized sum. Consequently, when
`f ∈ 𝓕_*(ω')` and `H̃_{n,𝔸} Z̃_𝔸` commutes with the image of the rational diagonal torus, the sum
lies in `𝓕₀(ω)` (`kpRationalTorusSum_mem_kpEisensteinSections`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField
open NormalizedTwoCocycle.Extension (projection inl)
open Filter _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Sum

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

local notation "G" => D.cocycle.Extension
local notation "π" => kpNumberFieldAdelicProjection D
local notation "dg" => GroupScheme.GeneralLinear.diagonalMatrixUnits K
local notation "Q" => (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ

/-- The sum `g ↦ ∑_t f(σ(t) g)` over the quotient of the rational diagonal torus by
`H*_{n,k} Z*_k`, evaluated at the representatives `Quotient.out t` of the classes. It is Lean's
totalized `tsum`: its value is `0` when the family of terms is not summable. -/
def kpRationalTorusSum (f : D.cocycle.Extension → ℂ) (g : D.cocycle.Extension) : ℂ :=
  ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
    f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)

variable {D c σ}
variable (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {Hs : Subgroup D.cocycle.Extension}
  (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D)) {ω' : Hs →* ℂˣ}
  {f : D.cocycle.Extension → ℂ}

include hσ in
/-- A function transforming under `H_s` by `ω' δ_B^{1/2}` is left invariant under the images
`σ(t) ∈ H_s` of rational diagonal matrices at which `ω'` is trivial. -/
theorem rational_mul_eq_of_mem
    (hlaw : ∀ (m : Hs) (e : D.cocycle.Extension),
      f (m * e) = (ω' m : ℂ) * (borelHalfModulus π ⟨m, hB m.2⟩ : ℂ) * f e)
    (hω' : ∀ (t : Fin r → Kˣ) (h : Hs), (h : D.cocycle.Extension) = σ (dg t) → ω' h = 1)
    {t : Fin r → Kˣ} (ht : σ (dg t) ∈ Hs) (e : D.cocycle.Extension) :
    f (σ (dg t) * e) = f e := by
  have h := hlaw ⟨_, ht⟩ e
  rw [hω' t ⟨_, ht⟩ rfl, borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)] at h
  simpa using h

include hσ in
/-- The terms of `kpRationalTorusSum` depend only on the classes in the quotient: at the class of
`a`, the term is `f(σ(a) e)`. -/
theorem kpRationalTorusSum_term_mk (hc : kpPowerCenterPreimage D c ≤ Hs)
    (hlaw : ∀ (m : Hs) (e : D.cocycle.Extension),
      f (m * e) = (ω' m : ℂ) * (borelHalfModulus π ⟨m, hB m.2⟩ : ℂ) * f e)
    (hω' : ∀ (t : Fin r → Kˣ) (h : Hs), (h : D.cocycle.Extension) = σ (dg t) → ω' h = 1)
    (a : Fin r → Kˣ) (e : D.cocycle.Extension) :
    f (σ (dg (Quotient.out (QuotientGroup.mk a : Q))) * e) = f (σ (dg a) * e) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (kpRationalPowerCenterTorus D c σ) a
  have hsH : σ (dg (s : Fin r → Kˣ)) ∈ Hs := hc s.2
  rw [hs, mul_comm, map_mul, map_mul, mul_assoc]
  exact rational_mul_eq_of_mem hσ hB hlaw hω' hsH _

include hσ in
/-- Near every point, the sum over the rational torus is a constant multiple of a left translate
of `f`, under the separation property of `f`. The constant is `Nat.card C` for the set `C` of
classes in one coset of the rational elements of `H_s`. If `C` is infinite, then `Nat.card C = 0`;
the terms at the classes of `C` are then a constant family over an infinite set, not summable
unless the constant is `0`, so the totalized `tsum` is `0` as well. -/
theorem eventually_kpRationalTorusSum_eq [TopologicalSpace D.cocycle.Extension]
    [IsTopologicalGroup D.cocycle.Extension]
    (hlaw : ∀ (m : Hs) (e : D.cocycle.Extension),
      f (m * e) = (ω' m : ℂ) * (borelHalfModulus π ⟨m, hB m.2⟩ : ℂ) * f e)
    (hω' : ∀ (t : Fin r → Kˣ) (h : Hs), (h : D.cocycle.Extension) = σ (dg t) → ω' h = 1)
    (hsep : ∃ Y ∈ 𝓝 (1 : D.cocycle.Extension), ∀ (t : Fin r → Kˣ) (g y : D.cocycle.Extension),
      y ∈ Y → f g ≠ 0 → f (σ (dg t) * g * y) ≠ 0 → σ (dg t) ∈ Hs)
    (g₀ : D.cocycle.Extension) :
    ∃ t₀ : Fin r → Kˣ, ∃ N : ℂ, ∀ᶠ x in 𝓝 g₀,
      kpRationalTorusSum D c σ f x = N * f (σ (dg t₀) * x) := by
  classical
  obtain ⟨Y, hY, hsep⟩ := hsep
  obtain ⟨V, hV, hVY⟩ := exists_nhds_one_split hY
  have hW : V ∩ V⁻¹ ∈ 𝓝 (1 : D.cocycle.Extension) := inter_mem hV (inv_mem_nhds_one _ hV)
  have hU : {x : D.cocycle.Extension | g₀⁻¹ * x ∈ V ∩ V⁻¹} ∈ 𝓝 g₀ := by
    have hcont : ContinuousAt (fun x : D.cocycle.Extension => g₀⁻¹ * x) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    exact hcont.preimage_mem_nhds (by rw [inv_mul_cancel]; exact hW)
  by_cases hex : ∃ x₁, g₀⁻¹ * x₁ ∈ V ∩ V⁻¹ ∧ ∃ t₁ : Fin r → Kˣ, f (σ (dg t₁) * x₁) ≠ 0
  · obtain ⟨x₁, hx₁, t₁, ht₁⟩ := hex
    let C : Set Q := {q | σ (dg (Quotient.out q * t₁⁻¹)) ∈ Hs}
    refine ⟨t₁, (Nat.card C : ℂ), ?_⟩
    filter_upwards [hU] with x hx
    have hterm : ∀ q : Q, f (σ (dg (Quotient.out q)) * x) =
        C.indicator (fun _ => f (σ (dg t₁) * x)) q := by
      intro q
      have hsplit : σ (dg (Quotient.out q)) * x =
          σ (dg (Quotient.out q * t₁⁻¹)) * (σ (dg t₁) * x) := by
        rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
      by_cases hq : q ∈ C
      · rw [Set.indicator_of_mem hq, hsplit]
        exact rational_mul_eq_of_mem hσ hB hlaw hω' hq _
      · rw [Set.indicator_of_notMem hq]
        by_contra hne
        apply hq
        refine hsep (Quotient.out q * t₁⁻¹) (σ (dg t₁) * x₁) (x₁⁻¹ * x) ?_ ht₁ ?_
        · have h := hVY _ (Set.mem_inv.mp hx₁.2) _ hx.1
          rwa [show (g₀⁻¹ * x₁)⁻¹ * (g₀⁻¹ * x) = x₁⁻¹ * x by group] at h
        · rwa [show σ (dg (Quotient.out q * t₁⁻¹)) * (σ (dg t₁) * x₁) * (x₁⁻¹ * x) =
            σ (dg (Quotient.out q)) * x by rw [hsplit]; group]
    simp only [kpRationalTorusSum, hterm]
    rw [← tsum_subtype, tsum_const, nsmul_eq_mul]
  · push Not at hex
    refine ⟨1, 0, ?_⟩
    filter_upwards [hU] with x hx
    simp only [kpRationalTorusSum, hex x hx, tsum_zero, zero_mul]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)

include hσ in
/-- The sum over the rational torus of a section `f ∈ 𝓕_*(ω')` with the separation property lies
in `𝓕₀(ω)`, when `H̃_{n,𝔸} Z̃_𝔸` commutes with the images of the rational diagonal matrices. -/
theorem kpRationalTorusSum_mem_kpEisensteinSections (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (hc : kpPowerCenterPreimage D c ≤ Hs) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    (hcent : ∀ m ∈ kpPowerCenterPreimage D c, ∀ t : Fin r → Kˣ, m * σ (dg t) = σ (dg t) * m)
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions π (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Hs hB ω'))
    (hsep : letI := D.adelicTopology;
      ∃ Y ∈ 𝓝 (1 : D.cocycle.Extension), ∀ (t : Fin r → Kˣ) (g y : D.cocycle.Extension),
        y ∈ Y → f g ≠ 0 → f (σ (dg t) * g * y) ≠ 0 → σ (dg t) ∈ Hs) :
    kpRationalTorusSum D c σ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hfc, hfs, hfl, hlaw, hunip⟩ := hf
  have hloc := eventually_kpRationalTorusSum_eq (c := c) hσ hB hlaw hω'.2.2 hsep
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity
    refine continuous_iff_continuousAt.mpr fun g₀ => ?_
    obtain ⟨t₀, N, hN⟩ := hloc g₀
    have hcont : Continuous fun x : D.cocycle.Extension => N * f (σ (dg t₀) * x) :=
      continuous_const.mul (hfc.comp (continuous_const.mul continuous_id))
    exact hcont.continuousAt.congr (hN.mono fun x hx => hx.symm)
  · -- smoothness in the archimedean directions
    intro e
    obtain ⟨t₀, N, hN⟩ := hloc e
    obtain ⟨h, hh⟩ := hfs (σ (dg t₀) * e)
    refine ⟨N • h, ?_⟩
    have hte : Tendsto (fun y : D.cocycle.Extension => e * y) (𝓝 1) (𝓝 e) := by
      have h : Tendsto (fun y : D.cocycle.Extension => e * y) (𝓝 1) (𝓝 (e * 1)) :=
        tendsto_const_nhds.mul tendsto_id
      rwa [mul_one] at h
    have hN' : ∀ᶠ y in 𝓝 (1 : D.cocycle.Extension),
        kpRationalTorusSum D c σ f (e * y) = N * f (σ (dg t₀) * e * y) := by
      filter_upwards [hte.eventually hN] with y hy
      rw [hy, mul_assoc]
    unfold IsArchimedeanSlice
    filter_upwards [hN', hh] with y hy1 hy2 x hx
    rw [hy1, hy2 x hx]
    rfl
  · -- finite level
    unfold HasFiniteLevel at hfl ⊢
    filter_upwards [hfl] with y hy h1 e
    exact tsum_congr fun q => by rw [← mul_assoc, hy h1]
  · -- the law under `H̃_{n,𝔸} Z̃_𝔸`
    intro m e
    unfold kpRationalTorusSum
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [← mul_assoc, ← hcent m m.2, mul_assoc, hlaw ⟨m, hc m.2⟩, hω'.2.1 m]
  · -- invariance under the lifts of the unipotent radicals
    intro a b hab x e
    unfold kpRationalTorusSum
    refine tsum_congr fun q => ?_
    obtain ⟨t, ht⟩ := rational_mem_kpAdelicTorusPreimage D σ hσ (Quotient.out q)
    have hconj := UnipotentLiftFamily.mul_lift_mul_inv
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      (fun z hz y => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz]
        exact (Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center z.left) y).symm)
      (Nat.pos_of_ne_zero (NeZero.ne n))
      (fun z hz => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz, ← map_pow, hA, map_one])
      hab ht.symm x
    rw [show σ (dg (Quotient.out q)) *
        ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift hab x * e) =
        σ (dg (Quotient.out q)) * (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift hab x *
          (σ (dg (Quotient.out q)))⁻¹ * (σ (dg (Quotient.out q)) * e) by group,
      hconj, hunip]
  · -- invariance under the rational diagonal torus
    intro s e
    unfold kpRationalTorusSum
    have hF : ∀ a : Fin r → Kˣ,
        f (σ (dg (Quotient.out (QuotientGroup.mk a : Q))) * e) = f (σ (dg a) * e) :=
      fun a => kpRationalTorusSum_term_mk hσ hB hc hlaw hω'.2.2 a e
    have hq : ∀ q : Q, (Equiv.mulRight (QuotientGroup.mk s : Q)) q =
        QuotientGroup.mk (Quotient.out q * s) := fun q => by
      rw [Equiv.coe_mulRight, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    calc _ = ∑' q : Q,
          f (σ (dg (Quotient.out ((Equiv.mulRight (QuotientGroup.mk s : Q)) q))) * e) :=
          tsum_congr fun q => by rw [hq, hF, map_mul, map_mul, mul_assoc]
      _ = _ := (Equiv.mulRight (QuotientGroup.mk s : Q)).tsum_eq
          (fun q : Q => f (σ (dg (Quotient.out q)) * e))

end Sum

section LocalSeparation

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- **Separation by the spherical vector.** At a tame place, if `H ⊆ H̃_v` contains every element
of `H̃_v` in the lifted level, the spherical vector for `H` does not vanish at both `x` and
`τ x y` with `τ ∈ H̃_v` and `y` in the lifted level unless `τ ∈ H`. -/
theorem kpLocalSphericalVector_separation {v : V} (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)
    {H : Subgroup (E v)} (hHQ : H ≤ kpLocalTorusPreimage D v)
    (hLH : ∀ z ∈ kpLocalTorusPreimage D v, z ∈ L v → z ∈ H) (χ : H →* ℂˣ) {τ x y : E v}
    (hτ : τ ∈ kpLocalTorusPreimage D v) (hy : y ∈ L v)
    (hx : kpLocalSphericalVector D hA v H χ x ≠ 0)
    (hτx : kpLocalSphericalVector D hA v H χ (τ * x * y) ≠ 0) : τ ∈ H := by
  have hsupp : ∀ g, kpLocalSphericalVector D hA v H χ g ≠ 0 →
      ∃ (m : H) (u : kpLocalLiftedUnipotent D hA v) (k : L v), g = (m : E v) * u * k :=
    fun g hg => by
      by_contra h
      exact hg (kpLocalSphericalVector_eq_zero D hA v χ g h)
  obtain ⟨m₁, u₁, k₁, rfl⟩ := hsupp x hx
  obtain ⟨m₂, u₂, k₂, h₂⟩ := hsupp _ hτx
  have hτ' : τ = (m₂ : E v) * u₂ * k₂ * y⁻¹ * (k₁ : E v)⁻¹ * (u₁ : E v)⁻¹ * (m₁ : E v)⁻¹ := by
    rw [← h₂]
    group
  have hsQ : (m₂ : E v)⁻¹ * τ * m₁ ∈ kpLocalTorusPreimage D v :=
    mul_mem (mul_mem (inv_mem (hHQ m₂.2)) hτ) (hHQ m₁.2)
  have hu : ((m₂ : E v)⁻¹ * τ * m₁)⁻¹ * (u₂ : E v)⁻¹ * ((m₂ : E v)⁻¹ * τ * m₁) * u₁ ∈
      kpLocalLiftedUnipotent D hA v := by
    refine mul_mem ?_ u₁.2
    simpa using conj_mem_kpLocalLiftedUnipotent D hA v (inv_mem hsQ) (inv_mem u₂.2)
  have hL : ((m₂ : E v)⁻¹ * τ * m₁) * (((m₂ : E v)⁻¹ * τ * m₁)⁻¹ * (u₂ : E v)⁻¹ *
      ((m₂ : E v)⁻¹ * τ * m₁) * u₁) ∈ L v := by
    have he : ((m₂ : E v)⁻¹ * τ * m₁) * (((m₂ : E v)⁻¹ * τ * m₁)⁻¹ * (u₂ : E v)⁻¹ *
        ((m₂ : E v)⁻¹ * τ * m₁) * u₁) = (k₂ : E v) * y⁻¹ * (k₁ : E v)⁻¹ := by
      rw [hτ']
      group
    rw [he]
    exact mul_mem (mul_mem k₂.2 (inv_mem hy)) (inv_mem k₁.2)
  have hs := hLH _ hsQ (kpLocalTorus_mem_liftedLevel_of_mul D hA v hv hsQ hu hL)
  have hτs : τ = (m₂ : E v) * ((m₂ : E v)⁻¹ * τ * m₁) * (m₁ : E v)⁻¹ := by group
  rw [hτs]
  exact mul_mem (mul_mem m₂.2 hs) (inv_mem m₁.2)

/-- **Separation by a cell factor.** Let `K₀` be a set whose elements of the form `s u`, with
`s ∈ H̃_v` and `u` in the canonical lift of the upper unitriangular group, have `s ∈ H`, and let
`Y` be a set with `l₁ w⁻¹ y w l₂⁻¹ ∈ K₀` whenever `φ(l₁) ≠ 0`, `φ(l₂) ≠ 0` and `y ∈ Y`. Then the
cell factor `g ↦ Φ(e⁻¹ g w)` does not vanish at both `x` and `τ x y` with `τ ∈ H̃_v` and `y ∈ Y`
unless `τ ∈ H`. -/
theorem kpLocalCellFactor_separation {v : V} {H : Subgroup (E v)}
    (hH : IsKPLocalMaximalAbelian D v H) {w e : E v}
    (hw : ∀ u ∈ upperUnipotent r (KTheory.placeCompletion K v),
      (projection (D.localCocycle v) w)⁻¹ * u * projection (D.localCocycle v) w ∈
        lowerUnipotent r (KTheory.placeCompletion K v))
    (he : e ∈ kpLocalTorusPreimage D v) {μ : H →* ℂˣ} {φ : E v → ℂ} {Y K₀ : Set (E v)}
    (hK₀ : ∀ k ∈ K₀, ∀ s ∈ kpLocalTorusPreimage D v, ∀ u ∈ kpLocalLiftedUnipotent D hA v,
      k = s * u → s ∈ H)
    (hY : ∀ l₁ l₂ y : E v, φ l₁ ≠ 0 → φ l₂ ≠ 0 → y ∈ Y → l₁ * (w⁻¹ * y * w) * l₂⁻¹ ∈ K₀)
    {τ x y : E v} (hτ : τ ∈ kpLocalTorusPreimage D v) (hy : y ∈ Y)
    (hx : kpLocalCellFactor D v hA H w e μ φ x ≠ 0)
    (hτx : kpLocalCellFactor D v hA H w e μ φ (τ * x * y) ≠ 0) : τ ∈ H := by
  have hc := isKPCellData_kpLocal (hA := hA) hH hw
  obtain ⟨h₁, u₁, l₁, hx₁, hφ₁⟩ := exists_of_kpCellVector_ne_zero μ φ hc hx
  obtain ⟨h₂, u₂, l₂, hx₂, hφ₂⟩ := exists_of_kpCellVector_ne_zero μ φ hc hτx
  have hτQ : e⁻¹ * τ * e ∈ kpLocalTorusPreimage D v := mul_mem (mul_mem (inv_mem he) hτ) he
  have hsQ : (h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁ ∈ kpLocalTorusPreimage D v :=
    mul_mem (mul_mem (inv_mem (hH.le_torus h₂.2)) hτQ) (hH.le_torus h₁.2)
  have hl₁ : (l₁ : E v) = (u₁ : E v)⁻¹ * (h₁ : E v)⁻¹ * (e⁻¹ * x * w) := by
    rw [hx₁]
    group
  have hl₂ : (l₂ : E v) = (u₂ : E v)⁻¹ * (h₂ : E v)⁻¹ * (e⁻¹ * (τ * x * y) * w) := by
    rw [hx₂]
    group
  have hk : (l₁ : E v) * (w⁻¹ * y * w) * (l₂ : E v)⁻¹ =
      ((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁)⁻¹ *
        (((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁) * (u₁ : E v)⁻¹ *
          ((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁)⁻¹ * u₂) := by
    rw [hl₁, hl₂]
    group
  have hu : ((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁) * (u₁ : E v)⁻¹ *
      ((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁)⁻¹ * u₂ ∈ kpLocalLiftedUnipotent D hA v :=
    mul_mem (conj_mem_kpLocalLiftedUnipotent D hA v hsQ (inv_mem u₁.2)) u₂.2
  have hs' := hK₀ _ (hY l₁ l₂ y hφ₁ hφ₂ hy) _ (inv_mem hsQ) _ hu hk
  have hs : (h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁ ∈ H := by simpa using H.inv_mem hs'
  have hτH : e⁻¹ * τ * e ∈ H := by
    have h := mul_mem (mul_mem h₂.2 hs) (inv_mem h₁.2)
    rwa [show (h₂ : E v) * ((h₂ : E v)⁻¹ * (e⁻¹ * τ * e) * h₁) * (h₁ : E v)⁻¹ = e⁻¹ * τ * e by
      group] at h
  have h := hH.conj_mem he hτH
  rwa [show e * (e⁻¹ * τ * e) * e⁻¹ = τ by group] at h

end LocalSeparation

section GlobalSeparation

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- **Separation by a restricted tensor product.** If at every place `v` the local factor `F v`
does not vanish at both `x` and `τ x y`, with `τ ∈ H̃_v` and `y` in an open neighbourhood `Y v` of
the identity, unless `τ ∈ H v`, and `Y v` contains the lifted level at almost all places, then
there is a neighbourhood `W` of the identity of the adelic cover such that the restricted tensor
product does not vanish at both `g` and `τ g y`, with `τ ∈ H̃_𝔸` and `y ∈ W`, unless `τ ∈ H̃_*`. -/
theorem exists_nhds_separation_restrictedTensor
    (hOpen : ∀ᶠ v in cofinite, IsOpen (L v : Set (E v))) {χ : A →* ℂˣ} {F : ∀ v, E v → ℂ}
    (hF : D.IsGenuineLocalFactors χ F) {H : ∀ v, Subgroup (E v)} (Y : ∀ v, Set (E v))
    (hYo : ∀ v, IsOpen (Y v)) (hY1 : ∀ v, (1 : E v) ∈ Y v)
    (hYL : ∀ᶠ v in cofinite, (L v : Set (E v)) ⊆ Y v)
    (hloc : ∀ v (τ x y : E v), τ ∈ kpLocalTorusPreimage D v → y ∈ Y v → F v x ≠ 0 →
      F v (τ * x * y) ≠ 0 → τ ∈ H v) :
    letI := D.adelicTopology
    ∃ W ∈ 𝓝 (1 : D.cocycle.Extension), ∀ τ g y : D.cocycle.Extension,
      τ ∈ kpAdelicTorusPreimage D → y ∈ W → D.restrictedTensor F g ≠ 0 →
        D.restrictedTensor F (τ * g * y) ≠ 0 → τ ∈ kpAdelicLocalProduct D H := by
  let := D.adelicTopology
  let W : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox Y
  have hW : IsOpen W := RestrictedProduct.isOpen_coordinateBox Y hYo hYL
  have hW' : IsOpen (D.coverMap '' W) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hW
  refine ⟨D.coverMap '' W, hW'.mem_nhds ⟨1, fun v => hY1 v, map_one _⟩, ?_⟩
  rintro τ g _ hτ ⟨b, hb, rfl⟩ hg hτg
  obtain ⟨x, rfl⟩ := D.coverMap_surjective τ
  obtain ⟨a, rfl⟩ := D.coverMap_surjective g
  rw [← map_mul, ← map_mul, hF.restrictedTensor_coverMap] at hτg
  rw [hF.restrictedTensor_coverMap] at hg
  have hne : ∀ z : D.RestrictedLocalCovers, ∏ᶠ v, F v (z v) ≠ 0 → ∀ v, F v (z v) ≠ 0 :=
    fun z hz v h0 => hz (finprod_eq_zero _ v h0 (hF.hasFiniteMulSupport z))
  refine ⟨x, fun v => hloc v (x v) (a v) (b v) ?_ (hb v) (hne a hg v) (hne _ hτg v), rfl⟩
  rw [mem_kpLocalTorusPreimage_iff]
  have h := (mem_kpAdelicTorusPreimage_iff D _).mp hτ v
  rwa [RestrictedProductCocycleData.coverMap_right_apply] at h

end GlobalSeparation

section VectorSeparation

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- **Separation by the separating vector.** Let the places outside `S` be tame, with open lifted
levels, `λ_v` trivial on `L_v ∩ H v` and every element of `H̃_v` in `L_v` lying in `H v`. Let at
each place `v ∈ S` an open neighbourhood `Y_v` of the identity be given such that, whenever
`φ_v(l₁) ≠ 0`, `φ_v(l₂) ≠ 0` and `y ∈ Y_v`, every factorization `l₁ w_v⁻¹ y w_v l₂⁻¹ = s u` with
`s ∈ H̃_v` and `u` in the lift of the upper unitriangular group has `s ∈ H v`. Then there is a
neighbourhood `W` of the identity of the adelic cover such that the restricted tensor product of
the factors `kpSeparationFactor` does not vanish at both `g` and `τ g y`, with `τ ∈ H̃_𝔸` and
`y ∈ W`, unless `τ ∈ H̃_*`. -/
theorem exists_nhds_separation_restrictedTensor_kpSeparationFactor
    (hOpen : ∀ᶠ v in cofinite, IsOpen (L v : Set (E v)))
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLo : ∀ v ∉ S, IsOpen (L v : Set (E v)))
    (hlam : ∀ v ∉ S, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1)
    (hLH : ∀ v ∉ S, ∀ z ∈ kpLocalTorusPreimage D v, z ∈ L v → z ∈ H v)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {ε : A →* ℂˣ}
    (hω : ∀ (a : A) (h : kpAdelicLocalProduct D H), (h : D.cocycle.Extension) = inl D.cocycle a →
      ω' h = ε a)
    (hsepS : ∀ v ∈ S, ∃ Y : Set (E v), IsOpen Y ∧ (1 : E v) ∈ Y ∧
      ∀ l₁ l₂ y : E v, φ v l₁ ≠ 0 → φ v l₂ ≠ 0 → y ∈ Y →
        ∀ s ∈ kpLocalTorusPreimage D v, ∀ u ∈ kpLocalLiftedUnipotent D hA v,
          l₁ * ((wt v)⁻¹ * y * wt v) * l₂⁻¹ = s * u → s ∈ H v) :
    letI := D.adelicTopology
    ∃ W ∈ 𝓝 (1 : D.cocycle.Extension), ∀ τ g y : D.cocycle.Extension,
      τ ∈ kpAdelicTorusPreimage D → y ∈ W →
        D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ) g ≠ 0 →
        D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ) (τ * g * y) ≠ 0 →
          τ ∈ kpAdelicLocalProduct D H := by
  classical
  choose! Ys hYso hYs1 hYs using hsepS
  have hF := isGenuineLocalFactors_kpSeparationFactor (hA := hA) (hH := hH) (e := e) (φ := φ) hS
    hlam hw hω
  refine exists_nhds_separation_restrictedTensor hOpen hF
    (fun v => if v ∈ S then Ys v else (L v : Set (E v))) (fun v => ?_) (fun v => ?_) ?_ ?_
  · by_cases hv : v ∈ S
    · simpa [hv] using hYso v hv
    · simpa [hv] using hLo v hv
  · by_cases hv : v ∈ S
    · simpa [hv] using hYs1 v hv
    · simp [hv]
  · filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    simp [show v ∉ S from hv]
  · intro v τ x y hτ hy hx hτx
    by_cases hv : v ∈ S
    · simp only [hv, ite_true] at hy
      rw [kpSeparationFactor_of_mem hv] at hx hτx
      exact kpLocalCellFactor_separation
        (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH) (hw v hv) (e v).2
        (K₀ := {k | ∀ s ∈ kpLocalTorusPreimage D v, ∀ u ∈ kpLocalLiftedUnipotent D hA v,
          k = s * u → s ∈ H v}) (fun k hk => hk)
        (fun l₁ l₂ y h₁ h₂ hy => hYs v hv l₁ l₂ y h₁ h₂ hy) hτ hy hx hτx
    · simp only [hv, ite_false] at hy
      rw [kpSeparationFactor_of_not_mem hv] at hx hτx
      exact kpLocalSphericalVector_separation (hS v hv) (hH.1 v) (hLH v hv) _ hτ hy hx hτx

end VectorSeparation

section SeparationData

/-- **Separation data from a cell level.** If `K'` is an open subgroup with a factorization
`K' ⊆ (H ∩ K') N (N' ∩ K')`, then with `Y = w K' w⁻¹`, every factorization
`l₁ w⁻¹ y w l₂⁻¹ = s u` with `l₁, l₂ ∈ K'`, `y ∈ Y`, `s` over the diagonal torus and `u ∈ N` has
`s ∈ H`, by the uniqueness of the decomposition in cell coordinates. -/
theorem exists_separation_indicator_of_isKPCellFactorization {E : Type*} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] {r : ℕ} {R : Type*} [CommRing R]
    {q : E →* Langlands.GeneralLinear r R} {H N N' K' : Subgroup E}
    (hc : IsKPCellData q H N N') (hK : IsKPCellFactorization H N N' K')
    (hK'o : IsOpen (K' : Set E)) (w : E) :
    ∃ Y : Set E, IsOpen Y ∧ (1 : E) ∈ Y ∧
      ∀ l₁ l₂ y : E, (K' : Set E).indicator 1 l₁ ≠ (0 : ℂ) →
        (K' : Set E).indicator 1 l₂ ≠ (0 : ℂ) → y ∈ Y →
        ∀ s, q s ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range → ∀ u ∈ N,
          l₁ * (w⁻¹ * y * w) * l₂⁻¹ = s * u → s ∈ H := by
  refine ⟨(fun x => w * x * w⁻¹) '' K',
    ((isOpenMap_mul_right w⁻¹).comp (isOpenMap_mul_left w)) _ hK'o, ⟨1, K'.one_mem, by simp⟩, ?_⟩
  rintro l₁ l₂ _ h₁ h₂ ⟨x, hx, rfl⟩ s hs u hu he
  have hmem : ∀ l : E, (K' : Set E).indicator 1 l ≠ (0 : ℂ) → l ∈ K' := fun l hl => by
    by_contra h
    exact hl (Set.indicator_of_notMem h _)
  have hk : l₁ * (w⁻¹ * (w * x * w⁻¹) * w) * l₂⁻¹ ∈ K' := by
    rw [show w⁻¹ * (w * x * w⁻¹) * w = x by group]
    exact mul_mem (mul_mem (hmem l₁ h₁) hx) (inv_mem (hmem l₂ h₂))
  obtain ⟨h, -, u', l, -, hk'⟩ := hK _ hk
  have he' : s * u * 1 = h * u' * l := by rw [mul_one, ← he, hk']
  obtain ⟨h1, -, -⟩ := hc.eq_of_mul_eq_of_torus hs (hc.torus h h.2) hu u'.2 (one_mem N') l.2 he'
  rw [h1]
  exact h.2

/-- Near the identity, the diagonal entries of `X Y Z⁻¹` are close to `1`: for `ε > 0` there are
neighbourhoods `W₁`, `W₂` of the identity matrix with `‖(X Y Z⁻¹)_{ii} - 1‖ < ε` for `X, Z ∈ W₁`
and `Y ∈ W₂`. -/
theorem exists_nhds_diag_mul_inv_sub_one_lt {𝕜 : Type*} [NormedField 𝕜] (r : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ W₁ ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) 𝕜), ∃ W₂ ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) 𝕜),
      ∀ X ∈ W₁, ∀ Y ∈ W₂, ∀ Z ∈ W₁, ∀ i, ‖(X * Y * Z⁻¹) i i - 1‖ < ε := by
  have hT : {M : Matrix (Fin r) (Fin r) 𝕜 | ∀ i, ‖M i i - 1‖ < ε} ∈ 𝓝 1 := by
    refine IsOpen.mem_nhds ?_ (fun i => by simpa using hε)
    have : {M : Matrix (Fin r) (Fin r) 𝕜 | ∀ i, ‖M i i - 1‖ < ε} =
        ⋂ i, {M : Matrix (Fin r) (Fin r) 𝕜 | ‖M i i - 1‖ < ε} := by
      ext M
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_id.matrix_elem i i).sub continuous_const).norm continuous_const
  have hinv : ContinuousAt (fun Z : Matrix (Fin r) (Fin r) 𝕜 => Z⁻¹) 1 := by
    refine continuousAt_matrix_inv _ ?_
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hinv' : ContinuousAt (fun p : Matrix (Fin r) (Fin r) 𝕜 × Matrix (Fin r) (Fin r) 𝕜 ×
      Matrix (Fin r) (Fin r) 𝕜 => p.2.2⁻¹) (1, 1, 1) :=
    ContinuousAt.comp_of_eq hinv (continuous_snd.comp continuous_snd).continuousAt rfl
  have hf : ContinuousAt (fun p : Matrix (Fin r) (Fin r) 𝕜 × Matrix (Fin r) (Fin r) 𝕜 ×
      Matrix (Fin r) (Fin r) 𝕜 => p.1 * p.2.1 * p.2.2⁻¹) (1, 1, 1) :=
    (continuousAt_fst.mul (continuous_fst.comp continuous_snd).continuousAt).mul hinv'
  have h : (fun p : Matrix (Fin r) (Fin r) 𝕜 × Matrix (Fin r) (Fin r) 𝕜 ×
      Matrix (Fin r) (Fin r) 𝕜 => p.1 * p.2.1 * p.2.2⁻¹) ⁻¹'
        {M : Matrix (Fin r) (Fin r) 𝕜 | ∀ i, ‖M i i - 1‖ < ε} ∈
      𝓝 ((1 : Matrix (Fin r) (Fin r) 𝕜), ((1 : Matrix (Fin r) (Fin r) 𝕜),
        (1 : Matrix (Fin r) (Fin r) 𝕜))) := by
    refine hf.preimage_mem_nhds ?_
    have h1 : (1 : Matrix (Fin r) (Fin r) 𝕜) * 1 * 1⁻¹ = 1 := by rw [mul_one, inv_one, mul_one]
    rw [h1]
    exact hT
  rw [nhds_prod_eq, nhds_prod_eq] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hQQ⟩ := Filter.mem_prod_iff.mp hQ
  refine ⟨P ∩ Q₂, Filter.inter_mem hP hQ₂, Q₁, hQ₁, fun X hX Y hY Z hZ => ?_⟩
  have hm := hPQ (Set.mk_mem_prod hX.1 (hQQ (Set.mk_mem_prod hY hZ.2)))
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hm
  exact hm

/-- **Separation data near the identity.** Let `q : E → GL_r(𝕜)` be continuous, `N` lie over the
upper unitriangular group, and every `s` over the diagonal torus whose diagonal entries are within
`ε` of `1` lie in `H`. Then there are a neighbourhood `W` of the identity matrix and an open
neighbourhood `Y` of the identity of `E` such that every factorization `l₁ w⁻¹ y w l₂⁻¹ = s u`
with `q(l₁), q(l₂) ∈ W`, `y ∈ Y`, `s` over the diagonal torus and `u ∈ N` has `s ∈ H`: the
diagonal entries of `q(s)` are those of `q(s) q(u) = q(l₁) q(w⁻¹ y w) q(l₂)⁻¹`. -/
theorem exists_separation_of_norm_diag_lt {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    {q : E →* Langlands.GeneralLinear r 𝕜} (hq : Continuous q) {H N : Subgroup E}
    (hN : ∀ u ∈ N, q u ∈ upperUnipotent r 𝕜) {ε : ℝ} (hε : 0 < ε)
    (hpow : ∀ s, q s ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits 𝕜).range →
      (∀ i, ‖(q s : Matrix (Fin r) (Fin r) 𝕜) i i - 1‖ < ε) → s ∈ H) (w : E) :
    ∃ W ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) 𝕜), ∃ Y : Set E, IsOpen Y ∧ (1 : E) ∈ Y ∧
      ∀ l₁ l₂ y : E, (q l₁ : Matrix (Fin r) (Fin r) 𝕜) ∈ W →
        (q l₂ : Matrix (Fin r) (Fin r) 𝕜) ∈ W → y ∈ Y →
        ∀ s, q s ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits 𝕜).range → ∀ u ∈ N,
          l₁ * (w⁻¹ * y * w) * l₂⁻¹ = s * u → s ∈ H := by
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := exists_nhds_diag_mul_inv_sub_one_lt (𝕜 := 𝕜) r hε
  obtain ⟨W₂', hW₂'s, hW₂'o, hW₂'1⟩ := mem_nhds_iff.mp hW₂
  have hc : Continuous fun y : E => (q (w⁻¹ * y * w) : Matrix (Fin r) (Fin r) 𝕜) :=
    Units.continuous_val.comp (hq.comp ((continuous_const.mul continuous_id).mul continuous_const))
  refine ⟨W₁, hW₁, (fun y => (q (w⁻¹ * y * w) : Matrix (Fin r) (Fin r) 𝕜)) ⁻¹' W₂',
    hW₂'o.preimage hc, by simpa using hW₂'1, ?_⟩
  intro l₁ l₂ y h₁ h₂ hy s hs u hu he
  refine hpow s hs fun i => ?_
  have hy' : (q (w⁻¹ * y * w) : Matrix (Fin r) (Fin r) 𝕜) ∈ W₂ := hW₂'s hy
  generalize w⁻¹ * y * w = c at he hy'
  have hq' := congrArg (fun g => ((q g : Langlands.GeneralLinear r 𝕜) : Matrix (Fin r) (Fin r) 𝕜)) he
  simp only [map_mul, map_inv, Units.val_mul, Matrix.coe_units_inv] at hq'
  obtain ⟨d, hd⟩ := hs
  have hdiag : (q s : Matrix (Fin r) (Fin r) 𝕜) i i =
      ((q s : Matrix (Fin r) (Fin r) 𝕜) * (q u : Matrix (Fin r) (Fin r) 𝕜)) i i := by
    rw [← hd, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq]
    have hu1 : (q u : Matrix (Fin r) (Fin r) 𝕜) i i = 1 := (hN u hu).2 i
    rw [hu1, mul_one]
  have := hW _ h₁ _ hy' _ h₂ i
  rwa [hq', ← hdiag] at this

end SeparationData

section PlaceSeparationData

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)

/-- **Separating cell levels at a finite place.** Every neighbourhood `W` of the identity of the
local cover at a finite place contains an open subgroup `K'` with the cell factorization
`K' ⊆ (H ∩ K') Ñ_v (w⁻¹ Ñ_v w ∩ K')`, on whose elements of `H` the continuous character `μ` is
trivial, and for which the indicator function of `K'` separates: there is an open neighbourhood
`Y` of the identity such that every factorization `l₁ w⁻¹ y w l₂⁻¹ = s u` with `l₁, l₂ ∈ K'`,
`y ∈ Y`, `s ∈ H̃_v` and `u ∈ Ñ_v` has `s ∈ H`. -/
theorem exists_isKPCellFactorization_separation_inl [NeZero n] (hA : ∀ a : A, a ^ n = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [TopologicalSpace (E (.inl v))]
    [IsTopologicalGroup (E (.inl v))] (hπ : IsLocalHomeomorph (q (.inl v)))
    {H : Subgroup (E (.inl v))} (hH : IsKPLocalMaximalAbelian D (.inl v) H) (w : E (.inl v))
    (hw : ∀ l ∈ lowerUnipotent r (F (.inl v)),
      q (.inl v) w * l * (q (.inl v) w)⁻¹ ∈ upperUnipotent r (F (.inl v)))
    (hw' : ∀ u ∈ upperUnipotent r (F (.inl v)),
      (q (.inl v) w)⁻¹ * u * q (.inl v) w ∈ lowerUnipotent r (F (.inl v)))
    (μ : H →* ℂˣ) (hμ : Continuous μ) {W : Set (E (.inl v))} (hW : W ∈ 𝓝 1) :
    ∃ K' : Subgroup (E (.inl v)), IsOpen (K' : Set (E (.inl v))) ∧ (K' : Set (E (.inl v))) ⊆ W ∧
      IsKPCellFactorization H (kpLocalLiftedUnipotent D hA (.inl v))
        (kpLocalConjugateUnipotent D (.inl v) hA w) K' ∧
      (∀ h : H, (h : E (.inl v)) ∈ K' → μ h = 1) ∧
      ∃ Y : Set (E (.inl v)), IsOpen Y ∧ (1 : E (.inl v)) ∈ Y ∧
        ∀ l₁ l₂ y : E (.inl v), (K' : Set (E (.inl v))).indicator 1 l₁ ≠ (0 : ℂ) →
          (K' : Set (E (.inl v))).indicator 1 l₂ ≠ (0 : ℂ) → y ∈ Y →
          ∀ s ∈ kpLocalTorusPreimage D (.inl v), ∀ u ∈ kpLocalLiftedUnipotent D hA (.inl v),
            l₁ * (w⁻¹ * y * w) * l₂⁻¹ = s * u → s ∈ H := by
  obtain ⟨K', hK'o, hK'W, hfac, hμK⟩ := exists_isKPCellFactorization_inl hA v hπ hH w hw μ hμ hW
  obtain ⟨Y, hYo, hY1, hY⟩ := exists_separation_indicator_of_isKPCellFactorization
    (isKPCellData_kpLocal hH hw') hfac hK'o w
  exact ⟨K', hK'o, hK'W, hfac, hμK, Y, hYo, hY1, fun l₁ l₂ y h₁ h₂ hy s hs u hu he =>
    hY l₁ l₂ y h₁ h₂ hy s hs u hu he⟩

-- the real or complex structure of `K_w` is matched with its field and topology by reduction
set_option backward.isDefEq.respectTransparency false in
/-- **Separating neighbourhoods at an infinite place.** There are a neighbourhood `W` of the
identity matrix and an open neighbourhood `Y` of the identity of the local cover such that every
factorization `l₁ w⁻¹ y w l₂⁻¹ = s u` with `q(l₁), q(l₂) ∈ W`, `y ∈ Y`, `s ∈ H̃_w` and `u ∈ Ñ_w`
has `s ∈ H`: the diagonal entries of `q(s)` are then close to `1`, hence `n`-th powers. -/
theorem exists_nhds_separation_inr [NeZero n] (hA : ∀ a : A, a ^ n = 1)
    (w : NumberField.InfinitePlace K) [TopologicalSpace (E (.inr w))]
    [IsTopologicalGroup (E (.inr w))] (hπ : IsLocalHomeomorph (q (.inr w)))
    {H : Subgroup (E (.inr w))} (hH : IsKPLocalMaximalAbelian D (.inr w) H) (w₀ : E (.inr w)) :
    ∃ W ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) (F (.inr w))), ∃ Y : Set (E (.inr w)), IsOpen Y ∧
      (1 : E (.inr w)) ∈ Y ∧ ∀ l₁ l₂ y : E (.inr w),
        (q (.inr w) l₁ : Matrix (Fin r) (Fin r) (F (.inr w))) ∈ W →
        (q (.inr w) l₂ : Matrix (Fin r) (Fin r) (F (.inr w))) ∈ W → y ∈ Y →
        ∀ s ∈ kpLocalTorusPreimage D (.inr w), ∀ u ∈ kpLocalLiftedUnipotent D hA (.inr w),
          l₁ * (w₀⁻¹ * y * w₀) * l₂⁻¹ = s * u → s ∈ H := by
  have hn : ((n : ℕ) : F (.inr w)) ≠ 0 := by
    rw [← map_natCast (algebraMap K (F (.inr w))) n]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hN : ∀ u ∈ kpLocalLiftedUnipotent D hA (.inr w),
      q (.inr w) u ∈ upperUnipotent r (F (.inr w)) := by
    rintro _ ⟨u, rfl⟩
    rw [projection_kpLocalUpperUnipotentLift]
    exact u.2
  have hπc := hπ.continuous
  let : RCLike (F (.inr w)) :=
    letI := w.completion_isRCLikeNormedField
    IsRCLikeNormedField.rclike w.Completion
  obtain ⟨ε, hε, hpow⟩ := exists_eq_diagonalMatrixUnits_pow (𝕜 := F (.inr w)) (r := r) n hn
  refine exists_separation_of_norm_diag_lt hπc hN hε (fun s hs hd => ?_) w₀
  have hoff : ∀ i j, i ≠ j → q (.inr w) s i j = 0 := by
    obtain ⟨d, hd'⟩ := hs
    intro i j hij
    rw [← hd']
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]
  obtain ⟨d, hd'⟩ := hpow (q (.inr w) s) hoff hd
  exact hH.mem_of_projection_eq_pow hA d hd'

end PlaceSeparationData

end Langlands.KazhdanPatterson
