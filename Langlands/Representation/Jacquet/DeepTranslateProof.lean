import Langlands.Representation.Jacquet.DeepTranslate
import Langlands.Representation.Jacquet.StablePairingProof
import Langlands.Representation.Hecke.RegularHomCompactCompletion
import Langlands.Representation.Hecke.UniformFixedLevelBounds

/-! # Trace comparison for compactly averaged central translates -/

noncomputable section
namespace Langlands.Jacquet
open MeasureTheory HarmonicAnalysis Hecke MulOpposite BaseChange Filter
universe u v w z

namespace DeepLevel

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {W : Type z} [AddCommGroup W] [Module ℂ W]

/-- A finite basis turns pointwise eventual equality into eventual equality of maps. -/
private theorem uniform [FiniteDimensional ℂ V] (F H : ℕ → V →ₗ[ℂ] W)
    (h : ∀ x, ∀ᶠ n : ℕ in atTop, F n x = H n x) :
    ∀ᶠ n : ℕ in atTop, F n = H n := by
  let b := Module.finBasis ℂ V
  filter_upwards [eventually_all.mpr (fun i => h (b i))] with n hn
  exact b.ext hn

/-- Compare the two traces using a section over the image of the lower
test. Only the two finite-dimensional spaces require uniform bounds. -/
private theorem trace_compare (R : Submodule ℂ V) [FiniteDimensional ℂ R]
    (q : V →ₗ[ℂ] W) (hq : Function.Surjective q) (X : Module.End ℂ V)
    (S : Module.End ℂ W) [FiniteDimensional ℂ S.range] (hx : ∀ v, q (X v) = S (q v))
    (P : ℕ → V →ₗ[ℂ] R) (D : ℕ → Module.End ℂ W)
    (hk : ∀ v, q v = 0 → ∀ᶠ n in atTop, P n v = 0)
    (ha : ∀ v, ∀ᶠ n in atTop, q (P n (X v)) = D n (S (q v)))
    (T : ℕ → finiteRankEnd V) (U : ℕ → finiteRankEnd W)
    (hT : ∀ n v, (T n).val v = P n (X v)) (hU : ∀ n v, (U n).val v = D n (S v)) :
    ∀ᶠ n in atTop, FiniteRankEnd.trace (T n) = FiniteRankEnd.trace (U n) := by
  let M := S.rangeRestrict.comp q
  have hsur : Function.Surjective M := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨v, rfl⟩ := hq y
    exact ⟨v, rfl⟩
  obtain ⟨s, hs⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hsec (y : S.range) : S (q (s y)) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  let B := M.comp R.subtype
  let A := fun n => (P n).comp (X.comp s)
  -- On R the section recovers the input up to an error sent by X into ker q.
  have hR : ∀ᶠ n in atTop, (P n).comp (X.comp R.subtype) = (A n).comp B := by
    apply uniform
    intro x
    have he : q (X x.val - X (s (B x))) = 0 := by
      rw [map_sub, hx, hx, hsec, sub_eq_zero]
      rfl
    filter_upwards [hk _ he] with n hn
    rw [map_sub, sub_eq_zero] at hn
    exact hn
  -- On the image of S we need the quotient identity only on the chosen lifts.
  have hS : ∀ᶠ n in atTop, (q.comp R.subtype).comp (A n) = (D n).comp S.range.subtype := by
    apply uniform
    intro y
    filter_upwards [ha (s y)] with n hn
    rw [hsec] at hn
    exact hn
  filter_upwards [hR, hS] with n hr hs'
  rw [FiniteRankEnd.trace_eq_of_factorization (T n) ((P n).comp X) R.subtype
    (LinearMap.ext (hT n)), FiniteRankEnd.trace_eq_of_factorization (U n) S.rangeRestrict
      ((D n).comp S.range.subtype) (LinearMap.ext (hU n))]
  change LinearMap.trace ℂ R ((P n).comp (X.comp R.subtype)) = _
  rw [hr, LinearMap.trace_comp_comm', ← hs']
  rfl

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : OpenSubgroup G} {N M Nbar : Subgroup G} {g : G}
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (hK : IsCompact (K : Set G))

/-- Each coinvariant relation vanishes under sufficiently deep translation and averaging. -/
private theorem kill (h : IsIwahoriContraction K N M Nbar g)
    (hMN : M ≤ Subgroup.normalizer N) (v : V) (hv : v ∈ relations ρ N) :
    ∀ᶠ n : ℕ in atTop, Compact.averageMap ρ hρ K hK (ρ (g ^ n) v) = 0 := by
  rw [relations_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hw
    obtain ⟨r, hr⟩ := h.eventually_mem hMN x
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [map_sub, map_sub, sub_eq_zero]
    refine Eq.trans ?_ (averageMap_apply_of_mem ρ hρ K hK (hr n hn) (ρ (g ^ n) y))
    congr 1
    simp only [← Module.End.mul_apply, ← map_mul ρ, inv_mul_cancel_right]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with n hn hm
    rw [map_add, map_add, hn, hm, zero_add]
  | smul c x _ hx =>
    filter_upwards [hx] with n hn
    rw [map_smul, map_smul, hn, smul_zero]

/-- If `K ∩ M` fixes a vector, averaging its deep translate preserves the translated class. -/
private theorem preserve (h : IsIwahoriContraction K N M Nbar g)
    (q : V →ₗ[ℂ] W) (hk : LinearMap.ker q = relations ρ N)
    (v : V) (hv : ∀ m ∈ K.toSubgroup ⊓ M, ρ m v = v) :
    ∀ᶠ n : ℕ in atTop, q (Compact.averageMap ρ hρ K hK (ρ (g ^ n) v)) = q (ρ (g ^ n) v) := by
  obtain ⟨r, hr⟩ := h.exists_pow_lower_fixed ρ hρ v
  filter_upwards [eventually_ge_atTop r] with n hn
  apply map_averageMap_of_forall_eq
  intro k
  -- Factoring the inverse puts the N-factor last to act, where q absorbs it.
  obtain ⟨l, hl, m, hm, u, hu, he⟩ := h.factor k.val⁻¹ (K.inv_mem k.property)
  have h₁ : ρ l⁻¹ (ρ (g ^ n) v) = ρ (g ^ n) v := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hl' := h.lower_pow t l⁻¹ ((K.toSubgroup ⊓ Nbar).inv_mem hl)
    have he' := congrArg (ρ (g ^ t)) (hr _ hl')
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left] at he'
    rw [add_comm, pow_add, map_mul, Module.End.mul_apply]
    simpa only [← Module.End.mul_apply, ← map_mul, mul_assoc] using he'
  have h₂ : ρ m⁻¹ (ρ (g ^ n) v) = ρ (g ^ n) v := by
    have he' := congrArg (ρ (g ^ n))
      (hv _ (h.levi_pow n m⁻¹ ((K.toSubgroup ⊓ M).inv_mem hm)))
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
      map_mul, Module.End.mul_apply] at he'
    exact he'
  have h₃ (y : V) : q (ρ u⁻¹ y) = q y := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hk, ← mk_eq_zero, map_sub,
      sub_eq_zero]
    exact mk_apply_subgroup ρ N ⟨u⁻¹, N.inv_mem hu.2⟩ y
  have e := congrArg Inv.inv he
  rw [inv_inv, mul_inv_rev, mul_inv_rev] at e
  rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h₁, h₂, h₃]

section Integration

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {δ : H →* ℂ} (hδ : IsLocallyConstant δ) (f : SchwartzBruhat H)

private def weighted : SchwartzBruhat H :=
  ⟨fun h => δ h * f h, hδ.mul f.locallyConstant, f.hasCompactSupport.mul_left⟩

private theorem translate (a : H) :
    weighted hδ (TestFunction.leftTranslate a f) =
      δ a • TestFunction.leftTranslate a (weighted hδ f) := by
  ext h
  change δ h * f (a⁻¹ * h) = δ a * (δ (a⁻¹ * h) * f (a⁻¹ * h))
  rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]

private theorem descends [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (π : Representation ℂ H V) (hπ : IsSmooth π) (σ : Representation ℂ H W)
    (hσ : IsSmooth σ) (q : V →ₗ[ℂ] W)
    (hact : ∀ h v, σ h (q v) = δ h • q (π h v)) (v : V) :
    q (integratedAction ν π hπ (weighted hδ f) v) = integratedAction ν σ hσ f (q v) := by
  rw [integratedAction_apply, integratedAction_apply, ← AlgebraicIntegral.integral_linearMap _
    (actionIntegrand_finMeasSupp ν π hπ (weighted hδ f) v) q]
  congr 1
  ext h
  change q ((δ h * f h) • π h v) = f h • σ h (q v)
  rw [map_smul, hact, smul_smul, mul_comm]

end Integration

end DeepLevel

open DeepLevel

private theorem lift_action {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ} {a : Subgroup.center H}
    {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f) (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (n : ℕ) (v : V) :
    integratedAction μ ρ hρ (L.lift μ ν n) v =
      δ (a.val ^ n) • Compact.averageMap ρ hρ L.K L.compact (ρ (ι a.val ^ n)
        (integratedAction ν (ρ.comp ι) (isSmooth_comp ι L.continuous hρ) (weighted L.smooth f) v)) := by
  let w := weighted L.smooth (TestFunction.leftTranslate (a.val ^ n) f)
  refine (Homomorphism.heckeAction_rightModule μ ν ι L.continuous ρ hρ
    ((HeckeAlgebra.toTestFunction ν).symm w)
    (HeckeAlgebra.normalizedIndicator μ L.K L.compact) v).trans ?_
  refine (heckeAction_normalizedIndicator_eq_compactAverage μ ρ hρ ⟨L.K, L.compact⟩ _).trans ?_
  rw [heckeAction_apply, LinearEquiv.apply_symm_apply]
  unfold w
  rw [translate, map_smul, LinearMap.smul_apply, integratedAction_leftTranslate, map_smul,
    MonoidHom.comp_apply, map_pow ι]

set_option maxHeartbeats 900000 in
/-- Compact averaging of a sufficiently deep weighted translate gives the twisted
Jacquet trace for any pair of endomorphisms related by the quotient map. -/
theorem deepTranslate : DeepTranslateStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ V _ _ W _ _ μ _ ν _ ι N δ a f L
    ρ hρ σ hσ q A B hq hk hact hAB
  let π := ρ.comp ι
  have hπ : IsSmooth π := isSmooth_comp ι L.continuous hρ.1
  let X := (integratedAction ν π hπ (weighted L.smooth f)).comp A
  let S := (integratedAction ν σ hσ.1 f).comp B
  let R := fixedVectors ρ L.K.toSubgroup
  let : FiniteDimensional ℂ R := hρ.2 L.K
  let : FiniteDimensional ℂ S.range := (mem_finiteRankEnd_iff S).mp
    ((Character.finiteRankIntegratedAction ν σ hσ f).property.comp_right B)
  let e : V →ₗ[ℂ] R := (Compact.averageMap ρ hρ.1 L.K L.compact).codRestrict R
    (Compact.averageMap_mem_fixedVectors ρ hρ.1 L.K L.compact)
  let P := fun n : ℕ => δ (a.val ^ n) • (e.comp (ρ (ι a.val ^ n)))
  have hx (v : V) : q (X v) = S (q v) := by
    dsimp only [X, S, LinearMap.comp_apply]
    rw [descends L.smooth f ν π hπ σ hσ.1 q hact, hAB]
  have hm (v : V) : ∀ m ∈ L.K.toSubgroup ⊓ ι.range, ρ m (X v) = X v := by
    rintro _ ⟨hk', y, rfl⟩
    have hy := ((TestFunction.mem_biInvariant_iff _ _ _).mp L.invariant).1 ⟨y, hk'⟩
    have hw := translate L.smooth f y
    rw [hy, L.trivial y hk', one_smul] at hw
    change π y (integratedAction ν π hπ (weighted L.smooth f) (A v)) = _
    rw [← integratedAction_leftTranslate, ← hw]
    rfl
  simp only [twistedDistribution_apply]
  refine trace_compare R q hq X S hx P (fun n => σ (a.val ^ n)) ?_ ?_ _ _ ?_ ?_
  · intro v hv
    have hm : v ∈ relations ρ N := hk ▸ LinearMap.mem_ker.mpr hv
    filter_upwards [kill ρ hρ.1 L.compact L.contracts L.normalizes v hm] with n hn
    apply Subtype.ext
    change δ (a.val ^ n) • Compact.averageMap ρ hρ.1 L.K L.compact (ρ (ι a.val ^ n) v) = 0
    rw [hn, smul_zero]
  · intro v
    filter_upwards [preserve ρ hρ.1 L.compact L.contracts q hk (X v) (hm v)] with n hn
    change q (δ (a.val ^ n) • Compact.averageMap ρ hρ.1 L.K L.compact
      (ρ (ι a.val ^ n) (X v))) = σ (a.val ^ n) (S (q v))
    rw [map_smul, hn, ← hx, hact, map_pow ι]
  · intro n v
    change integratedAction μ ρ hρ.1 (L.lift μ ν n) (A v) = _
    exact lift_action μ ν L ρ hρ.1 n (A v)
  · intro n v
    change integratedAction ν σ hσ.1 (TestFunction.leftTranslate (a.val ^ n) f) (B v) = _
    exact integratedAction_leftTranslate ν σ hσ.1 (a.val ^ n) f (B v)

end Langlands.Jacquet
