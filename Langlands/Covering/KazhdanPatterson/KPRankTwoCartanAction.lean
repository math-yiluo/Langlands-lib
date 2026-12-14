import Langlands.Covering.KazhdanPatterson.KPRankTwoCartanIndex
import Langlands.Covering.KazhdanPatterson.SphericalCosetCompression

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative BaseChange Hecke _root_.MeasureTheory
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E C V : Type} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) 1 E C)
    [TopologicalSpace E] [IsTopologicalGroup E] (I : OpenSubgroup E) (hi : M.κ.range = I.toSubgroup)
    (b : SphericalDominantExponents 1)

local notation "K" => integralSubgroup (ValuativeRel.valuation F).integer 1
local notation "t" => M.t (ofAdd b.val)
local notation "J" => M.cartanStabilizer b
local notation "H" => conjIntersectionSubgroup I (M.t (ofAdd b.val))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup E] in
include hi in
private theorem coset_eq_iff (k l : K) (u w : I) (hu : u.val = M.κ k) (hw : w.val = M.κ l) :
    (QuotientGroup.mk u : I ⧸ H) = QuotientGroup.mk w ↔
    (QuotientGroup.mk k : K ⧸ J) = QuotientGroup.mk l := by
  rw [QuotientGroup.eq, mem_conjIntersectionSubgroup]
  change (t)⁻¹ * (u.val⁻¹ * w.val) * t ∈ I.toSubgroup ↔ _
  rw [hu, hw, ← hi]
  constructor
  · intro h
    apply (M.cartan_mk_eq_iff b k l).mp
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, ← mul_assoc (M.κ k)⁻¹, ← mul_assoc]
    exact (le_sup_left : M.κ.range ≤ M.κ.range ⊔ M.ζ.range) h
  · intro h
    have ha : Antitone (M.n • toAdd (ofAdd b.val)) := fun i j hij =>
      nsmul_le_nsmul_right (b.property.1 hij) _
    rw [← map_inv M.κ k, ← map_mul M.κ]
    have hj : k⁻¹ * l ∈ J := QuotientGroup.eq.mp h
    exact ⟨_, (M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) ha
      ⟨(k⁻¹ * l).val, hj⟩).symm⟩

/-- Parameterization of the cosets used in the compact corner by the ordinary Cartan quotient. -/
def rankTwoCartanCornerEquiv (hi : M.κ.range = I.toSubgroup) : (K ⧸ J) ≃ (I ⧸ H) := by
  let r : K → I := fun k => ⟨M.κ k, show M.κ k ∈ I.toSubgroup from hi ▸ (show M.κ k ∈ M.κ.range from ⟨k, rfl⟩)⟩
  let f : K ⧸ J → I ⧸ H := fun x => QuotientGroup.mk (r x.out)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have := (M.coset_eq_iff I hi b x.out y.out (r x.out) (r y.out) rfl rfl).mp he
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  · intro y
    have hy : y.out.val ∈ M.κ.range := hi.symm ▸ y.out.property
    obtain ⟨k, hk⟩ := hy
    let x := (QuotientGroup.mk k : K ⧸ J)
    refine ⟨x, Eq.trans ?_ (QuotientGroup.out_eq' y)⟩
    exact (M.coset_eq_iff I hi b x.out k (r x.out) y.out rfl hk.symm).mpr (QuotientGroup.out_eq' x)

variable [T2Space E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]
    (hI : IsCompact (I : Set E)) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V)
    (hρ : IsSmooth ρ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hi in
/-- The normalized double coset acts by the sum of the translates indexed by the
ordinary Cartan quotient. -/
theorem cornerAction_cartan [Fintype (K ⧸ J)] (x : fixedVectors ρ I.toSubgroup) :
    (cornerAction μ ρ hρ I hI (doubleCoset I hI μ (t)) x : V) =
      ∑ a : K ⧸ J, ρ (M.κ a.out * t) x := by
  classical
  have := finite_quotient_conjIntersectionSubgroup I hI (t)
  let := Fintype.ofFinite (I ⧸ H)
  change integratedAction μ ρ hρ
    ((μ.real (I : Set E) : ℂ)⁻¹ • TestFunction.doubleCosetIndicator I hI (t)) x = _
  rw [map_smul, LinearMap.smul_apply,
    integratedAction_doubleCosetIndicator_of_mem_fixedVectors μ ρ hρ I hI (t) x.property,
    smul_smul]
  erw [inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ I hI), one_smul]
  symm
  refine Fintype.sum_equiv (M.rankTwoCartanCornerEquiv I b hi) _ _ ?_
  intro a
  let w : I := ⟨M.κ a.out, show M.κ a.out ∈ I.toSubgroup from hi ▸ (show M.κ a.out ∈ M.κ.range from ⟨_, rfl⟩)⟩
  let u := (M.rankTwoCartanCornerEquiv I b hi a).out
  have he : (QuotientGroup.mk u : I ⧸ H) = QuotientGroup.mk w := QuotientGroup.out_eq' _
  have hh : (u.val * t)⁻¹ * (w.val * t) ∈ I := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc u.val⁻¹, ← mul_assoc]
    exact QuotientGroup.eq.mp he
  have hx : ρ ((u.val * t)⁻¹ * (w.val * t)) x = x := x.property ⟨_, hh⟩
  have h := congrArg (ρ (u.val * t)) hx
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
  exact h

local notation "X" => Multiplicative (Fin 2 → ℤ) →* ℂˣ
local notation "e₀" => ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))
local notation "e₁" => ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))

include hi in
/-- The first power double coset acts on a spherical line by the trace divided by
the covering half modulus, whenever a functional realizes the spherical vector. -/
theorem rankTwo_cornerAction (hr : M.HasSphericalRecursion) (ho : FML.ord F (M.ϖ : F) = 1)
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (x : fixedVectors ρ I.toSubgroup)
    (hl : ∀ y : fixedVectors ρ I.toSubgroup, ∃ a : ℂ, y = a • x)
    (p : V →ₗ[ℂ] ℂ) (hp : p x ≠ 0)
    (hs : M.IsSemiSpherical (fun g => p (ρ g x)))
    (ht : ∀ a g, p (ρ (M.t a * g) x) = ((z * M.latticeModulus) a : ℂ) * p (ρ g x)) :
    M.cartanFactor rankTwoFirst •
      cornerAction μ ρ hρ I hI (doubleCoset I hI μ (M.t e₀)) x =
        ((z e₀ : ℂ) + z e₁) • x := by
  have hc : IsCompact (M.κ.range : Set E) := hi.symm ▸ (show IsCompact (I.toSubgroup : Set E) from hI)
  have hop : IsOpen (M.κ.range : Set E) := hi.symm ▸ (show IsOpen (I.toSubgroup : Set E) from I.isOpen)
  let := M.finite_cartanQuotient rankTwoFirst hc hop
  let := Fintype.ofFinite (K ⧸ M.cartanStabilizer rankTwoFirst)
  have hω : (z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]
  have he (g : E) : p (ρ g x) = p x * M.sphericalVector (z * M.latticeModulus) g := by
    simpa only [map_one, Module.End.one_apply] using M.eq_mul_sphericalVector _ hω hs ht g
  obtain ⟨a, ha⟩ := hl (cornerAction μ ρ hρ I hI (doubleCoset I hI μ (M.t e₀)) x)
  have hv := congrArg (fun y : fixedVectors ρ I.toSubgroup => p y.val) ha
  erw [M.cornerAction_cartan I hi rankTwoFirst μ hI ρ hρ x] at hv
  simp only [map_sum, he, ← Finset.mul_sum, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul] at hv
  rw [mul_comm a] at hv
  have heq : M.cartanSum rankTwoFirst (z * M.latticeModulus) = a := by
    rw [cartanSum, finsum_eq_sum_of_fintype]
    exact mul_left_cancel₀ hp hv
  rw [ha, smul_smul, ← heq, M.rankTwo_cartanSum hr ho hc hop z hz]

end Langlands.KazhdanPatterson.CoverSphericalModel
