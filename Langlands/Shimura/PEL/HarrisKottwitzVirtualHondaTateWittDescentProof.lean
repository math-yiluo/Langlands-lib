import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateWittDescent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePeriodicProof
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.FieldTheory.Finite.Basic

/-! # Fixed scalars and a basis of fixed vectors over the Witt fraction field -/

set_option autoImplicit false
open scoped Padic
open Langlands.DieudonneModule
namespace Langlands.Shimura.PEL.KottwitzPointCount

section Scalars
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "Frac" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k

private theorem integralFixed (x : W) (hx : WittVector.frobeniusEquiv p k x = x) :
    ∃ a : ℤ_[p], padicToWitt p k a = x := by
  have h (i : ℕ) : ∃ a : ZMod p, ZMod.castHom (dvd_refl p) k a = x.coeff i := by
    have he := congrArg (fun y : W => y.coeff i) hx
    change (WittVector.frobenius x).coeff i = x.coeff i at he
    rw [WittVector.coeff_frobenius_charP] at he
    have hb := (Subfield.mem_bot_iff_pow_eq_self k p).mpr he
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hb
    exact hb
  choose a ha using h
  refine ⟨WittVector.toPadicInt p (WittVector.mk p a), ?_⟩
  rw [padicToWitt, RingHom.comp_apply, ← RingHom.comp_apply (WittVector.fromPadicInt p), WittVector.fromPadicInt_comp_toPadicInt_ext]
  ext i
  exact ha i

private theorem fractionFixed (x : Frac) (hx : σ x = x) :
    ∃ a : ℚ_[p], padicToWittFraction p k a = x := by
  obtain ⟨y, z, hz, he⟩ := IsFractionRing.div_surjective W x
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' z (nonZeroDivisors.ne_zero hz)
  let w := y * (↑u⁻¹ : W)
  have heq : algebraMap W Frac w = x * (p : Frac) ^ m := by
    have hn : algebraMap W Frac z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective W Frac)).mpr
      (nonZeroDivisors.ne_zero hz)
    have he' := (div_eq_iff hn).mp he
    rw [hu, map_mul, map_pow, map_natCast] at he'
    unfold w
    rw [map_mul, he', mul_assoc, mul_assoc, ← map_mul, Units.mul_inv, map_one,
      mul_one]
  have hw : WittVector.frobeniusEquiv p k w = w := by
    apply IsFractionRing.injective W Frac
    rw [← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Frac) (L := Frac)]
    change σ (algebraMap W Frac w) = _
    rw [heq, map_mul, map_pow, map_natCast, hx]
  obtain ⟨a, ha⟩ := integralFixed p k w hw
  refine ⟨algebraMap ℤ_[p] ℚ_[p] a / (p : ℚ_[p]) ^ m, ?_⟩
  rw [map_div₀, map_pow, map_natCast, padicToWittFraction_algebraMap, padicIntToWittFraction,
    RingHom.comp_apply, ha, heq, mul_div_cancel_right₀ _ (pow_ne_zero _
      (WittVector.FractionRing.p_nonzero p k))]

end Scalars
local notation "W" p:max k:max => WittVector p k
local notation "QW" p:max k:max => FractionRing (WittVector p k)

theorem virtualWittDescent (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module (W p k) V]
    [Module (QW p k) V] [IsScalarTower (W p k) (QW p k) V] [FiniteDimensional (QW p k) V]
    {C : Type} [Ring C] [Algebra ℚ_[p] C] (D : AddMonoid.End V)
    (L : Submodule (W p k) V) (r : ℕ) :
    VirtualWittDescentStatement (C := C) p k D L r := by
  classical
  let : Algebra ℚ_[p] (QW p k) := (padicToWittFraction p k).toAlgebra
  let := Algebra.restrictScalars ℚ_[p] (QW p k) (Module.End (QW p k) V)
  let := Module.compHom V (padicToWittFraction p k)
  let : IsScalarTower ℚ_[p] (QW p k) V := IsScalarTower.of_compHom ℚ_[p] (QW p k) V
  intro F hr hinj fg full per semi hi comm
  let T : V →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] V :=
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro a x
        rw [← algebraMap_smul (QW p k) a, semi, ← algebraMap_smul (QW p k) ((WittVector.frobeniusEquiv p k).toRingHom a)]
        exact congrArg (· • D x) (IsFractionRing.ringEquivOfRingEquiv_algebraMap
          (K := QW p k) (L := QW p k) (WittVector.frobeniusEquiv p k) a) }
  have hs : Submodule.span (QW p k) {x : V | D x = x} = ⊤ := by
    apply top_unique
    rw [← full]
    exact Submodule.span_le.mpr ((virtualPeriodicSpan T L r hr hinj fg per).trans
      (Submodule.span_le_restrictScalars (W p k) (QW p k) _))
  obtain ⟨I, sub, span, li⟩ := exists_linearIndependent (QW p k) {x : V | D x = x}
  let b := Module.Basis.mk li (by rw [Subtype.range_coe, span, hs])
  have fixed (i : I) : D (b i) = b i := by simpa [b] using (show D i.val = i.val from sub i.property)
  let := @Fintype.ofFinite I (Module.Finite.finite_basis b)
  let S := Submodule.span ℚ_[p] (Set.range b)
  have mem (x : V) : x ∈ S ↔ D x = x := by
    unfold S
    rw [b.mem_span_iff_repr_mem ℚ_[p]]
    have eq : D x = ∑ i, WittVector.FractionRing.frobenius p k (b.repr x i) • b i := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      simp only [semi, fixed]
    rw [eq]
    constructor
    · intro hx
      have H (i : I) : WittVector.FractionRing.frobenius p k (b.repr x i) = b.repr x i := by
        obtain ⟨c, hc⟩ := hx i
        rw [← hc]
        exact frobenius_padicToWittFraction p k c
      simpa only [H] using b.sum_repr x
    · intro hx i
      apply fractionFixed p k
      have hh := congrArg (fun y => b.repr y i) hx
      simpa only [b.repr_sum_self] using hh
  let t (c : C) : Module.End ℚ_[p] S := ((F c).restrictScalars ℚ_[p]).restrict fun x hx =>
    (mem _).mpr ((comm c x).trans (congrArg (F c) ((mem x).mp hx)))
  let G : C →ₐ[ℚ_[p]] Module.End ℚ_[p] S :=
    { toFun := t
      map_zero' := by ext x; change F 0 _ = 0; simp
      map_one' := by ext x; change F 1 _ = _; simp
      map_add' := by intro x y; ext z; change F (x + y) _ = F x _ + F y _; simp
      map_mul' := by intro x y; ext z; change F (x * y) _ = F x (F y _); simp
      commutes' := by intro x; ext z; change F (algebraMap ℚ_[p] C x) z.val = x • z.val; rw [F.commutes]; rfl }
  have fd := Module.Finite.of_basis (b.restrictScalars ℚ_[p])
  refine ⟨S, mem, fd, ?_, G, ?_, fun _ _ => rfl⟩
  · exact (Module.finrank_eq_card_basis (b.restrictScalars ℚ_[p])).trans
      (Module.finrank_eq_card_basis b).symm
  · intro c d hcd
    apply hi
    apply b.ext
    intro i
    exact congrArg Subtype.val (LinearMap.congr_fun hcd ⟨b i, (mem _).mpr (fixed i)⟩)

end Langlands.Shimura.PEL.KottwitzPointCount
