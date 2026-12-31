import Langlands.Stabilization.Descent.DescentXi

/-! # Comparing fixed components and the chamber stabilizer -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field GeometricCoefficients StableParameters TwistedElliptic
open Endoscopy.TwistedConjugacy DescentXi
open scoped Classical CategoryTheory.MonObj

namespace DescentXi

attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {a : A.Point} {Q : Type} [Group Q] [MulDistribMulAction (absoluteGaloisGroup F) Q]

private lemma fixed_equiv (T : Projection (A := A) a Q) :
    Nonempty (Input.FixedXi (A := A) a ≃ fixedGroup (absoluteGaloisGroup F) Q) := by
  let mk := @QuotientGroup.mk (Geom (Z (A := A) a)) _ (connected (A := A) a)
  have he (x y : Geom (Z (A := A) a)) : mk x = mk y ↔ T.π x = T.π y := by
    rw [show mk x = mk y ↔ x⁻¹ * y ∈ connected (A := A) a from QuotientGroup.eq,
      ← T.kernel, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  let rep (c : Input.FixedXi (A := A) a) := (QuotientGroup.mk_surjective c.val).choose
  have hrep (c : Input.FixedXi (A := A) a) : mk (rep c) = c.val :=
    (QuotientGroup.mk_surjective c.val).choose_spec
  have hfixed (c : Input.FixedXi (A := A) a) :
      T.π (rep c) ∈ fixedGroup (absoluteGaloisGroup F) Q := by
    intro σ
    refine (T.equivariant σ (rep c)).symm.trans ?_
    exact (he _ _).mp ((c.property _ (hrep c) σ).trans (hrep c).symm)
  let f : Input.FixedXi (A := A) a → fixedGroup (absoluteGaloisGroup F) Q :=
    fun c => ⟨_, hfixed c⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro c d h
    apply Subtype.ext
    rw [← hrep c, ← hrep d]
    exact (he _ _).mpr (congrArg Subtype.val h)
  · intro q
    obtain ⟨x, hx⟩ := T.onto q.val
    have hfix (y) (hy : mk y = mk x) (σ : Gal F) : mk (σ • y) = mk x := by
      apply (he _ _).mpr
      rw [T.equivariant, (he _ _).mp hy, hx]
      exact q.property σ
    let c : Input.FixedXi (A := A) a := ⟨mk x, hfix⟩
    exact ⟨c, Subtype.ext (((he (rep c) x).mp (hrep c)).trans hx)⟩

private lemma compare_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (hn : n ≠ 0) (b : M) :
    (n : ℂ) • b = (n : ℂ)⁻¹ • b ↔ n = 1 ∨ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · exact Or.inr hb
    left
    have he : (n : ℂ) = (n : ℂ)⁻¹ := by
      have hz : ((n : ℂ) - (n : ℂ)⁻¹) • b = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)
    have hs : (n : ℂ) * (n : ℂ) = 1 :=
      (congrArg (fun z : ℂ => z * n) he).trans (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn))
    have hnat : n * n = 1 := by exact_mod_cast hs
    exact Nat.eq_one_of_dvd_one ⟨n, hnat.symm⟩
  · rintro (rfl | rfl) <;> simp

end DescentXi

theorem descentXi : DescentXiStatement := by
  intro hc hf F _ _ V S P i H q hq D R I G _ _ _ _ U C L T
  obtain ⟨e⟩ := fixed_equiv T
  obtain ⟨k⟩ := (hf hc H q hq C L).2.1
  have he := e.trans k
  refine ⟨⟨he⟩, fun hell hgood => ?_⟩
  have : Nonempty (H.fix q) :=
    ⟨⟨1, by simp [Chambers.fix, Chambers.Aligned, Chambers.Carries, Intertwines]⟩⟩
  let m := Nat.card (H.fix q)
  have hm : m ≠ 0 := Nat.card_pos.ne'
  have h : D.auxiliary R = (m : ℂ) • base D := by
    rw [System.Parameters.CentralizerData.auxiliary, ite_eq_left ⟨hell, hgood⟩,
      System.Parameters.CentralizerData.evaluate, Input.CentralizerModel.factor,
      Nat.card_congr he, base, mul_assoc]
    exact mul_smul (m : ℂ) ((D.model.ambient.tau : ℂ) * (D.model.central.tau : ℂ)⁻¹)
      (D.stableUnipotent.comp (D.descent.comp (S.input i.val).stable.classOf))
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h, smul_smul, sq, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), mul_one]
  · rw [h]
    exact compare_smul m hm _
  · intro f
    rw [h, LinearMap.smul_apply]
    exact compare_smul m hm (base D f)

end Langlands.Stabilization.Descent
