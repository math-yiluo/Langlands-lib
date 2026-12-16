import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentWedgeFunctional
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairedCharacterCoordinates
import Langlands.Representation.Archimedean.ComplexStandardCentralCharacter
import Langlands.Representation.Archimedean.GLBurnside

/-! # Central support of exterior translations at two interleaved strings -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.RealReductive Langlands.Algebra
open Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open LieEnvelopingEquiv (enveloping)
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  (π : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- Images of the ordinary matrix units in the complexified real Lie algebra. -/
def realUnits (a b : Fin n) : Module.End ℂ W :=
  π ((realOrdinaryLieMatrix n).symm (Matrix.single a b 1))

theorem realUnits_matrixAction : MatrixAction (realUnits π) := by
  intro a b i j w
  have h := GLReynolds.isGlFamily_famOf (π.comp (realOrdinaryLieMatrix n).symm.toLieHom) a b i j
  change realUnits π a b * realUnits π i j - realUnits π i j * realUnits π a b =
    (if b = i then realUnits π a j else 0) - (if j = a then realUnits π i b else 0) at h
  have he := DFunLike.congr_fun h w
  simp only [LinearMap.sub_apply,Module.End.mul_apply,eq_comm (a := j) (b := a)] at he
  rw [sub_eq_iff_eq_add.mp he]
  split_ifs <;> (try simp only [LinearMap.zero_apply]) <;> abel

/-- Existence of an eigenfunctional with normalized exponents `lam`. -/
def NormalizedFunctional (lam : Fin n → ℂ) : Prop :=
  HasFunctional (realUnits π) (fun a => lam a + rho n a)

variable {π}

theorem NormalizedFunctional.support {lam : Fin n → ℂ} (h : NormalizedFunctional π lam)
    (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (z : (glReal n).envelopingCenter) (hz : realPairedNormalizedCharacter σ hσ lam z = 1) :
    ∃ w, lift ℂ π z.val w ≠ 0 := by
  obtain ⟨p,hp,hd,hu⟩ := h
  let A := (lift ℂ π).comp (enveloping (realOrdinaryLieMatrix n)).symm.toAlgHom
  have ha (a b : Fin n) : A (VermaGL.unitU n a b) = realUnits π a b := by
    change lift ℂ π ((enveloping (realOrdinaryLieMatrix n)).symm (ι ℂ (Matrix.single a b 1))) = _
    have he : (enveloping (realOrdinaryLieMatrix n)).symm (ι ℂ (Matrix.single a b 1)) =
        ι ℂ ((realOrdinaryLieMatrix n).symm (Matrix.single a b 1)) := by
      apply (enveloping (realOrdinaryLieMatrix n)).injective
      rw [AlgEquiv.apply_symm_apply,LieEnvelopingEquiv.enveloping_generator,LieEquiv.apply_symm_apply]
    rw [he,lift_ι_apply]
    rfl
  have haz : A (realOrdinaryMatrixCenter n z).val = lift ℂ π z.val := by
    change lift ℂ π ((enveloping (realOrdinaryLieMatrix n)).symm
      (enveloping (realOrdinaryLieMatrix n) z.val)) = _
    rw [AlgEquiv.symm_apply_apply]
  obtain ⟨w,hw⟩ : ∃ w, p w ≠ 0 := by
    by_contra! hh
    exact hp (LinearMap.ext hh)
  have h := VermaShifted.character_apply_functional n (fun a => lam a + rho n a) A p
    (fun i j hij w => by rw [ha]; exact hu i j hij w) (fun i w => by rw [ha]; exact hd i w)
    (realOrdinaryMatrixCenter n z) w
  rw [realPairedCharacterCoordinates σ hσ lam z] at hz
  rw [haz,hz,one_mul] at h
  exact ⟨w,fun e => hw (h.symm.trans ((congrArg p e).trans (map_zero p)))⟩

/-- Two ascending strings, starting at `u` and `v`, with the upper member of each
pair first. -/
def interleaved (n : ℕ) (u v : ℂ) (a : Fin n) : ℂ :=
  (if a.val % 2 = 0 then u else v) + ((a.val / 2 : ℕ) : ℂ)

/-- Enumerate the even positions from right to left. -/
def evens (hn : n = 2*r) (j : Fin r) : Fin n := ⟨2 * (r - 1 - j.val),by omega⟩

theorem evens_strictAnti (hn : n = 2*r) : StrictAnti (evens hn) := by
  intro i j hij
  simp only [evens,Fin.mk_lt_mk]
  omega

theorem mem_evens (hn : n = 2*r) (i : Fin n) : (∃ j, evens hn j = i) ↔ i.val % 2 = 0 := by
  constructor
  · rintro ⟨j,rfl⟩
    simp [evens]
  · intro hi
    refine ⟨⟨r - 1 - i.val / 2,by omega⟩, Fin.ext ?_⟩
    simp only [evens]
    omega

theorem interleaved_admissible (hn : n = 2*r) {u v : ℂ} (huv : v.re < u.re) :
    Admissible (-(fun a => interleaved n u v a + rho n a)) (evens hn) := by
  intro j i hi
  let k := evens hn j
  have hk : k.val % 2 = 0 := (mem_evens hn k).mp ⟨j,rfl⟩
  have hi' : i.val < k.val := hi
  have hlt : (((i.val / 2 : ℕ) : ℝ) + 1) ≤ ((k.val / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show i.val / 2 + 1 ≤ k.val / 2 by omega)
  let d := gap (-(fun a => interleaved n u v a + rho n a)) k i + if ∃ l, evens hn l = i then 1 else 0
  have hpos : 0 < d.re := by
    simp only [d,gap,Pi.neg_apply,interleaved,rho,mem_evens hn,hk,↓reduceIte]
    split <;> simp <;> linarith
  exact ⟨fun h => by rw [show d = 0 from h,Complex.zero_re] at hpos; exact lt_irrefl _ hpos,
    fun h => by have he := congrArg Complex.re (show d + 1 = 0 from h); simp at he; linarith⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {τ : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y}

theorem HasFunctional.pull {E : Fin n → Fin n → Module.End ℂ W}
    {F : Fin n → Fin n → Module.End ℂ Y} {β : Fin n → ℂ} (h : HasFunctional E β)
    (T : Y →ₗ[ℂ] W) (hs : Function.Surjective T)
    (ht : ∀ a b y, T (F a b y) = E a b (T y)) : HasFunctional F β := by
  obtain ⟨p,hp,hd,hu⟩ := h
  refine ⟨p.comp T,?_,fun a y => ?_,fun a b hab y => ?_⟩
  · intro he
    apply hp
    apply LinearMap.ext
    intro w
    obtain ⟨y,rfl⟩ := hs w
    exact DFunLike.congr_fun he y
  · rw [LinearMap.comp_apply,ht,hd,LinearMap.comp_apply]
  · rw [LinearMap.comp_apply,ht,hu a b hab]

theorem NormalizedFunctional.interleaved_shift {u v : ℂ} (h : NormalizedFunctional π (interleaved n u v))
    (hn : n = 2*r) (huv : v.re < u.re) (c : ℂ) (T : Y →ₗ[ℂ] W ⊗[ℂ] Module.Dual ℂ (Wedge n r))
    (hs : Function.Surjective T)
    (ht : ∀ a b y, T (realUnits τ a b y) = tensorAction (realUnits π) (shiftedWedge n r c) a b (T y)) :
    NormalizedFunctional τ (interleaved n (u - 1 + c) (v + c)) := by
  have h' := realSegmentWedgeFunctional n r W (realUnits π) _ (evens hn) c (realUnits_matrixAction π)
    h (evens_strictAnti hn) (interleaved_admissible hn huv)
  have he : (fun a => interleaved n u v a + rho n a - (if ∃ j, evens hn j = a then 1 else 0) + c) =
      fun a => interleaved n (u - 1 + c) (v + c) a + rho n a := by
    funext a
    simp only [mem_evens hn,interleaved]
    split <;> abel
  rw [he] at h'
  exact h'.pull T hs ht

/-- The central support condition for translation at a two-string parameter. -/
def RealSegmentWedgeSupport : Prop :=
  ∀ (n r : ℕ) (W Y : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (π : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (u v c : ℂ) (T : Y →ₗ[ℂ] W ⊗[ℂ] Module.Dual ℂ (Wedge n r)),
    n = 2*r → v.re < u.re → NormalizedFunctional π (interleaved n u v) →
    Function.Surjective T →
    (∀ a b y, T (realUnits τ a b y) = tensorAction (realUnits π) (shiftedWedge n r c) a b (T y)) →
    ∀ (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) (z : (glReal n).envelopingCenter),
      realPairedNormalizedCharacter σ hσ (interleaved n (u - 1 + c) (v + c)) z = 1 →
      ∃ y, lift ℂ τ z.val y ≠ 0

theorem realSegmentWedgeSupport : RealSegmentWedgeSupport := by
  intro n r W Y _ _ _ _ π τ u v c T hn huv h hs ht
  exact (h.interleaved_shift hn huv c T hs ht).support

#check RealSegmentWedgeSupport
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
