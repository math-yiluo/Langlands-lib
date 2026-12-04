import Langlands.Covering.KazhdanPatterson.KPMilnorKernelStatement
import Langlands.Covering.KazhdanPatterson.MatsumotoLifts
import Langlands.Covering.KazhdanPatterson.TypeASteinbergKernel

/-!
# Matsumoto's kernel theorem for `SL_{r+3}` over an infinite field

This file proves `KPMilnorKernelStatement`: for an infinite field `F`, the kernel of the type A
Steinberg projection onto `SL_{r+3}(F)` is central and is identified with Milnor's `K₂(F)`,
the simple-root torus defects corresponding to the symbols.

By `TypeAKernel.hasMatsumotoKernel_of_injective` and `TypeAKernel.kernelMap_injective_of` it
suffices to map the Steinberg group to a group `E` containing a copy of `MilnorK2 F` so that the
defect `h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` goes to the copy of `{a, b}`. The group `E` is
Matsumoto's extension `Matsumoto.MSet.ext c (r + 2)` built from the universal symbol
`c = MilnorK2.symbol F`; the homomorphism sends the root generators to the lifts
`Matsumoto.rootLift`, which satisfy the Steinberg relations because `F` has an element other
than `0` and `1`. The image of the defect is computed through the projection `Ψ`: the torus
elements map to elements `lamE k` with `k` in the torus extension over the corresponding
diagonal matrices. By `commutator_tor₀₂_tor₀₁`, `Φ(d(a, b))⁻¹` is the commutator
`[Φ(h_{13}(b)), Φ(h_{12}(a))]`, which is `lamE (ofA (kappa c ...))`, and `kappa_tor` evaluates
this pairing as `c(a, b)`. Hence `Φ(d(a, b)) = lamE (ofA (-c(a, b)))`, and the copy `iota` of
`K₂` carries the same inversion: `iota z = lamE (ofA (-z))`.

The torus extension uses the strict-index variant of the cocycle of Milnor, *Introduction to
Algebraic K-Theory*, §12 (printed p. 109). For the diagonals of `h_{13}(b)` and `h_{12}(a)`,
Milnor's Lemma 12.1 gives the commutator `c(b, a)`; the strict-index pairing is its inverse
`c(a, b)` (`Matsumoto.kappa_eq_neg_sum`). Only the injectivity of `iota` enters the argument.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne KTheory Matsumoto Matsumoto.MSet Matsumoto.TorusExt TypeAFamily
  TypeAKernel
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix.SpecialLinearGroup (toGL)
open scoped commutatorElement

universe u v

namespace MatsumotoKernel

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] (c : SteinbergSymbol F A) {m : ℕ}

theorem typeARootPoint_weylWord (α : TypeARoot (m + 1)) (a : Fˣ) :
    (typeASteinbergData m).weylWord (typeARootPoint (F := F)) α a =
      rootWeylMatrix α.val.1 α.val.2 α.property a := by
  simp only [SteinbergPresentationData.weylWord, typeARootPoint, rootWeylMatrix, mul_assoc,
    Units.val_inv_eq_inv_val]
  rfl

/-- The image of the torus element `h_{ij}(a)` in `GL_{m+1}(F)`. -/
theorem tor_rootGL {i j : Fin (m + 1)} (hij : i ≠ j) (a : Fˣ) :
    tor (rootGL (F := F)) i j a =
      diagonalUnits (fun k => if k = i then a else if k = j then a⁻¹ else 1) := by
  rw [tor_of_ne hij, show (rootGL (F := F)) = fun α t => toGL (typeARootPoint α t) from rfl,
    ← SteinbergPresentationData.map_torusWord, SteinbergPresentationData.torusWord,
    typeARootPoint_weylWord, typeARootPoint_weylWord]
  exact toGL_rootWeylMatrix_mul_negOne i j hij a

theorem tor_rootLift_eq {i j : Fin (m + 1)} (hij : i ≠ j) (a : Fˣ) :
    ∃ k : TorusExt c (m + 1),
      k.d = (fun l => if l = i then a else if l = j then a⁻¹ else 1) ∧
        tor (rootLift c) i j a = lamE k := by
  have hψ : psi c m (tor (rootLift c) i j a) =
      diagonalUnits (fun l => if l = i then a else if l = j then a⁻¹ else 1) := by
    rw [map_tor, show (fun α s => psi c m (rootLift c α s)) = rootGL from
      funext fun α => funext fun s => psi_rootLift α s, tor_rootGL hij]
  obtain ⟨k, hk, he⟩ := eq_lamP_of_psi_diag (tor (rootLift c) i j a).2 _ hψ
  exact ⟨k, hk, Subtype.ext he⟩

/-- The torus extension acting on the left, as a homomorphism to the extension group. -/
def lamHom : TorusExt c (m + 1) →* ext c m where
  toFun := lamE
  map_one' := by
    apply Subtype.ext
    ext1 x
    exact lam_one x
  map_mul' := lamE_mul

theorem lamHom_apply (k : TorusExt c (m + 1)) : lamHom c k = lamE k := rfl

variable (r : ℕ)

/-- Matsumoto's homomorphism from the Steinberg group to the extension group. -/
def hom {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : TypeASteinbergGroup (r + 2) F →* ext c (r + 2) :=
  SteinbergGroup.evaluate (typeASteinbergData (r + 2)) (rootLift c)
    (TypeALifting.satisfiesSteinbergRelations rootLift_liftData (by omega) hs0 hs1)

theorem hom_tor {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (i j : Fin (r + 3)) (a : Fˣ) :
    hom c r hs0 hs1 (tor (gen F (r + 2)) i j a) = tor (rootLift c) i j a := by
  rw [map_tor]
  congr 1

/-- The pairing of the diagonal parts of `h_{13}(u)` and `h_{12}(v)` is `c(v, u)`. Milnor's
Lemma 12.1, for his weak-index cocycle, gives the inverse `c(u, v)` on these diagonals. -/
theorem kappa_tor (u v : Fˣ) :
    kappa c (fun l : Fin (r + 3) => if l = p₀ r then u else if l = p₂ r then u⁻¹ else 1)
      (fun l => if l = p₀ r then v else if l = p₁ r then v⁻¹ else 1) = sy c v u := by
  have e₂ : (fun l : Fin (r + 3) => if l = p₀ r then v else if l = p₁ r then v⁻¹ else 1) =
      dpair (0 : Fin (r + 2)) v := by
    funext l
    simp only [dpair]
    rfl
  rw [kappa, e₂, beta_dpair_right, beta_dpair_left]
  have h₁ : (Fin.succ (0 : Fin (r + 2)) : Fin (r + 3)) = p₁ r := rfl
  have h₀ : (Fin.castSucc (0 : Fin (r + 2)) : Fin (r + 3)) = p₀ r := rfl
  rw [h₁, h₀]
  simp only [ite_true, (p₀_ne_p₁ r).symm, p₁_ne_p₂ r, ite_false, sy_one_left, neg_neg, zero_sub]

/-- The image of the defect `d(a, b) = h_{12}(a) h_{12}(b) h_{12}(ab)⁻¹` is `lamE (ofA (-c(a, b)))`:
its inverse is the commutator of the images of `h_{13}(b)` and `h_{12}(a)`, which is
`lamE (ofA c(a, b))` by `kappa_tor`. -/
theorem hom_d {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (a b : Fˣ) :
    hom c r hs0 hs1 (d F r a b) = lamE (ofA (-sy c a b)) := by
  have h := commutator_tor₀₂_tor₀₁ (F := F) (r := r) b a
  have h' := congrArg (hom c r hs0 hs1) h
  rw [map_commutatorElement, hom_tor, hom_tor, map_inv] at h'
  obtain ⟨k₁, hk₁, e₁⟩ := tor_rootLift_eq c (p₀_ne_p₂ r) b
  obtain ⟨k₂, hk₂, e₂⟩ := tor_rootLift_eq c (p₀_ne_p₁ r) a
  rw [e₁, e₂, ← lamHom_apply, ← lamHom_apply, ← map_commutatorElement,
    TorusExt.commutatorElement_eq, hk₁, hk₂, kappa_tor, lamHom_apply] at h'
  rw [← inv_inv (hom c r hs0 hs1 (d F r a b)), ← h', ← lamHom_apply, ← lamHom_apply, ← map_inv]
  congr 1
  rw [ofA_inv]

section Final

variable {F : Type u} [Field F] (r : ℕ)

/-- The copy `z ↦ lamE (ofA (-z))` of Milnor's `K₂` in the extension group of the universal
symbol; it sends `{a, b}` to `lamE (ofA (-c(a, b)))`, the image of the defect (`hom_d`). -/
def iota : MilnorK2 F →* ext (MilnorK2.symbol F) (r + 2) where
  toFun z := lamE (ofA (-(Additive.ofMul z)))
  map_one' := by rw [ofMul_one, neg_zero, ofA_zero, ← lamHom_apply, map_one]
  map_mul' z w := by rw [ofMul_mul, neg_add, ofA_add, lamE_mul]

theorem iota_injective : Function.Injective (iota (F := F) r) := by
  intro z w h
  have h' : lamP (c := MilnorK2.symbol F) (m := r + 2) (ofA (-(Additive.ofMul z))) =
      lamP (ofA (-(Additive.ofMul w))) := congrArg Subtype.val h
  have := lamP_ofA_injective h'
  simpa using this

theorem hom_d_eq_iota {s : F} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (a b : Fˣ) :
    hom (MilnorK2.symbol F) r hs0 hs1 (d F r a b) = iota r (MilnorK2.symbol F a b) := by
  rw [hom_d]
  rfl

end Final

end MatsumotoKernel

open MatsumotoKernel in
/-- **Matsumoto's theorem** for `SL_{r+3}` over an infinite field: the kernel of the type A
Steinberg projection is central and is identified with `MilnorK2 F`, the simple-root torus
defects corresponding to the symbols. -/
theorem kpMilnorKernel : KPMilnorKernelStatement.{u} := by
  intro F _ _ r
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
  have hs0 : s ≠ 0 := fun h => hs (by simp [h])
  have hs1 : s ≠ 1 := fun h => hs (by simp [h])
  exact hasMatsumotoKernel_of_injective (kernelMap_injective_of
    (hom (MilnorK2.symbol F) r hs0 hs1) (iota r) (iota_injective r) (hom_d_eq_iota r hs0 hs1))

end Langlands.KazhdanPatterson
