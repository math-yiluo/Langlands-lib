import Langlands.Ngo.CameralTransferRegular
import Langlands.Ngo.ToralCoverFreeProof
import Langlands.Ngo.ToralRegularPointsProof
import Langlands.Ngo.ToralTransferProof
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Split cameral transfer on the ambient regular locus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.GroupScheme
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo
namespace Cameral

/-- The Chinese remainder map is an isomorphism if the two free ranks agree,
even over a possibly nonreduced test ring. -/
private theorem tensor_crt {R S B A : Type u} [CommRing R] [CommRing S] [CommRing B]
    [CommRing A] [Algebra R B] [Algebra S B] [Algebra R A] [Algebra S A]
    {n m : ℕ} (b : Module.Basis (Fin n) R B) (c : Module.Basis (Fin m) S B)
    {D : Type*} [Finite D] (hd : n = Nat.card D * m)
    (f : D → (B ⊗[R] A →+* B ⊗[S] A))
    (ha : ∀ i (a : A), f i (1 ⊗ₜ[R] a) = 1 ⊗ₜ[S] a)
    (hs : ∀ i, Function.Surjective (f i))
    (hp : Pairwise fun i j => IsCoprime (RingHom.ker (f i)) (RingHom.ker (f j))) :
    Function.Bijective (fun r i => f i r) := by
  classical
  have surj : Function.Surjective (fun r i => f i r) := by
    intro y
    choose x hx using fun i => hs i (y i)
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => RingHom.ker (f i)) hp x
    refine ⟨r, funext fun i => ?_⟩
    have he : f i (r - x i) = 0 := hr i
    rw [map_sub, hx] at he
    exact sub_eq_zero.mp he
  refine ⟨?_, surj⟩
  let := Fintype.ofFinite D
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := B) (B := A)
  let := Algebra.TensorProduct.rightAlgebra (R := S) (A := B) (B := A)
  let b' := (b.baseChange A).map (Algebra.TensorProduct.commRight R A B).toLinearEquiv
  let c' := (c.baseChange A).map (Algebra.TensorProduct.commRight S A B).toLinearEquiv
  let := Module.Free.of_basis b'
  let := Module.Finite.of_basis b'
  obtain ⟨e⟩ : Nonempty (Fin n ≃ D × Fin m) := Finite.card_eq.mp (by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, hd])
  let E := b'.equiv (Pi.basis fun _ : D => c') (e.trans (Equiv.sigmaEquivProd D (Fin m)).symm)
  let F : D → (B ⊗[R] A →ₐ[A] B ⊗[S] A) := fun i => { f i with commutes' := ha i }
  let L := LinearMap.pi fun i => (F i).toLinearMap
  have hinj := Module.End.injective_of_surjective A _
    (f := E.symm.toLinearMap.comp L) (E.symm.surjective.comp surj)
  exact fun _ _ h => hinj (congrArg E.symm h)

private theorem eq_of_ker_le {R S K : Type u} [CommRing R] [CommRing S] [Field K]
    (f : R →+* S) (x : R →+* K) (hx : RingHom.ker f ≤ RingHom.ker x)
    (t a : R) (he : f t = f a) : x t = x a := by
  have hz : x (t - a) = 0 := hx (RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self]))
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

private theorem coprime_of_disjoint {R : Type u} [CommRing R] {I J : Ideal R}
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (x : R →+* K),
      I ≤ RingHom.ker x → J ≤ RingHom.ker x → False) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field M
  let K := AlgebraicClosure (R ⧸ M)
  let x : R →+* K := (algebraMap (R ⧸ M) K).comp (Ideal.Quotient.mk M)
  have hx : M ≤ RingHom.ker x := by
    intro t ht
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  exact h K x (le_sup_left.trans (hle.trans hx)) (le_sup_right.trans (hle.trans hx))

variable {k : Type u} [Field k] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}
  (h : IsRootSubdatum G H) (A : Test k H)

/-- Coordinate of the ambient algebra obtained by moving the smaller cover by `w`. -/
private def coord (w : G.weylGroup) :
    coverRing k G ((transferTest k h).obj A) →+* coverRing k H A :=
  (transferRing h A).comp (FixedWeil.act (toralInvariantAction k G)
    ((transferTest k h).obj A) w⁻¹).toRingHom

private theorem coord_tmul (w : G.weylGroup) (t : toralAlgebra k X) (a : A) :
    coord h A w (t ⊗ₜ[toralInvariants k G] (show (transferTest k h).obj A from a)) =
      toralAction k G w⁻¹ t ⊗ₜ[toralInvariants k H] a := rfl

private theorem coord_surjective (w : G.weylGroup) : Function.Surjective (coord h A w) := by
  intro s
  induction s using TensorProduct.inductionOn with
  | tmul t a =>
    refine ⟨toralAction k G w t ⊗ₜ[toralInvariants k G] (show (transferTest k h).obj A from a), ?_⟩
    rw [coord_tmul, ← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  | add s t hs ht =>
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact ⟨x + y, (coord h A w).map_add x y⟩

private theorem coord_scalar (w : G.weylGroup) (a : A) :
    coord h A w (1 ⊗ₜ[toralInvariants k G] (show (transferTest k h).obj A from a)) =
      1 ⊗ₜ[toralInvariants k H] a := by
  rw [coord_tmul, map_one]

/-- If a field point factors through a coordinate, the translated toral point
lies above the given point of the smaller quotient. -/
private theorem coord_base {K : Type u} [Field K]
    (x : coverRing k G ((transferTest k h).obj A) →+* K) (w : G.weylGroup)
    (hx : RingHom.ker (coord h A w) ≤ RingHom.ker x) (r : toralInvariants k H) :
    toralPoint x (toralAction k G w r.val) =
      x (1 ⊗ₜ[toralInvariants k G] (show (transferTest k h).obj A from
        algebraMap (toralInvariants k H) A r)) := by
  let t := toralAction k G w r.val ⊗ₜ[toralInvariants k G] (1 : (transferTest k h).obj A)
  let a := (1 : toralAlgebra k X) ⊗ₜ[toralInvariants k G] (show (transferTest k h).obj A from
    algebraMap (toralInvariants k H) A r)
  have he : coord h A w t = coord h A w a := by
    dsimp only [t, a]
    rw [coord_tmul, coord_scalar, ← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := toralInvariants k H) (A := toralAlgebra k X) (B := A)) r
  exact eq_of_ker_le _ _ hx t a he

variable [Finite I] [Finite J] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [G.IsReduced] [H.IsReduced] {b : G.Base} {c : H.Base}

omit [H.IsReduced] in
private theorem transfer_unit (hg : GoodCharacteristic k b) (hr : AmbientRegular h A) :
    IsUnit (algebraMap (toralInvariants k H) A (rootDiscriminant k H)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have := (weylOrderUnit k I X Y G b hg).1
  obtain ⟨S, hS⟩ := (complementaryRoots.{v,w,u,z,u} I J X Y G H h).2.1
  obtain ⟨i, _, _, _, hf⟩ := toralTransferFinite k X Y I J G H h
  obtain ⟨r, _, he⟩ := hf S hS
  change IsUnit (algebraMap (toralInvariants k H) A
    (Subalgebra.inclusion i (rootDiscriminant k G))) at hr
  rw [he, map_mul, map_mul] at hr
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hr)

/-- Two translates through the same geometric point must represent the same coset.
Transitivity for `H` gives a translating element, and freeness for `G`
identifies it. -/
private theorem coset_eq (hg : GoodCharacteristic k b) (hh : GoodCharacteristic k c)
    (hr : AmbientRegular h A)
    (hu : IsUnit (algebraMap (toralInvariants k H) A (rootDiscriminant k H)))
    {K : Type u} [Field K] [IsSepClosed K]
    (x : coverRing k G ((transferTest k h).obj A) →+* K) (w v : G.weylGroup)
    (hw : RingHom.ker (coord h A w) ≤ RingHom.ker x)
    (hv : RingHom.ker (coord h A v) ≤ RingHom.ker x) :
    w⁻¹ * v ∈ (weylInclusion h).range := by
  let := ((toralPoint x).comp (algebraMap k (toralAlgebra k X))).toAlgebra
  let y : toralAlgebra k X →ₐ[k] K := { toralPoint x with commutes' := fun _ => rfl }
  let z (g : G.weylGroup) := y.comp (toralAction k G g)
  let a := (z w).comp (toralInvariants k H).val
  let p := y.comp (toralInvariants k G).val
  let l := x.comp (Algebra.TensorProduct.includeRight (R := toralInvariants k G)
    (A := toralAlgebra k X) (B := (transferTest k h).obj A)).toRingHom
  have ha : a (rootDiscriminant k H) ≠ 0 := by
    exact (coord_base h A x w hw _).trans_ne (hu.map (show A →+* K from l)).ne_zero
  have hp : p (rootDiscriminant k G) ≠ 0 := by
    exact (toralPoint_base x _).trans_ne (IsUnit.map l hr).ne_zero
  have hz (g : G.weylGroup) : (z g).comp (toralInvariants k G).val = p :=
    AlgHom.ext fun r => congrArg y (r.property g)
  have hv' : (z v).comp (toralInvariants k H).val = a :=
    AlgHom.ext fun r => (coord_base h A x v hv r).trans (coord_base h A x w hw r).symm
  obtain ⟨d, hd, _⟩ := (toralRegularPoints k J X Y H c hh K a ha).2 (z w) (z v) rfl hv'
  have he : y.comp (toralAction k G (w * weylInclusion h d)) = z v := by
    rw [map_mul, transfer_action]
    exact hd
  have eq := ((toralRegularPoints k I X Y G b hg K p hp).2 y (z v) rfl (hz v)).unique he rfl
  exact ⟨d, by rw [← eq, inv_mul_cancel_left]⟩

private theorem coord_coprime (hg : GoodCharacteristic k b) (hh : GoodCharacteristic k c)
    (hr : AmbientRegular h A)
    (hu : IsUnit (algebraMap (toralInvariants k H) A (rootDiscriminant k H)))
    (w v : G.weylGroup) (hne : w⁻¹ * v ∉ (weylInclusion h).range) :
    IsCoprime (RingHom.ker (coord h A w)) (RingHom.ker (coord h A v)) := by
  apply coprime_of_disjoint
  intro K _ _ x hw hv
  exact hne (coset_eq h A hg hh hr hu x w v hw hv)

/-- The ambient cameral algebra splits as a product indexed by the left cosets. -/
private theorem coord_bijective (hg : GoodCharacteristic k b) (hh : GoodCharacteristic k c)
    (hr : AmbientRegular h A)
    (hu : IsUnit (algebraMap (toralInvariants k H) A (rootDiscriminant k H))) :
    Function.Bijective (fun t (i : G.weylGroup ⧸ (weylInclusion h).range) =>
      coord h A i.out t) := by
  have := (weylOrderUnit k I X Y G b hg).1
  have := (weylOrderUnit k J X Y H c hh).1
  obtain ⟨e⟩ := toralCoverFree k I X Y G b hg
  obtain ⟨f⟩ := toralCoverFree k J X Y H c hh
  have hd : Nat.card G.weylGroup =
      Nat.card (G.weylGroup ⧸ (weylInclusion h).range) * Nat.card H.weylGroup := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (weylInclusion h).range,
      Nat.card_congr (MonoidHom.ofInjective (weylInclusion_injective h)).toEquiv]
  let := transferAlgebra k h
  let : Algebra (toralInvariants k G) A :=
    Algebra.compHom A (algebraMap (toralInvariants k G) (toralInvariants k H))
  refine tensor_crt (A := A) e f hd (fun i => coord h A i.out)
    (fun i => coord_scalar h A i.out) (fun i => coord_surjective h A i.out) ?_
  intro i j hij
  refine coord_coprime h A hg hh hr hu _ _ (fun he => hij ?_)
  exact (QuotientGroup.out_eq' i).symm.trans ((QuotientGroup.eq.mpr he).trans
    (QuotientGroup.out_eq' j))

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Interpolate the character values at coset representatives. The compatibility
with the subgroup makes the interpolation formula hold at every group element. -/
private theorem lift_character {W V : Type*} [Group W] [Group V]
    {R S : Type u} [CommRing R] [CommRing S] (i : V →* W) (σ : W →* (X ≃ₗ[ℤ] X))
    (f : W → R →+* S) (j : V → S →+* S) (ρ : W → R →+* R) (q : R →+* S)
    (h1 : ∀ t, f 1 t = q t) (hg : ∀ w g t, f w (ρ g t) = f (g⁻¹ * w) t)
    (hf : ∀ w d t, f (w * i d) t = j d⁻¹ (f w t))
    (hb : Function.Bijective (fun t (p : W ⧸ i.range) => f p.out t))
    (χ : Multiplicative X →* Sˣ)
    (hχ : ∀ d x, (χ (.ofAdd (σ (i d) x)) : S) = j d (χ (.ofAdd x))) :
    ∃ b : Multiplicative X →* Rˣ,
      (∀ g x, (b (.ofAdd (σ g x)) : R) = ρ g (b (.ofAdd x))) ∧
      ∀ x, q (b x) = (χ x : S) := by
  let a := (Units.coeHom S).comp χ
  have ha (d : V) (x : X) : a (.ofAdd (σ (i d) x)) = j d (a (.ofAdd x)) := hχ d x
  choose r hr using fun x : X => hb.2 (fun p => a (.ofAdd (σ p.out⁻¹ x)))
  have key (w : W) (x : X) : f w (r x) = a (.ofAdd (σ w⁻¹ x)) := by
    let p : W ⧸ i.range := w
    obtain ⟨d, hd⟩ := QuotientGroup.eq.mp (show (p.out : W ⧸ i.range) = (w : W ⧸ i.range)
      from QuotientGroup.out_eq' p)
    have he : p.out * i d = w := by rw [hd, mul_inv_cancel_left]
    have hx : f p.out (r x) = a (.ofAdd (σ p.out⁻¹ x)) := congrFun (hr x) p
    rw [← he, hf, hx, mul_inv_rev, ← map_inv, map_mul, LinearEquiv.mul_apply, ha]
  let b' : Multiplicative X →* R :=
    { toFun := fun x => r x.toAdd
      map_one' := by
        apply hb.1
        funext p
        change f p.out (r 0) = f p.out 1
        rw [key, map_zero, map_one]
        exact map_one a
      map_mul' := by
        intro x y
        apply hb.1
        funext p
        change f p.out (r (x.toAdd + y.toAdd)) = f p.out (r x.toAdd * r y.toAdd)
        rw [key, map_mul, key, key, map_add]
        exact map_mul a (.ofAdd _) (.ofAdd _) }
  refine ⟨b'.toHomUnits, ?_, ?_⟩
  · intro g x
    apply hb.1
    funext p
    change f p.out (r (σ g x)) = f p.out (ρ g (r x))
    rw [hg, key, key, mul_inv_rev, inv_inv, map_mul, LinearEquiv.mul_apply]
  · intro x
    change q (r x.toAdd) = a x
    rw [← h1, key, inv_one, map_one]
    rfl

section Action

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {W : Type*} [Group W] (ρ : W →* (B →ₐ[R] B)) (D : CommAlgCat.{u} (CommRingCat.of R))

private theorem act_one (t : B ⊗[R] D) : FixedWeil.act ρ D 1 t = t := by
  unfold FixedWeil.act
  rw [map_one]
  exact AlgHom.congr_fun (Algebra.TensorProduct.map_id (R := R) (S := R) (A := B) (B := D)) t

private theorem act_mul (g g' : W) (t : B ⊗[R] D) :
    FixedWeil.act ρ D (g * g') t = FixedWeil.act ρ D g (FixedWeil.act ρ D g' t) := by
  unfold FixedWeil.act
  rw [map_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

end Action

section Interpolation

omit [Finite I] [Finite J] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [G.IsReduced] [H.IsReduced]

private theorem coord_one (t : coverRing k G ((transferTest k h).obj A)) :
    coord h A 1 t = transferRing h A t := by
  change transferRing h A (FixedWeil.act (toralInvariantAction k G) _ (1 : G.weylGroup)⁻¹ t) = _
  rw [inv_one, act_one]

private theorem coord_subgroup (w : G.weylGroup) (d : H.weylGroup)
    (t : coverRing k G ((transferTest k h).obj A)) :
    coord h A (w * weylInclusion h d) t =
      FixedWeil.act (toralInvariantAction k H) A d⁻¹ (coord h A w t) := by
  change transferRing h A (FixedWeil.act (toralInvariantAction k G) _
    (w * weylInclusion h d)⁻¹ t) = _
  rw [mul_inv_rev, ← map_inv, act_mul, transferRing_act]
  rfl

private theorem coord_act (w g : G.weylGroup) (t : coverRing k G ((transferTest k h).obj A)) :
    coord h A w (FixedWeil.act (toralInvariantAction k G) _ g t) = coord h A (g⁻¹ * w) t := by
  change _ = transferRing h A (FixedWeil.act (toralInvariantAction k G) _ (g⁻¹ * w)⁻¹ t)
  rw [mul_inv_rev, inv_inv, act_mul]
  rfl

private theorem coord_point (a : fixedPoints k G ((transferTest k h).obj A))
    (w : G.weylGroup) (x : X) :
    coord h A w (a.val (.ofAdd x)) =
      ((transferPoints h A a).val (.ofAdd (Local.characterAction G w⁻¹ x)) : coverRing k H A) := by
  change _ = transferRing h A (a.val (.ofAdd (Local.characterAction G w⁻¹ x)))
  rw [a.property w⁻¹ x]
  rfl

private theorem transfer_injective (hb : Function.Injective
    (fun t (i : G.weylGroup ⧸ (weylInclusion h).range) => coord h A i.out t)) :
    Function.Injective (transferPoints h A) := by
  intro a a' he
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply hb
  funext p
  exact (coord_point h A a p.out x.toAdd).trans
    ((congrArg (fun t : fixedPoints k H A =>
      (t.val (.ofAdd (Local.characterAction G p.out⁻¹ x.toAdd)) : coverRing k H A)) he).trans
        (coord_point h A a' p.out x.toAdd).symm)

private theorem transfer_surjective (hb : Function.Bijective
  (fun t (i : G.weylGroup ⧸ (weylInclusion h).range) => coord h A i.out t)) :
  Function.Surjective (transferPoints h A) := by
  intro a
  have ha (d : H.weylGroup) (x : X) :
      (a.val (.ofAdd (Local.characterAction G (weylInclusion h d) x)) : coverRing k H A) =
        FixedWeil.act (toralInvariantAction k H) A d (a.val (.ofAdd x)) := by
    have he : Local.characterAction G (weylInclusion h d) = Local.characterAction H d :=
      weylInclusion_weight h d
    exact congrArg Units.val ((congrArg (fun e : X ≃ₗ[ℤ] X => a.val (.ofAdd (e x))) he).trans
      (a.property d x))
  have lift := lift_character (R := coverRing k G ((transferTest k h).obj A))
    (S := coverRing k H A) (weylInclusion h) (Local.characterAction G) (coord h A)
    (fun d => (FixedWeil.act (toralInvariantAction k H) A d).toRingHom)
    (fun g => (FixedWeil.act (toralInvariantAction k G) ((transferTest k h).obj A) g).toRingHom)
    (transferRing h A) (coord_one h A) (coord_act h A) (coord_subgroup h A) hb a.val ha
  exact lift.elim fun f hf => ⟨⟨f, fun g x => Units.ext (hf.1 g x)⟩,
    Subtype.ext (MonoidHom.ext fun x => Units.ext (hf.2 x))⟩

end Interpolation
end Cameral

/-- On every test over the ambient regular open, restriction is bijective
on equivariant torus points and on the subgroups defined by the root condition. -/
theorem cameralTransferRegular : CameralTransferRegularStatement.{u,v,w,z} := by
  intro k _ I J _ _ X Y _ _ _ _ _ _ G H _ _ h b c hg hh A hr
  have hu := Cameral.transfer_unit h A hg hr
  have hb := Cameral.coord_bijective h A hg hh hr hu
  have hf : Function.Bijective (Cameral.transferPoints h A) :=
    ⟨Cameral.transfer_injective h A hb.1, Cameral.transfer_surjective h A hb⟩
  exact ⟨hu, hf, Cameral.transferRootPoints_bijective h hg A hr hf⟩

end Langlands.Ngo
