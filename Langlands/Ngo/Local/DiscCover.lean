import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.Local.ArcComparison
import Langlands.Ngo.ToralCoverFreeProof
import Langlands.GroupScheme.FixedWeil.CoverMap

/-! # Scalar extension of the cameral cover along a disc -/

noncomputable section
set_option autoImplicit false
universe u v z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Local

section

variable {R R' S B B' : Type*} [CommRing R] [CommRing R'] [CommRing S]
  [CommRing B] [CommRing B'] [Algebra R B] [Algebra R' B'] [Algebra R S] [Algebra R' S]

private def changeCoefficients (i : R →+* R') (f : B →+* B')
    (hi : ∀ r, algebraMap R' S (i r) = algebraMap R S r)
    (hf : ∀ r, f (algebraMap R B r) = algebraMap R' B' (i r)) :
    S ⊗[R] B →ₐ[S] S ⊗[R'] B' := by
  refine AlgHom.liftEquiv R S _ _ {
    toRingHom := Algebra.TensorProduct.includeRight.toRingHom.comp f
    commutes' := ?_ }
  intro r
  change (1 : S) ⊗ₜ[R'] f (algebraMap R B r) = algebraMap R S r ⊗ₜ[R'] (1 : B')
  rw [hf, ← hi, ← Algebra.TensorProduct.algebraMap_apply']
  rfl

private theorem changeCoefficients_tmul (i : R →+* R') (f : B →+* B')
    (hi : ∀ r, algebraMap R' S (i r) = algebraMap R S r)
    (hf : ∀ r, f (algebraMap R B r) = algebraMap R' B' (i r)) (s : S) (x : B) :
    changeCoefficients i f hi hf (s ⊗ₜ[R] x) = s ⊗ₜ[R'] f x := by
  change s • ((1 : S) ⊗ₜ[R'] f x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem bijective_of_bases {n : ℕ}
    (b : Module.Basis (Fin n) R B) (b' : Module.Basis (Fin n) R' B')
    (f : S ⊗[R] B →ₐ[S] S ⊗[R'] B') (hf : Function.Surjective f) :
    Function.Bijective f := by
  let e := (b.baseChange S).equiv (b'.baseChange S) (Equiv.refl _)
  have : Module.Finite S (S ⊗[R'] B') := Module.Finite.of_basis (b'.baseChange S)
  exact OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap f.toLinearMap
    e.injective hf

end

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι : Type v} [Finite ι] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants k P →ₐ[k] PowerSeries K)

/-- Pullback of the original cover without changing the coefficient field first. -/
abbrev discCover :=
  letI := a.toRingHom.toAlgebra
  PowerSeries K ⊗[toralInvariants k P] toralAlgebra k X

def discCoverAction : P.weylGroup →* (discCover a →ₐ[PowerSeries K] discCover a) := by
  letI := a.toRingHom.toAlgebra
  exact FixedWeil.baseAction (PowerSeries K) (toralInvariantAction k P)

/-- Extend the coefficients of a function before pulling it back along the arc. -/
def discCoverMap : discCover a →ₐ[PowerSeries K] cameralAlgebra (extendArc a) := by
  letI := a.toRingHom.toAlgebra
  letI := (extendArc a).toRingHom.toAlgebra
  exact changeCoefficients (invariantScalarMap k K P) (toralScalarMap k K X)
    (extendArc_apply a) (fun _ => rfl)

private theorem discCoverMap_tmul (s : PowerSeries K) (x : toralAlgebra k X) :
    letI := a.toRingHom.toAlgebra
    letI := (extendArc a).toRingHom.toAlgebra
    discCoverMap a (s ⊗ₜ[toralInvariants k P] x) =
      s ⊗ₜ[toralInvariants K P] toralScalarMap k K X x := by
  let _ := a.toRingHom.toAlgebra
  let _ := (extendArc a).toRingHom.toAlgebra
  exact changeCoefficients_tmul (invariantScalarMap k K P) (toralScalarMap k K X)
    (extendArc_apply a) (fun _ => rfl) s x

theorem discCoverMap_equivariant (w : P.weylGroup) (x : discCover a) :
    cameralAction (extendArc a) w (discCoverMap a x) = discCoverMap a (discCoverAction a w x) := by
  let _ := a.toRingHom.toAlgebra
  let _ := (extendArc a).toRingHom.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    rw [discCoverMap_tmul]
    change s ⊗ₜ[toralInvariants K P] toralAction K P w (toralScalarMap k K X x) =
      discCoverMap a (s ⊗ₜ[toralInvariants k P] toralAction k P w x)
    rw [discCoverMap_tmul, toralScalarMap_action]

private theorem discCoverMap_surjective : Function.Surjective (discCoverMap a) := by
  let _ := a.toRingHom.toAlgebra
  let _ := (extendArc a).toRingHom.toAlgebra
  obtain ⟨e, he⟩ := toralAlgebra_scalarExtension k K X
  intro y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨_, map_add _ x y⟩
  | tmul s y =>
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add]
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := hy
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
    | tmul c x =>
      let r := algebraMap K (toralInvariants K P) c
      refine ⟨(r • s) ⊗ₜ[toralInvariants k P] x, ?_⟩
      rw [discCoverMap_tmul, TensorProduct.smul_tmul, he]
      rfl

theorem discCoverMap_bijective [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base} (h : GoodCharacteristic k b) :
    Function.Bijective (discCoverMap a) := by
  let _ := a.toRingHom.toAlgebra
  let _ := (extendArc a).toRingHom.toAlgebra
  exact bijective_of_bases (toralCoverFree k ι X Y P b h).some
    (toralCoverFree K ι X Y P b (goodCharacteristic_extension h)).some
    (discCoverMap a) (discCoverMap_surjective a)

private def changeCoverIso {R B C X : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (B →ₐ[R] B)) (σ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (f : B →ₐ[R] C) (hf : ∀ w b, σ w (f b) = f (ρ w b)) (h : Function.Bijective f) :
    FixedWeil.pointFunctor ρ τ ≅ FixedWeil.pointFunctor σ τ := by
  let t := FixedWeil.coverMap ρ σ τ f hf
  haveI (A : CommAlgCat.{u} (CommRingCat.of R)) : IsIso (t.app A) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    apply FixedWeil.coverMapHom_bijective ρ σ τ f hf A
    exact (Algebra.TensorProduct.congr (S := R) (AlgEquiv.ofBijective f h)
      (AlgEquiv.refl : A ≃ₐ[R] A)).bijective
  haveI : IsIso t := NatIso.isIso_of_isIso_app t
  exact asIso t

/-- The two constructions of the cameral cover give isomorphic fixed Weil groups. -/
def discCoverIso [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base} (h : GoodCharacteristic k b) :
    FixedWeil.pointFunctor (discCoverAction a) (characterAction P) ≅
      FixedWeil.pointFunctor (cameralAction (extendArc a)) (characterAction P) :=
  changeCoverIso _ _ _ (discCoverMap a) (discCoverMap_equivariant a) (discCoverMap_bijective a h)

end Langlands.Ngo.Local
