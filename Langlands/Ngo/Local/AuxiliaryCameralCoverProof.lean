import Langlands.Ngo.Local.AuxiliaryCameralCover

/-! # The cover is unchanged by the auxiliary embedding -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral

universe u v

variable (K : Type u) [Field K] (D : BasedDatum.{v,u,u})

theorem auxiliary_goodCharacteristic :
    GoodCharacteristic K (base D) ↔ GoodCharacteristic K D.base := by
  classical
  have height (i : D.I) : (base D).height i = D.base.height i := by
    obtain ⟨c, -, -, hc⟩ := (base D).exists_root_eq_sum_int i
    have h : D.datum.root i = ∑ j ∈ D.base.support, c j • D.datum.root j := by
      have he := congrArg (Endoscopy.ConnectedCentreDatum.restrict D) hc
      change restrict D (root D i) = restrict D (∑ j ∈ D.base.support, c j • root D j) at he
      simpa only [map_sum, map_zsmul, restrict_root] using he
    rw [RootPairing.Base.height_eq_sum hc, RootPairing.Base.height_eq_sum h]
    rfl
  have eq : coxeterBound (base D) = coxeterBound D.base := by
    unfold coxeterBound
    simp only [height]
  unfold GoodCharacteristic
  rw [eq]

theorem auxiliary_discriminant :
    auxiliaryBase K D (rootDiscriminant K (datum D)) = rootDiscriminant K D.datum := by
  let := Fintype.ofFinite D.I
  apply Subtype.ext
  change auxiliaryRestriction K D (rootDiscriminant K (datum D)).val = _
  rw [rootDiscriminant_val, rootDiscriminant_val, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change toralMap K (restrict D) (toralLinear K (root D i)) = _
  rw [toralMap_linear, restrict_root]

theorem auxiliaryRestriction_surjective : Function.Surjective (auxiliaryRestriction K D) := by
  let s := toralMap K (LinearMap.inr ℤ (Q D) D.X)
  have hs : (auxiliaryRestriction K D).comp s = AlgHom.id K (toralAlgebra K D.X) := by
    apply toralAlgHom_ext
    intro x
    simp only [AlgHom.comp_apply, auxiliaryRestriction, s, toralMap_linear, AlgHom.id_apply]
    change toralLinear K ((0 : D.X) + x) = _
    rw [zero_add]
  exact fun p => ⟨s p, DFunLike.congr_fun hs p⟩

section Ring

variable {R R' B B' A : Type u} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
  [CommRing A] [Algebra R B] [Algebra R' B'] [Algebra R A] [Algebra R' A]
  (i : R →+* R') (j : B →+* B')
  (hi : ∀ r, algebraMap R' A (i r) = algebraMap R A r)
  (hj : ∀ r, j (algebraMap R B r) = algebraMap R' B' (i r))

private def restrictTensor : A ⊗[R] B →ₐ[A] A ⊗[R'] B' := by
  refine AlgHom.liftEquiv R A _ _ ⟨Algebra.TensorProduct.includeRight.toRingHom.comp j, ?_⟩
  intro r
  change (1 : A) ⊗ₜ[R'] j (algebraMap R B r) = algebraMap R A r ⊗ₜ[R'] (1 : B')
  rw [hj, ← hi, ← Algebra.TensorProduct.algebraMap_apply']
  rfl

private theorem restrictTensor_tmul (a : A) (b : B) :
    restrictTensor i j hi hj (a ⊗ₜ[R] b) = a ⊗ₜ[R'] j b := by
  change a • ((1 : A) ⊗ₜ[R'] j b) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem restrictTensor_bijective {n m : ℕ}
    (b : Module.Basis (Fin n) R B) (c : Module.Basis (Fin m) R' B') (h : n = m)
    (hs : Function.Surjective j) : Function.Bijective (restrictTensor i j hi hj) := by
  let e := (b.baseChange A).equiv (c.baseChange A) (finCongr h)
  have : Module.Finite A (A ⊗[R'] B') := Module.Finite.of_basis (c.baseChange A)
  apply OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap
    (restrictTensor i j hi hj).toLinearMap e.injective
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨a ⊗ₜ[R] x, restrictTensor_tmul i j hi hj a x⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ u v⟩

end Ring

set_option maxHeartbeats 600000 in
theorem auxiliaryCover_exists (hg : GoodCharacteristic K D.base) (A : Test K D.datum) :
    ∃ e : coverRing K (datum D) ((auxiliaryTest K D).obj A) ≃+* coverRing K D.datum A,
      ∀ (f : toralAlgebra K (X D)) (z : (auxiliaryTest K D).obj A),
        e (f ⊗ₜ[toralInvariants K (datum D)] z) =
          auxiliaryRestriction K D f ⊗ₜ[toralInvariants K D.datum] (show A from z) := by
  let : Algebra (toralInvariants K (datum D)) A :=
    Algebra.compHom A (auxiliaryBase K D).toRingHom
  let e₁ := Algebra.TensorProduct.comm (toralInvariants K (datum D)) (toralAlgebra K (X D)) A
  let e₂ := Algebra.TensorProduct.comm (toralInvariants K D.datum) A (toralAlgebra K D.X)
  let i := (auxiliaryBase K D).toRingHom
  let j := (auxiliaryRestriction K D).toRingHom
  have h := restrictTensor_bijective (A := A) i j (fun _ => rfl) (fun _ => rfl)
    (toralCoverFree K D.I (X D) (Y D) (datum D) (base D)
      ((auxiliary_goodCharacteristic K D).mpr hg)).some
    (toralCoverFree K D.I D.X D.Y D.datum D.base hg).some
    (Nat.card_congr (weylEquiv D).symm.toEquiv) (auxiliaryRestriction_surjective K D)
  let e := RingEquiv.ofBijective (restrictTensor (A := A) i j (fun _ => rfl)
    (fun _ => rfl)).toRingHom h
  refine ⟨e₁.toRingEquiv.trans (e.trans e₂.toRingEquiv), fun f z => ?_⟩
  exact congrArg e₂ (restrictTensor_tmul (A := A) i j (fun _ => rfl) (fun _ => rfl) z f)

theorem auxiliaryCameralCover : AuxiliaryCameralCoverStatement.{u,v} := by
  intro k _ E
  refine ⟨auxiliary_goodCharacteristic k E, auxiliary_discriminant k E,
    auxiliaryCover_exists k E, ?_⟩
  intro a x hx h x₁
  refine ⟨fun f => hx (auxiliaryBase k E f), ?_⟩
  let π := cameralMonodromy E.datum x h
  have hs (σ : Inertia k) (f : toralAlgebra k (X E)) :
      σ (x₁ f) = x₁ (toralAction k (datum E) (weylEquiv E (π σ)) f) := by
    refine (monodromy_spec _ _ x h σ (auxiliaryRestriction k E f)).trans ?_
    exact congrArg x (DFunLike.congr_fun (auxiliaryRestriction_action k E (π σ)) f).symm
  have h₁ : HasFreeOrbit (LaurentSeries k) (toralAction k (datum E)) x₁ := by
    intro σ
    refine ⟨weylEquiv E (π σ), hs σ, ?_⟩
    intro v hv
    obtain ⟨w, rfl⟩ := (weylEquiv E).surjective v
    apply congrArg (weylEquiv E)
    apply (h σ).choose_spec.2
    intro f
    obtain ⟨g, rfl⟩ := auxiliaryRestriction_surjective k E f
    exact (hv g).trans (congrArg x (DFunLike.congr_fun (auxiliaryRestriction_action k E w) g))
  refine ⟨h₁, ?_⟩
  ext σ : 1
  exact ((h₁ σ).choose_spec.2 _ (hs σ)).symm

end Langlands.Ngo.Local
