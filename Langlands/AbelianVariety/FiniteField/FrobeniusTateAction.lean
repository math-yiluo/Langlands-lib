import Langlands.AbelianVariety.FiniteField.Frobenius
import Langlands.AbelianVariety.FiniteField.TateTheoremStatement
import Mathlib.FieldTheory.Galois.Infinite
import WeilConjectures.AlgebraicGeometry.ClosedPointResidueField
import WeilConjectures.Mathlib.FieldTheory.Finite.Basic

/-! # The finite-field Frobenius on the integral Tate module -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsAbelianVariety
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
variable [IsAbelianVariety A] [IsAbelianVariety B]

private theorem absoluteFrobenius_specAlgebraicClosure [Fintype k] :
    (Scheme.specAlgebraicClosure k).hom.absoluteFrobenius 1 =
      (Scheme.specAlgebraicClosureMap
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)).toAlgHom).left := by
  rw [Scheme.specAlgebraicClosureMap_left, Scheme.Hom.absoluteFrobenius]
  change (Spec (.of (AlgebraicClosure k))).iterateFrobenius FiniteField.ringChar_prime
    (Scheme.Hom.natCast_ringChar_eq_zero
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) _ = _
  rw [Scheme.iterateFrobenius_Spec _ _ (by simp)]
  congr 1
  ext z
  simp only [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply, mul_one]
  change z ^ (ringChar k ^ Nat.log (ringChar k) (Nat.card k)) =
    FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) z
  rw [FiniteField.ringChar_pow_log_card, Nat.card_eq_fintype_card,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic]

set_option backward.isDefEq.respectTransparency false in
/-- The scheme Frobenius acts on the Tate module as arithmetic Galois Frobenius. -/
theorem tateModuleMap_frobenius_eq_galoisRepresentation [Fintype k] :
    tateModuleMap (ℓ := ℓ) (frobenius A).overHom =
      (galoisRepresentation ℓ A
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).toLinearMap := by
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  rw [coe_tateModuleMap_apply, LinearEquiv.coe_coe, coe_galoisRepresentation_apply,
    geometricPointsAddEquiv_apply]
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  let P := ((t : ℕ → Additive (Scheme.specAlgebraicClosure k ⟶ A)) n).toMul
  change P.left ≫ A.hom.absoluteFrobenius 1 =
    (Scheme.specAlgebraicClosureMap _).left ≫ P.left
  rw [← absoluteFrobenius_specAlgebraicClosure]
  simpa only [Over.w] using (Scheme.Hom.absoluteFrobenius_naturality P.left A.hom 1).symm

private theorem dense_zpowers_frobenius [Fintype k] :
    Dense (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) :
      Set (Gal(AlgebraicClosure k/k))) := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  let H : ClosedSubgroup (Gal(AlgebraicClosure k/k)) :=
    ⟨(Subgroup.zpowers φ).topologicalClosure, (Subgroup.zpowers φ).isClosed_topologicalClosure⟩
  have hf : IntermediateField.fixedField H.toSubgroup = ⊥ := by
    refine le_antisymm (fun x hx ↦ IntermediateField.mem_bot.mpr ?_) bot_le
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff k (AlgebraicClosure k)).mp
      (((IntermediateField.mem_fixedField_iff H.toSubgroup x).mp hx) φ
        ((Subgroup.zpowers φ).le_topologicalClosure (Subgroup.mem_zpowers φ)))
  have htop : H.toSubgroup = ⊤ := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, hf, IntermediateField.fixingSubgroup_bot]
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe]
  exact congrArg
    (fun J : Subgroup (Gal(AlgebraicClosure k/k)) ↦ (J : Set (Gal(AlgebraicClosure k/k)))) htop

set_option backward.isDefEq.respectTransparency false in
/-- At a geometric point of a finite-type scheme, the action depends on a finite subextension. -/
private theorem exists_finite_point_coordinates {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] (P : Scheme.specAlgebraicClosure k ⟶ X) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k E),
      ∀ σ τ : Gal(AlgebraicClosure k/k), (∀ x ∈ E, σ x = τ x) →
        Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ P =
          Scheme.specAlgebraicClosureMap τ.toAlgHom ≫ P := by
  obtain ⟨⟨p, a⟩, ha⟩ :=
    (Scheme.SpecToEquivOfField (AlgebraicClosure k) X.left).symm.surjective P.left
  change Spec.map a ≫ X.left.fromSpecResidueField p = P.left at ha
  have hc : CommRingCat.ofHom (X.hom.residueFieldAlgebraMap p) ≫ a =
      CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)) := by
    rw [← Spec.map_inj, Spec.map_comp, X.hom.specMap_residueFieldAlgebraMap p,
      ← Category.assoc, ha]
    exact Over.w P
  let : Algebra k (X.left.residueField p) := (X.hom.residueFieldAlgebraMap p).toAlgebra
  let a' : X.left.residueField p →ₐ[k] AlgebraicClosure k :=
    { a.hom with commutes' := fun x ↦ congrArg (fun f ↦ f.hom x) hc }
  have : Algebra.IsAlgebraic k (X.left.residueField p) :=
    Algebra.IsAlgebraic.of_injective a' a'.injective
  have : Module.Finite k (X.left.residueField p) :=
    (X.hom.isClosed_singleton_iff_finite_residueField p).mp
      ((X.hom.isClosed_singleton_iff_isAlgebraic_residueField p).mpr inferInstance)
  let E := a'.fieldRange
  let : FiniteDimensional k E :=
    Module.Finite.equiv a'.equivFieldRange.toLinearEquiv
  refine ⟨E, inferInstance, fun σ τ h ↦ Over.OverMorphism.ext ?_⟩
  simp only [Over.comp_left, Scheme.specAlgebraicClosureMap_left, ← ha, ← Category.assoc,
    ← Spec.map_comp]
  congr 2
  ext x
  exact h (a' x) ⟨x, rfl⟩

private theorem exists_frobenius_power_agree [Fintype k] {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (P : Scheme.specAlgebraicClosure k ⟶ X)
    (Q : Scheme.specAlgebraicClosure k ⟶ Y) (σ : Gal(AlgebraicClosure k/k)) :
    ∃ m : ℤ,
      let τ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ^ m
      Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ P =
        Scheme.specAlgebraicClosureMap τ.toAlgHom ≫ P ∧
      Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ Q =
        Scheme.specAlgebraicClosureMap τ.toAlgHom ≫ Q := by
  obtain ⟨E, hE, hP⟩ := exists_finite_point_coordinates P
  obtain ⟨F, hF, hQ⟩ := exists_finite_point_coordinates Q
  let U := (fun τ : Gal(AlgebraicClosure k/k) ↦ σ⁻¹ * τ) ⁻¹'
    (↑(E ⊔ F).fixingSubgroup : Set (Gal(AlgebraicClosure k/k)))
  have hU : IsOpen U :=
    (IntermediateField.fixingSubgroup_isOpen (E ⊔ F)).preimage
      (continuous_const.mul continuous_id)
  have hσ : σ ∈ U := by
    change σ⁻¹ * σ ∈ (E ⊔ F).fixingSubgroup
    simp
  obtain ⟨τ, hτ, hτU⟩ := dense_zpowers_frobenius.exists_mem_open hU ⟨σ, hσ⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
  have hfix := IntermediateField.mem_fixingSubgroup_iff _ _ |>.mp hτU
  have hagree (x : AlgebraicClosure k) (hx : x ∈ E ⊔ F) :
      σ x = (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ^ m) x := by
    have h := hfix x hx
    change σ.symm ((FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ^ m) x) = x at h
    simpa only [AlgEquiv.apply_symm_apply] using (congrArg σ h).symm
  exact ⟨m, hP _ _ (fun x hx ↦ hagree x ((le_sup_left : E ≤ E ⊔ F) hx)),
    hQ _ _ (fun x hx ↦ hagree x ((le_sup_right : F ≤ E ⊔ F) hx))⟩

private theorem coordinate_map_eq_of_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : AddCommGroup.tateModule ℓ M →ₗ[ℤ_[ℓ]] AddCommGroup.tateModule ℓ N)
    (t s : AddCommGroup.tateModule ℓ M)
    (n : ℕ) (h : (t : ℕ → M) n = (s : ℕ → M) n) :
    (f t : ℕ → N) n = (f s : ℕ → N) n := by
  let d := t - s
  have hd : (d : ℕ → M) n = 0 := sub_eq_zero.mpr h
  let v : AddCommGroup.tateModule ℓ M := ⟨fun i ↦ (d : ℕ → M) (i + n), by
    apply AddCommGroup.tateModule.mem_iff.mpr
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa only [Nat.add_comm i n, hd] using
        AddCommGroup.tateModule.pow_zsmul_coe_add d n i
    · simpa only [Nat.add_right_comm i 1 n] using
        AddCommGroup.tateModule.zsmul_coe_succ d (i + n)⟩
  have hv : (ℓ : ℤ) ^ n • v = d := by
    apply Subtype.ext
    funext i
    exact AddCommGroup.tateModule.pow_zsmul_coe_add d i n
  have hmap : f t - f s = (ℓ : ℤ) ^ n • f v := by
    rw [← map_zsmul, hv, map_sub]
  exact sub_eq_zero.mp
    ((congrArg (fun w : AddCommGroup.tateModule ℓ N ↦ (w : ℕ → N) n) hmap).trans
      (AddCommGroup.tateModule.pow_zsmul_coe (f v) n))

variable [Finite k]

/-- The integral linear maps between Tate modules intertwining the two scheme Frobenius maps. -/
def tateModuleHomFrobenius (ℓ : ℕ) [Fact ℓ.Prime] (A B : Over (Spec (.of k)))
    [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B] :
    Submodule ℤ_[ℓ] (tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B) where
  carrier := { f | ∀ t, f (tateModuleMap (frobenius A).overHom t) =
    tateModuleMap (frobenius B).overHom (f t) }
  zero_mem' := by
    intro t
    simp
  add_mem' := by
    intro f g hf hg t
    change f _ + g _ = tateModuleMap (frobenius B).overHom (f t + g t)
    rw [map_add, hf t, hg t]
  smul_mem' := by
    intro a f hf t
    change a • f _ = tateModuleMap (frobenius B).overHom (a • f t)
    rw [map_smul, hf t]

/-- Intertwining the scheme Frobenius is equivalent to Galois equivariance. -/
theorem tateModuleHomFrobenius_eq_tateModuleHomGal :
    tateModuleHomFrobenius ℓ A B = tateModuleHomGal ℓ A B := by
  let := Fintype.ofFinite k
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  ext f
  change (∀ t, f (tateModuleMap (frobenius A).overHom t) =
    tateModuleMap (frobenius B).overHom (f t)) ↔
      ∀ σ t, f (galoisRepresentation ℓ A σ t) = galoisRepresentation ℓ B σ (f t)
  simp only [tateModuleMap_frobenius_eq_galoisRepresentation, LinearEquiv.coe_coe]
  change (∀ t, f (galoisRepresentation ℓ A φ t) = galoisRepresentation ℓ B φ (f t)) ↔ _
  refine ⟨fun hf ↦ ?_, fun h ↦ h φ⟩
  let H : Subgroup (Gal(AlgebraicClosure k/k)) := {
    carrier := {σ | ∀ t, f (galoisRepresentation ℓ A σ t) = galoisRepresentation ℓ B σ (f t)}
    one_mem' := by simp
    mul_mem' {σ τ} hσ hτ := by
      intro t
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hσ, hτ]
    inv_mem' {σ} hσ := by
      intro t
      apply (galoisRepresentation ℓ B σ).injective
      rw [← hσ, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul]
      simp }
  have hH : Subgroup.zpowers φ ≤ H := Subgroup.zpowers_le.mpr hf
  intro σ t
  apply Subtype.ext
  funext n
  obtain ⟨m, hA, hB⟩ := exists_frobenius_power_agree
    (t.val n).toMul ((f t).val n).toMul σ
  let τ := φ ^ m
  have hτ : ∀ s, f (galoisRepresentation ℓ A τ s) = galoisRepresentation ℓ B τ (f s) :=
    hH (Subgroup.zpow_mem_zpowers φ m)
  have ht : (galoisRepresentation ℓ A σ t).val n = (galoisRepresentation ℓ A τ t).val n := by
    rw [coe_galoisRepresentation_apply, coe_galoisRepresentation_apply,
      geometricPointsAddEquiv_apply, geometricPointsAddEquiv_apply]
    exact congrArg Additive.ofMul hA
  calc
    _ = (f (galoisRepresentation ℓ A τ t)).val n :=
      coordinate_map_eq_of_eq f _ _ n ht
    _ = (galoisRepresentation ℓ B τ (f t)).val n := by rw [hτ]
    _ = _ := by
      rw [coe_galoisRepresentation_apply, coe_galoisRepresentation_apply,
        geometricPointsAddEquiv_apply, geometricPointsAddEquiv_apply]
      exact congrArg Additive.ofMul hB.symm

end Langlands.AbelianVariety
