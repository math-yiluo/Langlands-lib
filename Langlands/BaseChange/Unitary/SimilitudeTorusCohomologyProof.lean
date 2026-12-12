import Langlands.BaseChange.Unitary.SimilitudeTorusCohomology
import Langlands.Cohomology.KernelCocycleQuotientProof
import Langlands.Algebra.GaloisAlgebraDescent
import Langlands.Algebra.GaloisUnitHilbert90
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Flat.Basic

/-! # The norm quotient and cohomology over a finite Galois cover -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

open Langlands.Cohomology.KernelCocycle
open Langlands.GaloisAlgebraDescent (coefficientConjugate)

universe u

section TensorDescent

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {A : Type u} [CommRing A] [Algebra F A]

private abbrev includeUnits : Aˣ →* (E ⊗[F] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[F] E ⊗[F] A).toMonoidHom

private theorem includeUnits_injective : Function.Injective (includeUnits (F := F) (E := E) (A := A)) :=
  Units.map_injective (Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap F E)))

private abbrev tensorUnitConjugate (σ : E ≃ₐ[F] E) : (E ⊗[F] A)ˣ →* (E ⊗[F] A)ˣ :=
  Units.map (coefficientConjugate F E A σ).toMonoidHom

private theorem includeUnits_fixed (u : Aˣ) (σ : E ≃ₐ[F] E) :
    tensorUnitConjugate σ (includeUnits u) = includeUnits u := by
  apply Units.ext
  change coefficientConjugate F E A σ ((1 : E) ⊗ₜ[F] (u : A)) = (1 : E) ⊗ₜ[F] (u : A)
  rw [Langlands.GaloisAlgebraDescent.coefficientConjugate_tmul, map_one]

private theorem exists_includeUnits [FiniteDimensional F E] [IsGalois F E]
    (x : (E ⊗[F] A)ˣ) (hx : ∀ σ, tensorUnitConjugate σ x = x) :
    ∃ u : Aˣ, includeUnits u = x := by
  let i : A →ₐ[F] E ⊗[F] A := Algebra.TensorProduct.includeRight
  obtain ⟨p, hp⟩ := (Langlands.GaloisAlgebraDescent.mem_range_includeRight_iff F E A x.val).mpr
    (fun σ => congrArg Units.val (hx σ))
  obtain ⟨q, hq⟩ := (Langlands.GaloisAlgebraDescent.mem_range_includeRight_iff F E A x.inv).mpr
    (fun σ => congrArg Units.val (show tensorUnitConjugate σ x⁻¹ = x⁻¹ by rw [map_inv, hx]))
  change i p = x.val at hp
  change i q = x.inv at hq
  have hpq : p * q = 1 :=
    Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap F E)) (by
      change i (p * q) = i 1
      rw [map_mul, map_one, hp, hq, x.val_inv])
  exact ⟨Units.mkOfMulEqOne p q hpq, Units.ext hp⟩

private def tensorCoefficientAut (F E A : Type u) [Field F] [Field E] [Algebra F E]
    [CommRing A] [Algebra F A] : (E ≃ₐ[F] E) →* RingAut (E ⊗[F] A) where
  toFun σ := (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)).toRingEquiv
  map_one' := by
    change (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.refl : A ≃ₐ[F] A)).toRingEquiv = _
    rw [Algebra.TensorProduct.congr_refl]
    rfl
  map_mul' σ τ := by
    change (Algebra.TensorProduct.congr (τ.trans σ) (AlgEquiv.refl : A ≃ₐ[F] A)).toRingEquiv = _
    rw [show (AlgEquiv.refl : A ≃ₐ[F] A) = AlgEquiv.refl.trans AlgEquiv.refl from rfl,
      Algebra.TensorProduct.congr_trans]
    rfl

private theorem tensorUnitCoboundary [CharZero F] [FiniteDimensional F E]
    [FiniteDimensional F A] (c : (E ≃ₐ[F] E) → (E ⊗[F] A)ˣ)
    (hc₁ : c 1 = 1)
    (hc : ∀ σ τ, c (σ * τ) = c σ * tensorUnitConjugate σ (c τ)) :
    ∃ b : (E ⊗[F] A)ˣ, ∀ σ, b / tensorUnitConjugate σ b = c σ := by
  let H : Subgroup (E ≃ₐ[F] E) := ⊤
  obtain ⟨b, hb⟩ := Langlands.Algebra.exists_unit_coboundary H
    ((tensorCoefficientAut F E A).comp H.subtype)
    (fun σ => Langlands.GaloisAlgebraDescent.coefficientConjugate_smul F E A σ.val)
    (fun σ => c σ.val) hc₁ (fun σ τ => hc σ.val τ.val)
  exact ⟨b, fun σ => div_eq_iff_eq_mul.mpr (hb ⟨σ, Subgroup.mem_top σ⟩).symm⟩

end TensorDescent

section CoefficientCoordinates

variable {k Q F E : Type u} [Field k] [Field Q] [Field F] [Field E] [Algebra k Q]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

private def coefficientTensorEquiv :
    E ⊗[F] (F ⊗[k] Q) ≃ₐ[k] Q ⊗[k] E :=
  ((Algebra.TensorProduct.cancelBaseChange k F F E Q).restrictScalars k).trans
    (Algebra.TensorProduct.comm k E Q)

private theorem coefficientTensorEquiv_tmul (e : E) (f : F) (q : Q) :
    coefficientTensorEquiv (e ⊗ₜ[F] (f ⊗ₜ[k] q)) = q ⊗ₜ[k] (f • e) := by
  simp [coefficientTensorEquiv]

private theorem coefficientTensorEquiv_smul (σ : E ≃ₐ[F] E) (x : E ⊗[F] (F ⊗[k] Q)) :
    coefficientTensorEquiv (coefficientConjugate F E (F ⊗[k] Q) σ x) =
      fixedMap Q (σ.toAlgHom.restrictScalars k) (coefficientTensorEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul e x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul f q =>
      rw [Langlands.GaloisAlgebraDescent.coefficientConjugate_tmul,
        coefficientTensorEquiv_tmul, coefficientTensorEquiv_tmul]
      change q ⊗ₜ[k] (f • σ e) = q ⊗ₜ[k] σ (f • e)
      simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes]

private theorem coefficientTensorEquiv_include (x : Q ⊗[k] F) :
    coefficientTensorEquiv (F := F) (E := E)
        ((1 : E) ⊗ₜ[F] (Algebra.TensorProduct.comm k Q F) x) =
      fixedMap Q (IsScalarTower.toAlgHom k F E) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul q f =>
    rw [Algebra.TensorProduct.comm_tmul, coefficientTensorEquiv_tmul]
    change q ⊗ₜ[k] (f • (1 : E)) = q ⊗ₜ[k] algebraMap F E f
    rw [Algebra.smul_def, mul_one]

private abbrev tensorUnitsEquiv :
    (E ⊗[F] (F ⊗[k] Q))ˣ ≃* (FixedAlgebra k Q E)ˣ :=
  Units.mapEquiv (coefficientTensorEquiv (Q := Q)).toMulEquiv

private theorem tensorUnitsEquiv_smul (σ : E ≃ₐ[F] E) (x : (E ⊗[F] (F ⊗[k] Q))ˣ) :
    tensorUnitsEquiv (tensorUnitConjugate σ x) = σ • tensorUnitsEquiv x :=
  Units.ext (coefficientTensorEquiv_smul σ x.val)

private theorem extendFixed_formula (x : (FixedAlgebra k Q F)ˣ) :
    extendFixed (E := E) x =
      tensorUnitsEquiv (includeUnits (Units.mapEquiv (Algebra.TensorProduct.comm k Q F).toMulEquiv x)) :=
  Units.ext (coefficientTensorEquiv_include x.val).symm

private def extendFixedEquiv [FiniteDimensional F E] [IsGalois F E] :
    (FixedAlgebra k Q F)ˣ ≃* fixed (E ≃ₐ[F] E) (FixedAlgebra k Q E)ˣ :=
  MulEquiv.ofBijective ((extendFixed (k := k) (K := Q) (F := F) (E := E)).codRestrict
      (fixed (E ≃ₐ[F] E) (FixedAlgebra k Q E)ˣ)
      (fun x σ => by rw [extendFixed_formula, ← tensorUnitsEquiv_smul, includeUnits_fixed])) (by
    constructor
    · intro x y h
      have hxy : extendFixed (E := E) x = extendFixed (E := E) y := congrArg Subtype.val h
      rw [extendFixed_formula, extendFixed_formula] at hxy
      exact (Units.mapEquiv (Algebra.TensorProduct.comm k Q F).toMulEquiv).injective
        (includeUnits_injective (tensorUnitsEquiv.injective hxy))
    · intro x
      let u := (tensorUnitsEquiv (F := F)).symm x.val
      have hu (σ : E ≃ₐ[F] E) : tensorUnitConjugate σ u = u := by
        apply tensorUnitsEquiv.injective
        rw [tensorUnitsEquiv_smul, MulEquiv.apply_symm_apply]
        exact x.property σ
      obtain ⟨a, ha⟩ := exists_includeUnits u hu
      refine ⟨(Units.mapEquiv (Algebra.TensorProduct.comm k Q F).toMulEquiv).symm a, Subtype.ext ?_⟩
      change extendFixed (E := E) ((Units.mapEquiv (Algebra.TensorProduct.comm k Q F).toMulEquiv).symm a) =
        x.val
      rw [extendFixed_formula, MulEquiv.apply_symm_apply, ha]
      exact tensorUnitsEquiv.apply_symm_apply x.val)

private theorem tensorCoefficientUnitCoboundary [CharZero F] [FiniteDimensional F E]
    [FiniteDimensional k Q] (c : (E ≃ₐ[F] E) → (FixedAlgebra k Q E)ˣ)
    (hc : groupCohomology.IsMulCocycle₁ c) :
    ∃ b : (FixedAlgebra k Q E)ˣ, ∀ σ, b / σ • b = c σ := by
  let e := tensorUnitsEquiv (k := k) (Q := Q) (F := F) (E := E)
  let c' σ := e.symm (c σ)
  have hc₁ : c' 1 = 1 := by
    change e.symm (c 1) = 1
    rw [groupCohomology.map_one_of_isMulCocycle₁ hc, map_one]
  obtain ⟨b, hb⟩ := tensorUnitCoboundary c' hc₁ (fun σ τ => by
    apply e.injective
    change e (e.symm (c (σ * τ))) = e (c' σ * tensorUnitConjugate σ (c' τ))
    rw [MulEquiv.apply_symm_apply, map_mul, tensorUnitsEquiv_smul]
    change c (σ * τ) = e (e.symm (c σ)) * (σ • e (e.symm (c τ)))
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, mul_comm]
    exact hc σ τ)
  refine ⟨e b, fun σ => ?_⟩
  rw [← tensorUnitsEquiv_smul, ← map_div, hb]
  exact e.apply_symm_apply (c σ)

end CoefficientCoordinates

section CentralizerCoordinates

variable {k K P : Type u} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private abbrev flatten :
    CentralizerAlgebra k K P R ≃ₐ[K] FixedAlgebra k P R :=
  Algebra.TensorProduct.cancelBaseChange k K K P R

private theorem flatten_map (f : R →ₐ[k] S) (x : CentralizerAlgebra k K P R) :
    flatten (centralizerMap K P f x) = fixedMap P f (flatten x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b r =>
      change flatten (a ⊗ₜ[K] (b ⊗ₜ[k] f r)) = fixedMap P f (flatten (a ⊗ₜ[K] (b ⊗ₜ[k] r)))
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.cancelBaseChange_tmul]
      rfl

private abbrev flattenUnits : (CentralizerAlgebra k K P R)ˣ ≃* (FixedAlgebra k P R)ˣ :=
  Units.mapEquiv flatten.toMulEquiv

private theorem flattenUnits_map (f : R →ₐ[k] S) (x : (CentralizerAlgebra k K P R)ˣ) :
    flattenUnits (Units.map (centralizerMap K P f).toMonoidHom x) =
      Units.map (fixedMap P f).toMonoidHom (flattenUnits x) :=
  Units.ext (flatten_map f x.val)

end CentralizerCoordinates

section ScalarCoordinates

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

private abbrev extendScalar : Fˣ →* Eˣ :=
  Units.map (algebraMap F E).toMonoidHom

private def extendScalarEquiv [FiniteDimensional F E] [IsGalois F E] :
    Fˣ ≃* fixed (E ≃ₐ[F] E) Eˣ :=
  MulEquiv.ofBijective ((extendScalar (F := F) (E := E)).codRestrict (fixed (E ≃ₐ[F] E) Eˣ)
    (fun a σ => Units.ext (σ.commutes a.val))) (by
    constructor
    · intro a b hab
      exact Units.map_injective (RingHom.injective (algebraMap F E)) (congrArg Subtype.val hab)
    · intro x
      have hx (σ : E ≃ₐ[F] E) : σ x.val.val = x.val.val := congrArg Units.val (x.property σ)
      have hinv (σ : E ≃ₐ[F] E) : σ x.val.inv = x.val.inv := by
        change (((σ • x.val⁻¹ : Eˣ) : E)) = x.val.inv
        rw [smul_inv', x.property σ]
        rfl
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x.val.val).mpr hx
      obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x.val.inv).mpr hinv
      have hab : a * b = 1 := (RingHom.injective (algebraMap F E)) (by
        rw [map_mul, map_one, ha, hb, x.val.val_inv])
      exact ⟨Units.mkOfMulEqOne a b hab, Subtype.ext (Units.ext ha)⟩)

private theorem scalarUnitCoboundary [CharZero F] [FiniteDimensional F E]
    (c : (E ≃ₐ[F] E) → Eˣ) (hc : groupCohomology.IsMulCocycle₁ c) :
    ∃ b : Eˣ, ∀ σ, b / σ • b = c σ := by
  let H : Subgroup (E ≃ₐ[F] E) := ⊤
  let act : (E ≃ₐ[F] E) →* RingAut E :=
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨b, hb⟩ := Langlands.Algebra.exists_unit_coboundary H (act.comp H.subtype)
    (fun σ x y => by
      change σ.val (x * y) = σ.val x * σ.val y
      rw [map_mul])
    (fun σ => c σ.val) (groupCohomology.map_one_of_isMulCocycle₁ hc)
    (fun σ τ => by
      change c (σ.val * τ.val) = c σ.val * (σ.val • c τ.val)
      rw [mul_comm]
      exact hc σ.val τ.val)
  exact ⟨b, fun σ => div_eq_iff_eq_mul.mpr (hb ⟨σ, Subgroup.mem_top σ⟩).symm⟩

end ScalarCoordinates

section AmbientCoordinates

variable {k K P F E : Type u} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

private theorem flattenUnits_smul (σ : E ≃ₐ[F] E) (x : (CentralizerAlgebra k K P E)ˣ) :
    flattenUnits (σ • x) = σ • flattenUnits x :=
  flattenUnits_map (σ.toAlgHom.restrictScalars k) x

set_option maxHeartbeats 800000 in
private def extendAmbientEquiv [FiniteDimensional F E] [IsGalois F E] :
    Ambient k K P F ≃* fixed (E ≃ₐ[F] E) (Ambient k K P E) := by
  let f := IsScalarTower.toAlgHom k F E
  let eP := extendFixedEquiv (k := k) (Q := P) (F := F) (E := E)
  let eS := extendScalarEquiv (F := F) (E := E)
  have hP (x : (CentralizerAlgebra k K P F)ˣ) :
      flattenUnits (Units.map (centralizerMap K P f).toMonoidHom x) = (eP (flattenUnits x)).val :=
    flattenUnits_map f x
  have hfix (x : Ambient k K P F) (σ : E ≃ₐ[F] E) :
      σ • ambientMap f x = ambientMap f x := by
    apply Prod.ext
    · apply (flattenUnits (k := k) (K := K) (P := P) (R := E)).injective
      change flattenUnits (σ • Units.map (centralizerMap K P f).toMonoidHom x.1) =
        flattenUnits (Units.map (centralizerMap K P f).toMonoidHom x.1)
      rw [flattenUnits_smul, hP]
      exact (eP (flattenUnits x.1)).property σ
    · exact (eS x.2).property σ
  refine MulEquiv.ofBijective
    ((ambientMap f).codRestrict (fixed (E ≃ₐ[F] E) (Ambient k K P E)) hfix) ⟨?_, ?_⟩
  · intro x y heq
    have hxy : ambientMap f x = ambientMap f y := congrArg Subtype.val heq
    apply Prod.ext
    · apply (flattenUnits (k := k) (K := K) (P := P) (R := F)).injective
      apply eP.injective
      apply Subtype.ext
      rw [← hP, ← hP]
      exact congrArg (fun z : Ambient k K P E => flattenUnits z.1) hxy
    · exact eS.injective (Subtype.ext (congrArg Prod.snd hxy))
  · intro y
    let py : fixed (E ≃ₐ[F] E) (FixedAlgebra k P E)ˣ :=
      ⟨flattenUnits y.val.1, fun σ => by
        change σ • flattenUnits y.val.1 = flattenUnits y.val.1
        rw [← flattenUnits_smul]
        exact congrArg (fun z : Ambient k K P E => flattenUnits z.1) (y.property σ)⟩
    let sy : fixed (E ≃ₐ[F] E) Eˣ := ⟨y.val.2, fun σ => congrArg Prod.snd (y.property σ)⟩
    refine ⟨(flattenUnits.symm (eP.symm py), eS.symm sy), Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply (flattenUnits (k := k) (K := K) (P := P) (R := E)).injective
      change flattenUnits
        (Units.map (centralizerMap K P f).toMonoidHom (flattenUnits.symm (eP.symm py))) =
        flattenUnits y.val.1
      rw [hP, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    · exact congrArg Subtype.val (eS.apply_symm_apply sy)

private theorem ambientUnitCoboundary [CharZero F] [FiniteDimensional F E]
    [FiniteDimensional k K] [FiniteDimensional K P] (c : (E ≃ₐ[F] E) → Ambient k K P E)
    (hc : groupCohomology.IsMulCocycle₁ c) :
    ∃ b : Ambient k K P E, ∀ σ, b / σ • b = c σ := by
  let : FiniteDimensional k P := FiniteDimensional.trans k K P
  let cP (σ : E ≃ₐ[F] E) := flattenUnits (c σ).1
  have hcP : groupCohomology.IsMulCocycle₁ cP := by
    intro σ τ
    change flattenUnits (c (σ * τ)).1 = _
    rw [hc σ τ]
    change flattenUnits ((σ • (c τ).1) * (c σ).1) = _
    rw [map_mul, flattenUnits_smul]
  obtain ⟨p, hp⟩ := tensorCoefficientUnitCoboundary cP hcP
  obtain ⟨a, ha⟩ := scalarUnitCoboundary (fun σ => (c σ).2) (fun σ τ => congrArg Prod.snd (hc σ τ))
  refine ⟨(flattenUnits.symm p, a), fun σ => Prod.ext ?_ (ha σ)⟩
  apply (flattenUnits (k := k) (K := K) (P := P) (R := E)).injective
  change flattenUnits (flattenUnits.symm p / σ • flattenUnits.symm p) = cP σ
  rw [map_div, flattenUnits_smul, MulEquiv.apply_symm_apply, hp]

end AmbientCoordinates

private theorem boundaryOfFixedEquivs {Γ A B A₀ B₀ : Type u} [Group Γ]
    [CommGroup A] [CommGroup B] [CommGroup A₀] [CommGroup B₀]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]
    (f : A →* B) (hf : ∀ (σ : Γ) (x : A), f (σ • x) = σ • f x)
    (r : A₀ →* B₀) (eA : A₀ ≃* fixed Γ A) (eB : B₀ ≃* fixed Γ B)
    (hcompat : ∀ x, mapFixed f hf (eA x) = eB (r x))
    (hs : Function.Surjective f)
    (h90 : ∀ c : cocycles Γ f, ∃ x : A, ∀ σ, x / σ • x = c.val σ) :
    ∃ e : (B₀ ⧸ r.range) ≃* firstCohomology f hf,
      ∀ (u : B₀) (x : lifts Γ f), fixedImage f x = eB u →
        e (QuotientGroup.mk u) = QuotientGroup.mk (boundary f hf x) := by
  obtain ⟨δ, hδ⟩ := kernelCocycleQuotient f hf hs h90
  let q := (QuotientGroup.mk' (mapFixed f hf).range).comp eB.toMonoidHom
  have hq : q.ker = r.range := by
    ext u
    change (QuotientGroup.mk (s := (mapFixed f hf).range) (eB u) = 1) ↔ u ∈ r.range
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨eA.symm x, eB.injective ?_⟩
      rw [← hcompat, MulEquiv.apply_symm_apply, hx]
    · rintro ⟨x, rfl⟩
      exact ⟨eA x, hcompat x⟩
  let d := QuotientGroup.quotientKerEquivOfSurjective q
    (QuotientGroup.mk_surjective.comp eB.surjective)
  let e := (QuotientGroup.quotientMulEquivOfEq hq.symm).trans d
  refine ⟨e.trans δ, fun u x hx => ?_⟩
  change δ (d (QuotientGroup.quotientMulEquivOfEq hq.symm (QuotientGroup.mk u))) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  change δ (QuotientGroup.mk (eB u)) = _
  rw [← hx, hδ]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
/-- The boundary sends a norm class to the cocycle of any norm primitive. -/
theorem similitudeTorusCohomology (k K P F E : Type u) [Field k] [Field K] [Field P]
    [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
    [FiniteDimensional k K] [FiniteDimensional K P] [Field F] [CharZero F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] [IsGalois F E] : SimilitudeTorusCohomology k K P F E := by
  intro hn
  let f := resolution k K P E
  let hf : ∀ (σ : E ≃ₐ[F] E) (x : Ambient k K P E), f (σ • x) = σ • f x :=
    resolution_smul (k := k) (K := K) (P := P) (F := F) (E := E)
  let r := resolution k K P F
  let eA := extendAmbientEquiv (k := k) (K := K) (P := P) (F := F) (E := E)
  let eB := extendFixedEquiv (k := k) (Q := K) (F := F) (E := E)
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨b, hb⟩ := hn u
    refine ⟨(b, 1), ?_⟩
    change resolution k K P E (b, 1) = u
    rw [resolution_apply, map_one, div_one, hb]
  have h90 (c : cocycles (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
      (E ≃ₐ[F] E) f) : ∃ x : Ambient k K P E, ∀ σ : E ≃ₐ[F] E, x / σ • x = c.val σ :=
    ambientUnitCoboundary c.val c.property.1
  have hcompat (x : Ambient k K P F) :
      mapFixed (Γ := E ≃ₐ[F] E) (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
        f hf (eA x) = eB (r x) := by
    apply Subtype.ext
    exact resolution_map (IsScalarTower.toAlgHom k F E) x
  obtain ⟨e, he⟩ := boundaryOfFixedEquivs (Γ := E ≃ₐ[F] E)
    (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
    (A₀ := Ambient k K P F) (B₀ := (FixedAlgebra k K F)ˣ) f hf r eA eB hcompat hs h90
  refine ⟨e, fun a x hx => ?_⟩
  have hmem : x ∈ lifts (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ) (E ≃ₐ[F] E) f := by
    intro σ
    change σ • resolution k K P E x = resolution k K P E x
    rw [hx]
    exact (eB a).property σ
  exact ⟨hmem, he a ⟨x, hmem⟩ (Subtype.ext hx)⟩

end Langlands.BaseChange.Unitary.SimilitudeTorus
