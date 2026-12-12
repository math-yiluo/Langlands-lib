import Langlands.BaseChange.EllipticNormCriterion

/-! # Norms from a scalar extension of a cyclic algebra

For a finite extension `P` of a characteristic-zero nonarchimedean local field `F` and a cyclic
`F`-algebra `A`, a unit `x` of `P` is a norm from `P ⊗_F A` exactly when its norm to `F` is a
norm from `A`. This is the comparison of local Artin symbols under restriction used in the proof
of `ellipticNormCriterion` (Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter 1, Lemma 1.4, printed pp. 8–9), stated here for
reuse. -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands
open scoped TensorProduct

universe u v

theorem units_normRange_congr {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (Units.map (Algebra.norm K : A →* K)).range =
      (Units.map (Algebra.norm K : B →* K)).range := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Units.map e.toMonoidHom x, Units.ext (Algebra.norm_eq_of_algEquiv e (x : A))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Units.map e.symm.toMonoidHom x, Units.ext (Algebra.norm_eq_of_algEquiv e.symm (x : B))⟩

theorem units_normRange_pi {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Fintype ι] (i₀ : ι) :
    (Units.map (Algebra.norm K : (ι → A) →* K)).range =
      (Units.map (Algebra.norm K : A →* K)).range := by
  classical
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨∏ i : ι, MulEquiv.piUnits x i, Units.ext ?_⟩
    change Algebra.norm K (↑(∏ i : ι, MulEquiv.piUnits x i) : A) =
      Algebra.norm K (x : ι → A)
    rw [show (↑(∏ i : ι, MulEquiv.piUnits x i) : A) =
        ∏ i : ι, (x : ι → A) i from map_prod (Units.coeHom A) _ _, map_prod,
      Global.AdelicFunctoriality.norm_pi K ι (fun _ => A)]
  · rintro ⟨x, rfl⟩
    let b : ι → Aˣ := fun i => if i = i₀ then x else 1
    refine ⟨MulEquiv.piUnits.symm b, Units.ext ?_⟩
    change Algebra.norm K (fun i => (b i : A)) = Algebra.norm K (x : A)
    rw [Global.AdelicFunctoriality.norm_pi K ι (fun _ => A)]
    simp only [b, apply_ite (fun y : Aˣ => Algebra.norm K (y : A)), Units.val_one,
      map_one, Fintype.prod_ite_eq']

open ClassFieldTheory.Local.Artin in
/-- Restrict the local Artin symbol along a field quotient of the scalar extension.
Surjectivity of the quotient makes restriction to the original field factor injective. -/
theorem norm_mem_iff_of_tensorField
    {F P K L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field P] [ValuativeRel P] [TopologicalSpace P]
    [IsNonarchimedeanLocalField P] [Field K] [Field L]
    [Algebra F P] [FiniteDimensional F P] [Algebra.IsSeparable F P]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation P)]
    [Algebra F K] [FiniteDimensional F K] [IsAbelianGalois F K]
    [Algebra P L] [FiniteDimensional P L] [IsAbelianGalois P L]
    (q : P ⊗[F] K →ₐ[P] L) (hq : Function.Surjective q) (x : Pˣ) :
    x ∈ (Units.map (Algebra.norm P : L →* P)).range ↔
      Units.map (Algebra.norm F : P →* F) x ∈ (Units.map (Algebra.norm F : K →* F)).range := by
  let : Algebra F L := Algebra.compHom L (algebraMap F P)
  let : IsScalarTower F P L := IsScalarTower.of_algebraMap_eq' rfl
  let j : K →ₐ[F] L := (q.restrictScalars F).comp Algebra.TensorProduct.includeRight
  let : Algebra K L := j.toRingHom.toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let ρ : Gal(L/P) →* Gal(K/F) :=
    (AlgEquiv.restrictNormalHom K).comp (AlgEquiv.restrictScalarsHom F)
  have hρ : Function.Injective ρ := by
    intro s t hst
    have hcomp : s.toAlgHom.comp q = t.toAlgHom.comp q := by
      apply Algebra.TensorProduct.ext'
      intro a b
      change s (q (a ⊗ₜ b)) = t (q (a ⊗ₜ b))
      have ht : q (a ⊗ₜ b) = algebraMap P L a * algebraMap K L b := by
        calc
          _ = q (algebraMap P (P ⊗[F] K) a * (1 ⊗ₜ b)) := by
            congr 1
            change a ⊗ₜ b = (a ⊗ₜ 1) * (1 ⊗ₜ b)
            simp
          _ = _ := by rw [map_mul, q.commutes]; rfl
      rw [ht, map_mul, map_mul, s.commutes, t.commutes]
      congr 1
      change s.restrictScalars F (algebraMap K L b) = t.restrictScalars F (algebraMap K L b)
      rw [← (s.restrictScalars F).restrictNormal_commutes K b,
        ← (t.restrictScalars F).restrictNormal_commutes K b]
      exact congrArg (fun e : Gal(K/F) => algebraMap K L (e b)) hst
    ext z
    obtain ⟨a, rfl⟩ := hq z
    exact DFunLike.congr_fun hcomp a
  have hart := restrictNormalHom_arithmeticFiniteArtin_normUnits F P K L x
  change ρ (arithmeticFiniteArtin P L x) = _ at hart
  change x ∈ LocalClassField.normSubgroup P L ↔
    LocalClassField.normUnits F P x ∈ LocalClassField.normSubgroup F K
  rw [← arithmeticFiniteArtin_eq_one_iff P L, ← arithmeticFiniteArtin_eq_one_iff F K, ← hart,
    ← map_one ρ]
  exact hρ.eq_iff.symm

theorem norm_mem_iff_scalarExtension {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (P : Type u) [Field P] [Algebra F P] [FiniteDimensional F P]
    {A : Type v} [CommRing A] [Algebra F A] {σ : A ≃ₐ[F] A} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (x : Pˣ) :
    x ∈ (Units.map (Algebra.norm P : (P ⊗[F] A) →* P)).range ↔
      Units.map (Algebra.norm F : P →* F) x ∈ (Units.map (Algebra.norm F : A →* F)).range := by
  obtain ⟨c⟩ := CyclicAlgebraStructure.exists_coordinates hσ
  let : c.m.asIdeal.IsMaximal := c.m.isMaximal
  let K := A ⧸ c.m.asIdeal
  let : Field K := Ideal.Quotient.field c.m.asIdeal
  let : Module.Finite F K := c.cyclic.1
  let : IsAbelianGalois F K := c.cyclic.isAbelianGalois
  let : Algebra.FormallyEtale F K := c.cyclic.formallyEtale
  have hT := c.cyclic.scalarExtension P
  let : Module.Finite P (P ⊗[F] K) := hT.1
  obtain ⟨d⟩ := CyclicAlgebraStructure.exists_coordinates hT
  let : d.m.asIdeal.IsMaximal := d.m.isMaximal
  let L := (P ⊗[F] K) ⧸ d.m.asIdeal
  let : Field L := Ideal.Quotient.field d.m.asIdeal
  let : Module.Finite P L := d.cyclic.1
  let : IsAbelianGalois P L := d.cyclic.isAbelianGalois
  let e : (P ⊗[F] A) ≃ₐ[P] (Fin c.r → P ⊗[F] K) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : P ≃ₐ[P] P) c.coords).trans
      (Algebra.TensorProduct.piRight F P P (fun _ : Fin c.r => K))
  let i : Fin c.r := ⟨0, c.r_pos⟩
  let j : Fin d.r := ⟨0, d.r_pos⟩
  rw [units_normRange_congr (K := F) c.coords, units_normRange_pi (K := F) (A := K) i,
    units_normRange_congr e, units_normRange_pi (K := P) (A := P ⊗[F] K) i,
    units_normRange_congr d.coords, units_normRange_pi (K := P) (A := L) j]
  let := LocalField.FiniteExtension.normedField F P
  let := LocalField.FiniteExtension.valuativeRel F P
  let := LocalField.FiniteExtension.isLocalField F P
  let := ClassFieldTheory.Local.Artin.spectral_hasExtension F P
  exact norm_mem_iff_of_tensorField (Ideal.Quotient.mkₐ P d.m.asIdeal)
    (Ideal.Quotient.mkₐ_surjective P _) x

/-- The norm comparison for a finite scalar extension in any universe. -/
theorem norm_mem_iff_scalarExtension_of_finite {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (P : Type*) [Field P] [Algebra F P] [FiniteDimensional F P]
    {A : Type v} [CommRing A] [Algebra F A] {σ : A ≃ₐ[F] A} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (x : Pˣ) :
    x ∈ (Units.map (Algebra.norm P : (P ⊗[F] A) →* P)).range ↔
      Units.map (Algebra.norm F : P →* F) x ∈ (Units.map (Algebra.norm F : A →* F)).range := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F P
  have hint : IsIntegral F α := IsIntegral.of_finite F α
  let : Fact (Irreducible (minpoly F α)) := ⟨minpoly.irreducible hint⟩
  let Q := AdjoinRoot (minpoly F α)
  let e : Q ≃ₐ[F] P :=
    (IntermediateField.adjoinRootEquivAdjoin F hint).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let : FiniteDimensional F Q := LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  let Φ : (Q ⊗[F] A) ≃ₐ[F] (P ⊗[F] A) := Algebra.TensorProduct.congr e AlgEquiv.refl
  let eu : Qˣ ≃* Pˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  let Φu : (Q ⊗[F] A)ˣ ≃* (P ⊗[F] A)ˣ := Units.mapEquiv Φ.toRingEquiv.toMulEquiv
  let x' := eu.symm x
  have hx : Units.map (Algebra.norm F : Q →* F) x' = Units.map (Algebra.norm F : P →* F) x :=
    Units.ext (Algebra.norm_eq_of_algEquiv e.symm (x : P))
  have he : (algebraMap P (P ⊗[F] A)).comp (e.toRingEquiv : Q →+* P) =
      (Φ.toRingEquiv : _ →+* _).comp (algebraMap Q (Q ⊗[F] A)) := by
    refine RingHom.ext fun c => ?_
    change e c ⊗ₜ[F] (1 : A) = Φ (c ⊗ₜ[F] 1)
    simp [Φ]
  have hnorm (y : (Q ⊗[F] A)ˣ) :
      eu (Units.map (Algebra.norm Q : (Q ⊗[F] A) →* Q) y) =
        Units.map (Algebra.norm P : (P ⊗[F] A) →* P) (Φu y) := by
    apply Units.ext
    change e (Algebra.norm Q (y : Q ⊗[F] A)) = Algebra.norm P (Φ (y : Q ⊗[F] A))
    rw [Algebra.norm_eq_of_equiv_equiv e.toRingEquiv Φ.toRingEquiv he]
    exact e.toRingEquiv.apply_symm_apply _
  rw [← hx, ← norm_mem_iff_scalarExtension Q hσ x']
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Φu.symm y, eu.injective ?_⟩
    rw [hnorm, Φu.apply_symm_apply, hy, eu.apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨Φu y, ?_⟩
    rw [← hnorm, hy, eu.apply_symm_apply]

end Langlands.BaseChange
