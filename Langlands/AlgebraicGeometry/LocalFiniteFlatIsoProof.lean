import Langlands.AlgebraicGeometry.LocalFiniteFlatIso
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nakayama

/-! # The closed fibre detects isomorphisms between finite flat schemes: proof

`localFiniteFlatIso` proves `LocalFiniteFlatIsoStatement`. Both schemes are affine;
the closed-fibre hypothesis, tested on the closed fibres of the two coordinate
rings, makes the comparison map of coordinate rings bijective modulo the maximal
ideal, and Nakayama's lemma together with a section over the free target lifts
this to bijectivity. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry.LocalFiniteFlatIso

open AdicAffinePoints

/-- Nakayama's lemma for a linear map into a finite module over a local ring:
surjectivity modulo the maximal ideal implies surjectivity. -/
theorem surjective_of_surjective_mod {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N)
    (h : ∀ n : N, ∃ m : M, n - f m ∈ maximalIdeal R • (⊤ : Submodule R N)) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson ⊥) ?_
  intro n _
  obtain ⟨m, hm⟩ := h n
  have hn : n = f m + (n - f m) := by abel
  rw [hn]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self f m) hm

/-- An algebra map over a local ring from a finite algebra to a finite flat algebra is
bijective if it is surjective modulo the maximal ideal and every element whose image
lies in the extended maximal ideal itself lies in the extended maximal ideal. -/
theorem bijective_of_bijective_mod {R A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] [Module.Finite R B] [Module.Flat R B] (φ : A →ₐ[R] B)
    (hsurj : ∀ b : B, ∃ a : A, b - φ a ∈ (maximalIdeal R).map (algebraMap R B))
    (hinj : ∀ a : A, φ a ∈ (maximalIdeal R).map (algebraMap R B) →
      a ∈ (maximalIdeal R).map (algebraMap R A)) :
    Function.Bijective φ := by
  have hB := Ideal.smul_top_eq_map (S := B) (maximalIdeal R)
  have hA := Ideal.smul_top_eq_map (S := A) (maximalIdeal R)
  have : Module.Free R B := Module.free_of_flat_of_isLocalRing
  have hφs : Function.Surjective φ.toLinearMap :=
    surjective_of_surjective_mod φ.toLinearMap fun b ↦ by
      obtain ⟨a, ha⟩ := hsurj b
      refine ⟨a, ?_⟩
      rw [hB, Submodule.restrictScalars_mem]
      exact ha
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.toLinearMap LinearMap.id hφs
  have hs' : ∀ b, φ (s b) = b := fun b ↦ LinearMap.congr_fun hs b
  have hss : Function.Surjective s :=
    surjective_of_surjective_mod s fun a ↦ ⟨φ a, by
      rw [hA, Submodule.restrictScalars_mem]
      apply hinj
      rw [map_sub, hs', sub_self]
      exact zero_mem _⟩
  refine ⟨fun a a' h ↦ ?_, hφs⟩
  obtain ⟨b, rfl⟩ := hss a
  obtain ⟨b', rfl⟩ := hss a'
  rw [hs', hs'] at h
  rw [h]

/-- The affine case: the closed-fibre hypothesis for the spectra of finite flat
algebras makes the ring map bijective. -/
theorem bijective_of_closedFibre {R : Type u} [CommRing R] [IsLocalRing R]
    {A B : CommRingCat.{u}} (fA : CommRingCat.of R ⟶ A) (fB : CommRingCat.of R ⟶ B)
    (φ : A ⟶ B) (hφ : fA ≫ φ = fB) (hA : fA.hom.Finite) (hB : fB.hom.Finite)
    (hB' : fB.hom.Flat)
    (H : ∀ (Z : Scheme.{u}) (b : Z ⟶ quotientSpec (maximalIdeal R) 0) (x : Z ⟶ Spec A),
      x ≫ Spec.map fA = b ≫ quotientMap (maximalIdeal R) 0 →
      ∃! y : Z ⟶ Spec B, y ≫ Spec.map φ = x) :
    Function.Bijective φ.hom := by
  set IA : Ideal A := (maximalIdeal R).map fA.hom with hIA
  set IB : Ideal B := (maximalIdeal R).map fB.hom with hIB
  have hφc : φ.hom.comp fA.hom = fB.hom := by rw [← hφ]; rfl
  have hφ' : ∀ r, φ.hom (fA.hom r) = fB.hom r := fun r ↦ by rw [← hφc]; rfl
  have hpow : maximalIdeal R ^ (0 + 1) = maximalIdeal R := by rw [zero_add, pow_one]
  have hIAB : IA ≤ IB.comap φ.hom :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq (by rw [hIA, hIB, Ideal.map_map, hφc]))
  have hA₀ : maximalIdeal R ^ (0 + 1) ≤ IA.comap fA.hom := by
    rw [hpow]; exact Ideal.le_comap_map
  have hB₀ : maximalIdeal R ^ (0 + 1) ≤ IB.comap fB.hom := by
    rw [hpow]; exact Ideal.le_comap_map
  let πA : A ⟶ CommRingCat.of (A ⧸ IA) := CommRingCat.ofHom (Ideal.Quotient.mk IA)
  let πB : B ⟶ CommRingCat.of (B ⧸ IB) := CommRingCat.ofHom (Ideal.Quotient.mk IB)
  let βA : CommRingCat.of (R ⧸ maximalIdeal R ^ (0 + 1)) ⟶ CommRingCat.of (A ⧸ IA) :=
    CommRingCat.ofHom (Ideal.quotientMap IA fA.hom hA₀)
  let βB : CommRingCat.of (R ⧸ maximalIdeal R ^ (0 + 1)) ⟶ CommRingCat.of (B ⧸ IB) :=
    CommRingCat.ofHom (Ideal.quotientMap IB fB.hom hB₀)
  let φbar : CommRingCat.of (A ⧸ IA) ⟶ CommRingCat.of (B ⧸ IB) :=
    CommRingCat.ofHom (Ideal.quotientMap IB φ.hom hIAB)
  -- Test with the closed fibre of `Spec A` mapping to `Spec A`.
  have hxA : Spec.map πA ≫ Spec.map fA = Spec.map βA ≫ quotientMap (maximalIdeal R) 0 := by
    rw [quotientMap, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  obtain ⟨y, hy, -⟩ := H _ (Spec.map βA) (Spec.map πA) hxA
  set ψ := Spec.preimage y with hψdef
  have hy' : φ ≫ ψ = πA :=
    Spec.map_injective (by rw [Spec.map_comp, hψdef, Spec.map_preimage]; exact hy)
  have hψ : ∀ a, ψ.hom (φ.hom a) = Ideal.Quotient.mk IA a := fun a ↦ by
    have := congrArg (fun k ↦ k.hom a) hy'
    simpa [πA] using this
  have hψIB : IB ≤ RingHom.ker ψ.hom := by
    rw [hIB, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker, ← hφ' r, hψ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  have hinj : ∀ a, φ.hom a ∈ IB → a ∈ IA := fun a ha ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψ]
    exact hψIB ha
  -- Test with the closed fibre of `Spec B` mapping to `Spec A`.
  have hxB : (Spec.map πB ≫ Spec.map φ) ≫ Spec.map fA =
      Spec.map βB ≫ quotientMap (maximalIdeal R) 0 := by
    rw [quotientMap, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    simp [πB, βB, Ideal.quotientMap_mk, hφ']
  obtain ⟨_, -, huniq⟩ := H _ (Spec.map βB) (Spec.map πB ≫ Spec.map φ) hxB
  have h₁ := huniq (Spec.map πB) rfl
  have h₂ := huniq (Spec.map (ψ ≫ φbar)) (by
    show Spec.map (ψ ≫ φbar) ≫ Spec.map φ = Spec.map πB ≫ Spec.map φ
    rw [← Spec.map_comp, ← Spec.map_comp, ← Category.assoc, hy']
    congr 1)
  have h₃ : πB = ψ ≫ φbar := Spec.map_injective (h₁.trans h₂.symm)
  have hsurj : ∀ b, ∃ a, b - φ.hom a ∈ IB := fun b ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ.hom b)
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.eq]
    have := congrArg (fun k ↦ k.hom b) h₃
    simp only [πB, φbar, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      ← ha, Ideal.quotientMap_mk] at this
    exact this
  let _ := fA.hom.toAlgebra
  let _ := fB.hom.toAlgebra
  have : Module.Finite R A := hA
  have : Module.Finite R B := hB
  have : Module.Flat R B := hB'
  let φa : A →ₐ[R] B := { φ.hom with commutes' := hφ' }
  exact bijective_of_bijective_mod φa hsurj hinj

/-- The closed fibre detects isomorphisms between finite flat schemes over a
Noetherian local ring. -/
theorem localFiniteFlatIso : LocalFiniteFlatIsoStatement.{u} := by
  intro R _ _ _ X Y p q g hg _ _ _ _ H
  have : IsAffine X := isAffine_of_isAffineHom p
  have : IsAffine Y := isAffine_of_isAffineHom q
  set fA := Spec.preimage (X.isoSpec.inv ≫ p)
  set fB := Spec.preimage (Y.isoSpec.inv ≫ q)
  set φ := Spec.preimage (Y.isoSpec.inv ≫ g ≫ X.isoSpec.hom)
  have hfA : Spec.map fA = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have hfB : Spec.map fB = Y.isoSpec.inv ≫ q := Spec.map_preimage _
  have hφ : Spec.map φ = Y.isoSpec.inv ≫ g ≫ X.isoSpec.hom := Spec.map_preimage _
  have hcomp : fA ≫ φ = fB := Spec.map_injective (by
    rw [Spec.map_comp, hφ, hfA, hfB]
    simp [hg])
  have hAfin : fA.hom.Finite := (IsFinite.SpecMap_iff fA).mp (by rw [hfA]; infer_instance)
  have hBfin : fB.hom.Finite := (IsFinite.SpecMap_iff fB).mp (by rw [hfB]; infer_instance)
  have hBflat : fB.hom.Flat := Flat.SpecMap_iff.mp (by rw [hfB]; infer_instance)
  have hbij := bijective_of_closedFibre fA fB φ hcomp hAfin hBfin hBflat
    (fun Z b x hx ↦ by
      obtain ⟨y, hy, huniq⟩ := H Z b (x ≫ X.isoSpec.inv) (by rw [Category.assoc, ← hfA, hx])
      refine ⟨y ≫ Y.isoSpec.hom, ?_, fun y' hy' ↦ ?_⟩
      · rw [hφ]
        simp [reassoc_of% hy]
      · have hy'' : (y' ≫ Y.isoSpec.inv) ≫ g = x ≫ X.isoSpec.inv := by
          rw [hφ] at hy'
          rw [← hy']
          simp
        rw [← huniq _ hy'']
        simp)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbij
  have : IsIso (Y.isoSpec.inv ≫ g ≫ X.isoSpec.hom) := by rw [← hφ]; infer_instance
  have : IsIso (g ≫ X.isoSpec.hom) := IsIso.of_isIso_comp_left Y.isoSpec.inv _
  exact IsIso.of_isIso_comp_right g X.isoSpec.hom

end Langlands.AlgebraicGeometry.LocalFiniteFlatIso
