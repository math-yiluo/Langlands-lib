import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Relative dimension from first-order lifts

See `FirstOrderLiftsRelativeDimension.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

universe u v

namespace Langlands.AlgebraicGeometry.FirstOrderLifts

/-! ### A Yoneda argument for dimensions -/

/-- If the sets `Fin m → κᵏ` and `Hom_κ(W, κᵏ)` are in bijection naturally in all linear maps
`κᵏ → κˡ`, then `m` is the dimension of `W`. -/
theorem eq_finrank_of_natural {κ : Type u} [Field κ] {W : Type v} [AddCommGroup W]
    [Module κ W] [Module.Finite κ W] (m : ℕ)
    (Φ : ∀ k : ℕ, (Fin m → Fin k → κ) ≃ (W →ₗ[κ] (Fin k → κ)))
    (hΦ : ∀ (k l : ℕ) (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (c : Fin m → Fin k → κ),
      Φ l (fun i => h (c i)) = h ∘ₗ Φ k c) :
    m = Module.finrank κ W := by
  classical
  let c₀ : Fin m → Fin m → κ := fun i => Pi.single i 1
  let u : W →ₗ[κ] (Fin m → κ) := Φ m c₀
  let T : (Fin m → Fin 1 → κ) →ₗ[κ] (W →ₗ[κ] (Fin 1 → κ)) :=
    { toFun := fun c => Fintype.linearCombination κ c ∘ₗ u
      map_add' := fun c c' => by
        ext w j
        simp [Fintype.linearCombination_apply, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext w j
        simp [Fintype.linearCombination_apply, Finset.mul_sum, mul_left_comm] }
  have hT : ∀ c, T c = Φ 1 c := by
    intro c
    have hc : (fun i => Fintype.linearCombination κ c (c₀ i)) = c := by
      funext i
      simp [c₀]
    calc T c = Fintype.linearCombination κ c ∘ₗ Φ m c₀ := rfl
      _ = Φ 1 (fun i => Fintype.linearCombination κ c (c₀ i)) := (hΦ m 1 _ c₀).symm
      _ = Φ 1 c := by rw [hc]
  have hbij : Function.Bijective T := by
    have hTΦ : ⇑T = Φ 1 := funext hT
    rw [hTΦ]
    exact (Φ 1).bijective
  have hrank := (LinearEquiv.ofBijective T hbij).finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_linearMap] at hrank
  simpa using hrank

/-! ### Algebraic first-order lifts -/

section Algebraic

variable (κ : Type u) [Field κ] (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [Algebra A κ] [Algebra R κ] [IsScalarTower R A κ]

/-- The ring maps `A → κ ⊕ κᵏ` lifting `algebraMap A κ` and restricting to the constant lift on
`R`. -/
def AlgLift (k : ℕ) : Type u :=
  {ψ : A →+* TrivSqZeroExt κ (Fin k → κ) //
    (∀ a, (ψ a).fst = algebraMap A κ a) ∧
      ∀ r, ψ (algebraMap R A r) = TrivSqZeroExt.inl (algebraMap R κ r)}

variable {κ R A}

/-- Composition with `TrivSqZeroExt.map h`. -/
def AlgLift.map {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (ψ : AlgLift κ R A k) :
    AlgLift κ R A l :=
  ⟨(TrivSqZeroExt.map h).toRingHom.comp ψ.1,
    fun a => by simp [TrivSqZeroExt.fst_map, ψ.2.1 a],
    fun r => by simp [ψ.2.2 r]⟩

/-- The second coefficient of a lift is a derivation. -/
def AlgLift.derivation {k : ℕ} (ψ : AlgLift κ R A k) : Derivation R A (Fin k → κ) where
  toFun a := (ψ.1 a).snd
  map_add' a b := by simp
  map_smul' r a := by
    change (ψ.1 (r • a)).snd = r • (ψ.1 a).snd
    rw [Algebra.smul_def, map_mul, ψ.2.2 r, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_zero, add_zero, algebraMap_smul]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (ψ.1 (a * b)).snd = a • (ψ.1 b).snd + b • (ψ.1 a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, ψ.2.1 a, ψ.2.1 b, op_smul_eq_smul,
      algebraMap_smul, algebraMap_smul]

omit [IsScalarTower R A κ] in
theorem AlgLift.derivation_apply {k : ℕ} (ψ : AlgLift κ R A k) (a : A) :
    ψ.derivation a = (ψ.1 a).snd := rfl

/-- The lift attached to a derivation. -/
def AlgLift.ofDerivation {k : ℕ} (D : Derivation R A (Fin k → κ)) : AlgLift κ R A k :=
  ⟨{ toFun := fun a => TrivSqZeroExt.inl (algebraMap A κ a) + TrivSqZeroExt.inr (D a)
     map_one' := by ext <;> simp
     map_mul' := fun a b => by
       ext
       · simp
       · simp [D.leibniz, add_comm]
     map_zero' := by ext <;> simp
     map_add' := fun a b => by
       ext
       · simp
       · simp },
    fun a => by simp,
    fun r => by ext <;> simp [IsScalarTower.algebraMap_apply R A κ]⟩

/-- Lifts are the derivations. -/
def AlgLift.derivationEquiv (k : ℕ) : AlgLift κ R A k ≃ Derivation R A (Fin k → κ) where
  toFun ψ := ψ.derivation
  invFun D := AlgLift.ofDerivation D
  left_inv ψ := by
    apply Subtype.ext
    ext a
    · simp [AlgLift.ofDerivation, ψ.2.1 a]
    · simp [AlgLift.ofDerivation, AlgLift.derivation_apply]
  right_inv D := by
    ext a x
    change (TrivSqZeroExt.inl (algebraMap A κ a) + TrivSqZeroExt.inr (D a)).snd x = D a x
    simp

variable {m : ℕ} (b : Module.Basis (Fin m) A (Ω[A⁄R]))

/-- The coordinates of a lift: values of its Kähler map on a basis of `Ω[A⁄R]`. -/
def AlgLift.coordEquiv (k : ℕ) : AlgLift κ R A k ≃ (Fin m → Fin k → κ) :=
  (AlgLift.derivationEquiv k).trans
    ((KaehlerDifferential.linearMapEquivDerivation R A).symm.toEquiv.trans
      (b.constr ℕ).symm.toEquiv)

theorem AlgLift.coordEquiv_apply {k : ℕ} (ψ : AlgLift κ R A k) (i : Fin m) :
    AlgLift.coordEquiv b k ψ i = ψ.derivation.liftKaehlerDifferential (b i) := rfl

theorem AlgLift.coordEquiv_map {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (ψ : AlgLift κ R A k) (i : Fin m) :
    AlgLift.coordEquiv b l (AlgLift.map h ψ) i = h (AlgLift.coordEquiv b k ψ i) := by
  rw [AlgLift.coordEquiv_apply, AlgLift.coordEquiv_apply]
  have hcomp : (AlgLift.map h ψ).derivation.liftKaehlerDifferential =
      (h.restrictScalars A) ∘ₗ ψ.derivation.liftKaehlerDifferential := by
    ext a x
    simp
    exact congrFun (TrivSqZeroExt.snd_map h (ψ.1 a)) x
  rw [hcomp]
  rfl

end Algebraic

/-! ### First-order lifts of a point of a scheme -/

section Geometric

variable (κ : Type u) [Field κ]

/-- The projection `κ ⊕ κᵏ → κ` as a morphism of commutative rings. -/
abbrev fstMap (k : ℕ) :
    CommRingCat.of (TrivSqZeroExt κ (Fin k → κ)) ⟶ CommRingCat.of κ :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ (Fin k → κ)).toRingHom

/-- The structure map `κ → κ ⊕ κᵏ` as a morphism of commutative rings. -/
abbrev constMap (k : ℕ) :
    CommRingCat.of κ ⟶ CommRingCat.of (TrivSqZeroExt κ (Fin k → κ)) :=
  CommRingCat.ofHom (algebraMap κ (TrivSqZeroExt κ (Fin k → κ)))

/-- The map `κ ⊕ κᵏ → κ ⊕ κˡ` induced by a linear map `κᵏ → κˡ`. -/
abbrev tangentMap {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    CommRingCat.of (TrivSqZeroExt κ (Fin k → κ)) ⟶
      CommRingCat.of (TrivSqZeroExt κ (Fin l → κ)) :=
  CommRingCat.ofHom (TrivSqZeroExt.map h).toRingHom

/-- `κ ⊕ κᵏ` is finite-dimensional over `κ`, hence a noetherian ring. -/
instance isNoetherianRing_trivSqZeroExt (k : ℕ) :
    IsNoetherianRing (TrivSqZeroExt κ (Fin k → κ)) := by
  have : Module.Finite κ (TrivSqZeroExt κ (Fin k → κ)) :=
    inferInstanceAs (Module.Finite κ (κ × (Fin k → κ)))
  have : IsScalarTower κ (TrivSqZeroExt κ (Fin k → κ)) (TrivSqZeroExt κ (Fin k → κ)) :=
    ⟨fun a b c => by ext <;> simp <;> ring⟩
  have : IsNoetherian κ (TrivSqZeroExt κ (Fin k → κ)) := IsNoetherian.iff_fg.mpr inferInstance
  exact isNoetherian_of_tower κ this

theorem constMap_fstMap (k : ℕ) : constMap κ k ≫ fstMap κ k = 𝟙 _ := by
  ext x
  simp

theorem tangentMap_fstMap {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    tangentMap κ h ≫ fstMap κ l = fstMap κ k := by
  ext x
  simp [TrivSqZeroExt.fst_map]

theorem constMap_tangentMap {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    constMap κ k ≫ tangentMap κ h = constMap κ l := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (TrivSqZeroExt.map h).commutes x

/-- Every point of `Spec (κ ⊕ κᵏ)` comes from the point of `Spec κ`: the kernel of the
projection consists of square-zero elements. -/
theorem range_specMap_fstMap (k : ℕ) : Set.range (Spec.map (fstMap κ k)) = Set.univ := by
  have hsurj : Function.Surjective (fstMap κ k).hom := fun a =>
    ⟨TrivSqZeroExt.inl a, by simp⟩
  have hnil : (RingHom.ker (fstMap κ k).hom : Set (TrivSqZeroExt κ (Fin k → κ))) ⊆
      nilradical (TrivSqZeroExt κ (Fin k → κ)) := by
    intro x hx
    have hx0 : x.fst = 0 := by simpa using hx
    refine ⟨2, ?_⟩
    ext
    · simp [pow_two, hx0]
    · simp [pow_two, hx0]
  have h := range_comap_of_surjective _ (fstMap κ k).hom hsurj
  rw [(PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr hnil] at h
  exact h

variable {κ} {X S : Scheme.{u}} (f : X ⟶ S) (p : Spec (.of κ) ⟶ X)

/-- First-order lifts of the point `p : Spec κ ⟶ X` over `S` with tangent coefficients `κᵏ`:
morphisms `Spec (κ ⊕ κᵏ) ⟶ X` restricting to `p` on the closed point and lying over the
constant extension of `p ≫ f`. -/
abbrev Lift (k : ℕ) : Type u :=
  {g : Spec (.of (TrivSqZeroExt κ (Fin k → κ))) ⟶ X //
    Spec.map (fstMap κ k) ≫ g = p ∧ g ≫ f = Spec.map (constMap κ k) ≫ p ≫ f}

/-- Transport of first-order lifts along `TrivSqZeroExt.map h`. -/
def Lift.map {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (g : Lift f p k) : Lift f p l :=
  ⟨Spec.map (tangentMap κ h) ≫ g.1, by
    rw [← Category.assoc, ← Spec.map_comp, tangentMap_fstMap, g.2.1], by
    rw [Category.assoc, g.2.2, ← Category.assoc, ← Spec.map_comp, constMap_tangentMap]⟩

variable {f p} {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
  (e : V ≤ f ⁻¹ᵁ U)

include hU in
theorem specMap_fromSpec_comp {T : CommRingCat} (Ψ : Γ(X, V) ⟶ T) :
    Spec.map Ψ ≫ hV.fromSpec ≫ f = Spec.map (f.appLE U V e ≫ Ψ) ≫ hU.fromSpec := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, Spec.map_comp, Category.assoc]

theorem specMap_fromSpec_inj {T : CommRingCat} (Ψ₁ Ψ₂ : Γ(X, V) ⟶ T) :
    Spec.map Ψ₁ ≫ hV.fromSpec = Spec.map Ψ₂ ≫ hV.fromSpec ↔ Ψ₁ = Ψ₂ := by
  rw [cancel_mono, Spec.map_inj]

variable [Algebra Γ(S, U) Γ(X, V)] [Algebra Γ(X, V) κ] [Algebra Γ(S, U) κ]
  [IsScalarTower Γ(S, U) Γ(X, V) κ]
  (hφ : algebraMap Γ(S, U) Γ(X, V) = (f.appLE U V e).hom)
  (hp : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) κ)) ≫ hV.fromSpec = p)

include hp in
theorem Lift.range_subset {k : ℕ} (g : Lift f p k) :
    Set.range g.1 ⊆ Set.range hV.fromSpec := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ : y ∈ Set.range (Spec.map (fstMap κ k)) := by
    rw [range_specMap_fstMap]
    trivial
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) κ)) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, hp, ← Scheme.Hom.comp_apply, g.2.1]

/-- The ring map of a first-order lift, read off on the affine chart `V`. -/
def Lift.ringHom {k : ℕ} (g : Lift f p k) :
    Γ(X, V) ⟶ CommRingCat.of (TrivSqZeroExt κ (Fin k → κ)) :=
  Spec.preimage (IsOpenImmersion.lift hV.fromSpec g.1 (g.range_subset hV hp))

theorem Lift.specMap_ringHom {k : ℕ} (g : Lift f p k) :
    Spec.map (g.ringHom hV hp) ≫ hV.fromSpec = g.1 := by
  simp [Lift.ringHom]

include hU hφ in
/-- The algebraic lift attached to a first-order lift. -/
def Lift.toAlgLift {k : ℕ} (g : Lift f p k) : AlgLift κ Γ(S, U) Γ(X, V) k :=
  ⟨(g.ringHom hV hp).hom, by
    have h1 : g.ringHom hV hp ≫ fstMap κ k = CommRingCat.ofHom (algebraMap Γ(X, V) κ) := by
      rw [← specMap_fromSpec_inj hV, Spec.map_comp, Category.assoc, g.specMap_ringHom, hp,
        g.2.1]
    intro a
    exact congrArg (fun φ => φ.hom a) h1, by
    have h2 : f.appLE U V e ≫ g.ringHom hV hp =
        f.appLE U V e ≫ CommRingCat.ofHom (algebraMap Γ(X, V) κ) ≫ constMap κ k := by
      rw [← Spec.map_inj, ← cancel_mono hU.fromSpec, ← specMap_fromSpec_comp hU hV e,
        ← specMap_fromSpec_comp hU hV e, ← Category.assoc, g.specMap_ringHom, g.2.2, ← hp,
        Spec.map_comp]
      simp only [Category.assoc]
    intro r
    have h3 := congrArg (fun φ => φ.hom r) h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
    rw [hφ]
    refine h3.trans ?_
    change TrivSqZeroExt.inl (algebraMap Γ(X, V) κ ((f.appLE U V e).hom r)) = _
    rw [← hφ, ← IsScalarTower.algebraMap_apply]⟩

/-- The first-order lift attached to an algebraic lift. -/
def Lift.ofAlgLift (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (hφ : algebraMap Γ(S, U) Γ(X, V) = (f.appLE U V e).hom)
    (hp : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) κ)) ≫ hV.fromSpec = p) {k : ℕ}
    (ψ : AlgLift κ Γ(S, U) Γ(X, V) k) : Lift f p k :=
  ⟨Spec.map (CommRingCat.ofHom ψ.1) ≫ hV.fromSpec, by
    rw [← hp, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact ψ.2.1 a, by
    rw [Category.assoc, specMap_fromSpec_comp hU hV e, ← hp, Category.assoc,
      specMap_fromSpec_comp hU hV e, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [← hφ, ψ.2.2 r, IsScalarTower.algebraMap_apply Γ(S, U) Γ(X, V) κ r]
    rfl⟩

/-- First-order lifts of `p` are the algebraic lifts of `Γ(X, V) → κ` over `Γ(S, U)`. -/
def Lift.algLiftEquiv (k : ℕ) : Lift f p k ≃ AlgLift κ Γ(S, U) Γ(X, V) k where
  toFun g := g.toAlgLift hU hV e hφ hp
  invFun ψ := Lift.ofAlgLift hU hV e hφ hp ψ
  left_inv g := Subtype.ext (g.specMap_ringHom hV hp)
  right_inv ψ := by
    apply Subtype.ext
    have h := (specMap_fromSpec_inj hV ((Lift.ofAlgLift hU hV e hφ hp ψ).ringHom hV hp)
      (T := CommRingCat.of (TrivSqZeroExt κ (Fin k → κ))) (CommRingCat.ofHom ψ.1)).mp
      ((Lift.ofAlgLift hU hV e hφ hp ψ).specMap_ringHom hV hp)
    exact congrArg CommRingCat.Hom.hom h

theorem Lift.algLiftEquiv_symm_map {k l : ℕ} (h : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (ψ : AlgLift κ Γ(S, U) Γ(X, V) k) :
    (Lift.algLiftEquiv hU hV e hφ hp l).symm (AlgLift.map h ψ) =
      Lift.map f p h ((Lift.algLiftEquiv hU hV e hφ hp k).symm ψ) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.map h).toRingHom.comp ψ.1)) ≫
      hV.fromSpec = Spec.map (tangentMap κ h) ≫ Spec.map (CommRingCat.ofHom ψ.1) ≫ hV.fromSpec
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

end Geometric

/-- A standard-smooth algebra of relative dimension `m` has a Kähler basis indexed by
`Fin m`. -/
theorem standardSmooth_kaehlerBasis (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (m : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension m R A] :
    Nonempty (Module.Basis (Fin m) A (Ω[A⁄R])) := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ :=
    (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension m R A).out
  let := hσ
  let := hι
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = m := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
    simpa only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hP
  exact ⟨P.basisKaehler.reindex (Fintype.equivFinOfCardEq hc)⟩

/-- **Relative dimension from first-order lifts.** Let `f : X ⟶ S` be standard smooth of
relative dimension `m` on an affine chart `V ⊆ f⁻¹ U` containing the image of a point
`p : Spec κ ⟶ X`. If the first-order lifts of `p` with coefficients `κᵏ` are identified with
`Hom_κ(W, κᵏ)` for a finite-dimensional `W`, naturally in all linear maps `κᵏ → κˡ`, then
`m = dim W`. -/
theorem relativeDimension_eq_finrank {X S : Scheme.{u}} (f : X ⟶ S) {κ : Type u} [Field κ]
    (p : Spec (.of κ) ⟶ X) {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) (hpV : Set.range p ⊆ V) (m : ℕ)
    (hm : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m)
    {W : Type v} [AddCommGroup W] [Module κ W] [Module.Finite κ W]
    (Θ : ∀ k : ℕ, Lift f p k ≃ (W →ₗ[κ] (Fin k → κ)))
    (hΘ : ∀ (k l : ℕ) (h : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (g : Lift f p k),
      Θ l (Lift.map f p h g) = h ∘ₗ Θ k g) :
    m = Module.finrank κ W := by
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension m Γ(S, U) Γ(X, V) := hm
  obtain ⟨b⟩ := standardSmooth_kaehlerBasis Γ(S, U) Γ(X, V) m
  have hpV' : Set.range p ⊆ Set.range hV.fromSpec := by
    rwa [hV.range_fromSpec]
  let ε := Spec.preimage (IsOpenImmersion.lift hV.fromSpec p hpV')
  let : Algebra Γ(X, V) κ := ε.hom.toAlgebra
  let : Algebra Γ(S, U) κ := (ε.hom.comp (f.appLE U V e).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(X, V) κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hp : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) κ)) ≫ hV.fromSpec = p := by
    change Spec.map (CommRingCat.ofHom ε.hom) ≫ hV.fromSpec = p
    simp [ε]
  let G := fun k => Lift.algLiftEquiv (κ := κ) hU hV e rfl hp k
  refine eq_finrank_of_natural m
    (fun k => ((G k).trans (AlgLift.coordEquiv b k)).symm.trans (Θ k)) ?_
  intro k l h c
  have hc : (AlgLift.coordEquiv b l).symm (fun i => h (c i)) =
      AlgLift.map h ((AlgLift.coordEquiv b k).symm c) := by
    rw [Equiv.symm_apply_eq]
    funext i
    rw [AlgLift.coordEquiv_map, Equiv.apply_symm_apply]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply]
  rw [hc, Lift.algLiftEquiv_symm_map, hΘ]

end Langlands.AlgebraicGeometry.FirstOrderLifts
