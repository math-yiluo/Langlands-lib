import Langlands.GroupScheme.IntegralGaloisCocycle
import Langlands.GroupScheme.AffineWeilUnit
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.LocalRing.Quotient

/-! # Galois cocycles modulo an ideal of a finite local cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace ResidueCocycle

open Langlands.AlgebraicGeometry.PointTopology

/-- **Lang's theorem for Galois cocycles over a finite field.** -/
theorem exists_coboundary_finiteField (k : Type u) [Field k] [Finite k]
    (H : GroupScheme (Spec (CommRingCat.of k))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hconn : ConnectedSpace H.X.left)
    (κ : Type u) [Field κ] [Algebra k κ] [Module.Finite k κ]
    {Γ : Type u} [Group Γ] [Finite Γ] (ρ : Γ →* (κ ≃ₐ[k] κ))
    (hcard : Nat.card Γ = Module.finrank k κ) (hinj : Function.Injective ρ)
    (c : Γ → H.affinePoints (CommAlgCat.of k κ)) (hc : GaloisRingCover.IsCrossed ρ H c) :
    ∃ f : H.affinePoints (CommAlgCat.of k κ),
      ∀ g : Γ, c g = f * (GaloisRingCover.conjugate H (ρ g) f)⁻¹ := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hfaithful : ∀ g : Γ, (∀ x : κ, residue κ (ρ g x) = residue κ x) → g = 1 := by
    intro g hg
    apply hinj
    rw [map_one]
    ext x
    exact (residue κ).injective (hg x)
  have hbij := GaloisRingCover.tensorHom_bijective ρ hcard hfaithful
  have hff : (CommRingCat.ofHom (algebraMap k κ)).hom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  have : IsAffine (GaloisRingCover.cover k κ).left := by
    change IsAffine (Spec _)
    infer_instance
  have : Flat (GaloisRingCover.cover k κ).hom := hflat
  have : Surjective (GaloisRingCover.cover k κ).hom := hsurj
  exact GaloisRingCover.exists_coboundary_of_isTrivial ρ H hbij c hc
    (finiteFieldCocycleVanishing k H hconn _ _)


section Residue

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- An `R`-algebra automorphism of an algebra over the residue field is linear over the
residue field. -/
def residueAlgEquiv {κ : Type u} [CommRing κ] [Algebra R κ] [Algebra (ResidueField R) κ]
    [IsScalarTower R (ResidueField R) κ] (σ : κ ≃ₐ[R] κ) : κ ≃ₐ[ResidueField R] κ :=
  { σ.toRingEquiv with
    commutes' := fun x => by
      obtain ⟨r, rfl⟩ := residue_surjective x
      change σ (algebraMap (ResidueField R) κ (algebraMap R (ResidueField R) r)) = _
      rw [← IsScalarTower.algebraMap_apply, σ.commutes, IsScalarTower.algebraMap_apply R
        (ResidueField R) κ]
      rfl }

/-- `residueAlgEquiv` as a group homomorphism. -/
def residueAlgEquivHom (κ : Type u) [CommRing κ] [Algebra R κ] [Algebra (ResidueField R) κ]
    [IsScalarTower R (ResidueField R) κ] : (κ ≃ₐ[R] κ) →* (κ ≃ₐ[ResidueField R] κ) where
  toFun := residueAlgEquiv
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

/-- **Lang's theorem for Galois cocycles with residue-field values.** Let `R` be a local ring
with finite residue field `k` and `H` a smooth affine group scheme over `R` whose special fibre
is connected. Let `κ` be a finite field extension of `k`, with a finite group `Γ` of
`R`-algebra automorphisms of order `[κ : k]`. Every crossed homomorphism `Γ → H(κ)` is a
coboundary. -/
theorem exists_coboundary_residue [Finite (ResidueField R)]
    (H : GroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hconn : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap R (ResidueField R))).obj H).X.left)
    (κ : Type u) [Field κ] [Algebra R κ] [Algebra (ResidueField R) κ]
    [IsScalarTower R (ResidueField R) κ] [Module.Finite (ResidueField R) κ]
    {Γ : Type u} [Group Γ] [Finite Γ] (ρ : Γ →* (κ ≃ₐ[R] κ))
    (hcard : Nat.card Γ = Module.finrank (ResidueField R) κ) (hinj : Function.Injective ρ)
    (c : Γ → H.affinePoints (CommAlgCat.of R κ)) (hc : GaloisRingCover.IsCrossed ρ H c) :
    ∃ f : H.affinePoints (CommAlgCat.of R κ),
      ∀ g : Γ, c g = f * (GaloisRingCover.conjugate H (ρ g) f)⁻¹ := by
  let k := ResidueField R
  let Hk := (GroupScheme.baseChange (Spec.algebraMap R k)).obj H
  have : Smooth Hk.X.hom := by
    change Smooth (pullback.snd H.X.hom (Spec.algebraMap R k))
    infer_instance
  have : IsAffineHom Hk.X.hom := by
    change IsAffineHom (pullback.snd H.X.hom (Spec.algebraMap R k))
    infer_instance
  let e := affinePointsBaseChangeMulEquiv R k κ H
  let ρk : Γ →* (κ ≃ₐ[k] κ) := (residueAlgEquivHom κ).comp ρ
  have hconj : ∀ (g : Γ) (p : H.affinePoints (CommAlgCat.of R κ)),
      GaloisRingCover.conjugate Hk (ρk g) (e p) = e (GaloisRingCover.conjugate H (ρ g) p) :=
    fun g p => affinePointsBaseChangeMulEquiv_naturality R k κ κ H (ρk g).toAlgHom p
  have hinjk : Function.Injective ρk := by
    intro g h hgh
    apply hinj
    ext x
    exact AlgEquiv.congr_fun hgh x
  have hck : GaloisRingCover.IsCrossed ρk Hk (fun g => e (c g)) := by
    intro g h
    simp only
    rw [hc g h, map_mul, hconj]
  obtain ⟨f', hf'⟩ := exists_coboundary_finiteField k Hk hconn κ ρk hcard hinjk _ hck
  refine ⟨e.symm f', fun g => ?_⟩
  apply e.injective
  rw [hf' g, map_mul, map_inv, ← hconj, MulEquiv.apply_symm_apply]

omit [IsLocalRing R] in
/-- **Lifting points along an adically complete surjection.** For a smooth affine group scheme
`H` over `R` and a surjection `π : B → κ` of `R`-algebras whose kernel is an ideal for which `B` is
adically complete, every point of `H` with values in `κ` lifts to a point with values in `B`. -/
theorem affinePointMap_surjective_of_isAdicComplete
    (H : GroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {B κ : Type u} [CommRing B] [CommRing κ] [Algebra R B] [Algebra R κ] (π : B →ₐ[R] κ)
    (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) B] :
    Function.Surjective (H.affinePointMap (CommAlgCat.ofHom π)) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  intro y
  obtain ⟨x, hx⟩ := surjective_changeRing_of_isAdicComplete (CommRingCat.of R) H.X B
    (RingHom.ker π) (H.affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) y)
  let x' : H.affinePoints (CommAlgCat.of R B) := x
  refine ⟨x', ?_⟩
  have hπe : π = e.toAlgHom.comp (Ideal.Quotient.mkₐ R (RingHom.ker π)) := by
    ext b
    rfl
  have hx' : H.affinePointMap (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (RingHom.ker π))) x' =
      H.affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) y := hx
  have hee : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R κ := by
    ext z
    exact e.apply_symm_apply z
  calc H.affinePointMap (CommAlgCat.ofHom π) x'
      = H.affinePointMap (CommAlgCat.ofHom e.toAlgHom)
          (H.affinePointMap (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (RingHom.ker π))) x') := by
        have h : CommAlgCat.ofHom π = CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (RingHom.ker π)) ≫
            CommAlgCat.ofHom e.toAlgHom := by
          rw [← CommAlgCat.ofHom_comp]
          exact congrArg CommAlgCat.ofHom hπe
        rw [h, affinePointMap_comp, MonoidHom.comp_apply]
    _ = H.affinePointMap (CommAlgCat.ofHom e.toAlgHom)
          (H.affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) y) := by rw [hx']
    _ = y := by
        rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, hee]
        exact congrFun (congrArg DFunLike.coe (affinePointMap_id H _)) y

end Residue

section Graded

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {B : Type u} [CommRing B] [IsLocalRing B] [Algebra R B] [IsLocalHom (algebraMap R B)]

variable (R B) in
/-- The residue map of `B`, as a homomorphism of `R`-algebras. -/
abbrev residueAlgHom : B →ₐ[R] ResidueField B := IsScalarTower.toAlgHom R B (ResidueField B)

omit [IsLocalRing R] [IsLocalHom (algebraMap R B)] in
theorem ker_residueAlgHom : RingHom.ker (residueAlgHom R B) = maximalIdeal B := by
  ext x
  change residue B x = 0 ↔ _
  exact residue_eq_zero_iff x

/-- The action induced on the residue field. -/
def residueAction {Γ : Type u} [Group Γ] (ρ : Γ →* (B ≃ₐ[R] B)) :
    Γ →* (ResidueField B ≃ₐ[R] ResidueField B) where
  toFun g := ResidueField.mapAlgEquiv (ρ g)
  map_one' := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    simp
  map_mul' g h := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    simp

omit [IsLocalRing R] [IsLocalHom (algebraMap R B)] in
@[simp] theorem residueAction_residue {Γ : Type u} [Group Γ] (ρ : Γ →* (B ≃ₐ[R] B)) (g : Γ)
    (x : B) : residueAction ρ g (residue B x) = residue B (ρ g x) := rfl

omit [IsLocalRing R] [IsLocalHom (algebraMap R B)] in
/-- Reduction to the residue field intertwines the two actions on points. -/
theorem reduction_conjugate (H : GroupScheme (Spec (CommRingCat.of R)))
    {Γ : Type u} [Group Γ] (ρ : Γ →* (B ≃ₐ[R] B)) (g : Γ)
    (p : H.affinePoints (CommAlgCat.of R B)) :
    H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B))
        (GaloisRingCover.conjugate H (ρ g) p) =
      GaloisRingCover.conjugate H (residueAction ρ g)
        (H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) p) := by
  simp only [GaloisRingCover.conjugate]
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← affinePointMap_comp,
    ← affinePointMap_comp, ← CommAlgCat.ofHom_comp, ← CommAlgCat.ofHom_comp]
  have h : (residueAlgHom R B).comp (ρ g).toAlgHom =
      (residueAction ρ g).toAlgHom.comp (residueAlgHom R B) := by
    ext x
    rfl
  rw [h]

/-- **Graded cocycles modulo the maximal ideal.** Let `R` be a local ring with finite residue
field and `H` a smooth affine group scheme over `R` with connected special fibre. Let `B` be a
local `R`-algebra, finite over `R` and complete for its maximal ideal, with a finite group `Γ` of
`R`-algebra automorphisms of order the residue degree, acting faithfully on the residue field of
`B`. If a family `c : Γ → H(B)` satisfies the cocycle identity after reduction to the residue
field of `B`, then it agrees with a coboundary after reduction. -/
theorem exists_reduction_coboundary [Finite (ResidueField R)]
    (H : GroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (hconn : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap R (ResidueField R))).obj H).X.left)
    [Module.Finite R B] [IsAdicComplete (maximalIdeal B) B]
    {Γ : Type u} [Group Γ] [Finite Γ] (ρ : Γ →* (B ≃ₐ[R] B))
    (hcard : Nat.card Γ = Module.finrank (ResidueField R) (ResidueField B))
    (hfaithful : ∀ g : Γ, (∀ x : B, residue B (ρ g x) = residue B x) → g = 1)
    (c : Γ → H.affinePoints (CommAlgCat.of R B))
    (hc : ∀ g h, H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) (c (g * h)) =
      H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B))
        (c g * GaloisRingCover.conjugate H (ρ g) (c h))) :
    ∃ f : H.affinePoints (CommAlgCat.of R B), ∀ g,
      H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) (c g) =
        H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B))
          (f * (GaloisRingCover.conjugate H (ρ g) f)⁻¹) := by
  set red := H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) with hred
  have hinj : Function.Injective (residueAction ρ) := by
    refine (injective_iff_map_eq_one _).mpr fun g hg => hfaithful g fun x => ?_
    have := AlgEquiv.congr_fun hg (residue B x)
    rw [residueAction_residue] at this
    exact this
  have hcr : GaloisRingCover.IsCrossed (residueAction ρ) H (fun g => red (c g)) := by
    intro g h
    simp only
    rw [hc g h, map_mul, hred, reduction_conjugate]
  obtain ⟨f₀, hf₀⟩ := exists_coboundary_residue H hconn (ResidueField B) (residueAction ρ) hcard
    hinj _ hcr
  have : IsAdicComplete (RingHom.ker (residueAlgHom R B)) B := by
    rw [ker_residueAlgHom]
    infer_instance
  obtain ⟨f, hf⟩ := affinePointMap_surjective_of_isAdicComplete H (residueAlgHom R B)
    residue_surjective f₀
  refine ⟨f, fun g => ?_⟩
  rw [map_mul, map_inv, hred, reduction_conjugate, hf]
  exact hf₀ g

/-- For a finite free local algebra whose maximal ideal is generated by that of the base, the
residue degree is the rank. -/
theorem finrank_residueField_eq [Module.Free R B] [Module.Finite R B]
    (h : maximalIdeal B = (maximalIdeal R).map (algebraMap R B)) :
    Module.finrank (ResidueField R) (ResidueField B) = Module.finrank R B := by
  rw [← IsLocalRing.finrank_quotient_map (R := R) (S := B)]
  let : Module (R ⧸ maximalIdeal R) (ResidueField B) :=
    inferInstanceAs (Module (ResidueField R) (ResidueField B))
  let e : (B ⧸ (maximalIdeal R).map (algebraMap R B)) ≃ₗ[R ⧸ maximalIdeal R]
      ResidueField B :=
    { Ideal.quotEquivOfEq h.symm with
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  exact e.finrank_eq.symm

end Graded

section Complete

variable {R : Type u} [CommRing R] (H : GroupScheme (Spec (CommRingCat.of R)))
  {B : Type u} [CommRing B] [Algebra R B] (J : Ideal B)

/-- Reduction of points modulo a power of an ideal of the coefficients. -/
abbrev powReduction (n : ℕ) :
    H.affinePoints (CommAlgCat.of R B) →* H.affinePoints (CommAlgCat.of R (B ⧸ J ^ n)) :=
  H.affinePointMap (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (J ^ n)))

/-- Two points have the same image under a coefficient map exactly when all their coordinates
do. -/
theorem affinePointMap_eq_iff [IsAffine H.X.left] {C : Type u} [CommRing C] [Algebra R C]
    (π : B →ₐ[R] C) (y₁ y₂ : H.affinePoints (CommAlgCat.of R B)) :
    H.affinePointMap (CommAlgCat.ofHom π) y₁ = H.affinePointMap (CommAlgCat.ofHom π) y₂ ↔
      ∀ a, π (H.affinePointEvaluation _ y₁ a) = π (H.affinePointEvaluation _ y₂ a) := by
  constructor
  · intro h a
    have := congrArg (fun z => H.affinePointEvaluation _ z a) h
    exact (affinePointEvaluation_map H (CommAlgCat.ofHom π) y₁ a).symm.trans
      (this.trans (affinePointEvaluation_map H (CommAlgCat.ofHom π) y₂ a))
  · intro h
    apply H.affinePointEvaluation_injective
    funext a
    exact (affinePointEvaluation_map H (CommAlgCat.ofHom π) y₁ a).trans
      ((h a).trans (affinePointEvaluation_map H (CommAlgCat.ofHom π) y₂ a).symm)

/-- Congruence modulo a power of `J` is congruence of all coordinates. -/
theorem powReduction_eq_iff [IsAffine H.X.left] (n : ℕ)
    (y₁ y₂ : H.affinePoints (CommAlgCat.of R B)) :
    powReduction H J n y₁ = powReduction H J n y₂ ↔
      ∀ a, H.affinePointEvaluation _ y₁ a - H.affinePointEvaluation _ y₂ a ∈ J ^ n := by
  rw [powReduction, affinePointMap_eq_iff]
  exact forall_congr' fun a => Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _

/-- **Points over an adically complete ring are limits.** A compatible family of points modulo
the powers of `J` comes from a single point with values in `B`. -/
theorem exists_affinePoint_of_compatible [IsAffine H.X.left] [IsAdicComplete J B]
    (q : ∀ n : ℕ, H.affinePoints (CommAlgCat.of R (B ⧸ J ^ n)))
    (hq : ∀ {m n : ℕ} (hle : m ≤ n), H.affinePointMap (CommAlgCat.ofHom
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := J) hle))) (q n) = q m) :
    ∃ s : H.affinePoints (CommAlgCat.of R B), ∀ n, powReduction H J n s = q n := by
  let f : ∀ n : ℕ, AffineCoordinateRing (CommRingCat.of R) H.X →ₐ[R] B ⧸ J ^ n := fun n =>
    (affineSchemePointEquiv (CommRingCat.of R) H.X (B ⧸ J ^ n) (q n)).toAlgHom
  have hf : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := J) hle)).comp (f n) = f m := by
    intro m n hle
    have h := congrArg (affineSchemePointEquiv (CommRingCat.of R) H.X (B ⧸ J ^ m)) (hq hle)
    have h2 := affineSchemePointEquiv_changeRing (CommRingCat.of R) H.X (B ⧸ J ^ n) (B ⧸ J ^ m)
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := J) hle)) (q n)
    ext a
    have h3 := congrArg (fun p : AlgPoint _ _ _ => p a) (h2.symm.trans h)
    exact h3
  refine ⟨(affineSchemePointEquiv (CommRingCat.of R) H.X B).symm
    (AlgPoint.ofAlgHom (IsAdicComplete.liftAlgHom J f hf)), fun n => ?_⟩
  apply (affineSchemePointEquiv (CommRingCat.of R) H.X (B ⧸ J ^ n)).injective
  have h2 := affineSchemePointEquiv_changeRing (CommRingCat.of R) H.X B (B ⧸ J ^ n)
    (Ideal.Quotient.mkₐ R (J ^ n)) ((affineSchemePointEquiv (CommRingCat.of R) H.X B).symm
      (AlgPoint.ofAlgHom (IsAdicComplete.liftAlgHom J f hf)))
  refine h2.trans ?_
  rw [Equiv.apply_symm_apply]
  apply AlgPoint.ext
  intro a
  exact IsAdicComplete.mk_liftAlgHom J f hf n a

/-- **Completeness of the congruence filtration.** Over an adically complete ring, a sequence of
points `b n` lying in the `n`-th congruence kernels has a convergent sequence of partial products:
some point agrees with the `n`-th partial product modulo `J ^ n`, for every `n`. -/
theorem exists_limit_partialProd [IsAffine H.X.left] [IsAdicComplete J B]
    (b : ℕ → H.affinePoints (CommAlgCat.of R B)) (hb : ∀ n, powReduction H J n (b n) = 1)
    (p : ℕ → H.affinePoints (CommAlgCat.of R B))
    (hp : ∀ n, p (n + 1) = p n * b n) :
    ∃ s : H.affinePoints (CommAlgCat.of R B), ∀ n, powReduction H J n s = powReduction H J n (p n) := by
  have hfac : ∀ {m n : ℕ} (hle : m ≤ n) (x : H.affinePoints (CommAlgCat.of R B)),
      H.affinePointMap (CommAlgCat.ofHom
        (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := J) hle))) (powReduction H J n x) =
        powReduction H J m x := by
    intro m n hle x
    simp only [powReduction]
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← CommAlgCat.ofHom_comp]
    rfl
  have hstep : ∀ m k, powReduction H J m (p (m + k)) = powReduction H J m (p m) := by
    intro m k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, hp, map_mul, ih]
      have hle : m ≤ m + k := Nat.le_add_right m k
      rw [← hfac hle (b (m + k)), hb, map_one, mul_one]
  obtain ⟨s, hs⟩ := exists_affinePoint_of_compatible H J (fun n => powReduction H J n (p n))
    (fun {m n} hle => by
      rw [hfac hle]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hstep m k)
  exact ⟨s, hs⟩

/-- Points of a smooth affine group scheme with values in a finite ring form a finite set. -/
theorem finite_affinePoints [Smooth H.X.hom] [IsAffine H.X.left] (κ : Type u) [CommRing κ]
    [Algebra R κ] [Finite κ] : Finite (H.affinePoints (CommAlgCat.of R κ)) := by
  classical
  have := smooth_affineCoordinateRing (CommRingCat.of R) H.X
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R
    (AffineCoordinateRing (CommRingCat.of R) H.X)).out
  let ev : H.affinePoints (CommAlgCat.of R κ) → (s → κ) := fun x i =>
    affineSchemePointEquiv (CommRingCat.of R) H.X κ x i
  refine Finite.of_injective ev fun x y hxy => ?_
  apply (affineSchemePointEquiv (CommRingCat.of R) H.X κ).injective
  have h : (affineSchemePointEquiv (CommRingCat.of R) H.X κ x).toAlgHom =
      (affineSchemePointEquiv (CommRingCat.of R) H.X κ y).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    exact congrFun hxy ⟨a, ha⟩
  apply AlgPoint.ext
  intro a
  exact AlgHom.congr_fun h a

end Complete

section ResidueReduction

variable {R : Type u} [CommRing R] (H : GroupScheme (Spec (CommRingCat.of R))) [IsAffine H.X.left]
  {B : Type u} [CommRing B] [IsLocalRing B] [Algebra R B]

/-- Reduction modulo the first power of the maximal ideal is reduction to the residue field. -/
theorem powReduction_one_eq_iff (y₁ y₂ : H.affinePoints (CommAlgCat.of R B)) :
    powReduction H (maximalIdeal B) 1 y₁ = powReduction H (maximalIdeal B) 1 y₂ ↔
      H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) y₁ =
        H.affinePointMap (CommAlgCat.ofHom (residueAlgHom R B)) y₂ := by
  rw [powReduction_eq_iff, affinePointMap_eq_iff, pow_one]
  refine forall_congr' fun a => ?_
  change _ ↔ Ideal.Quotient.mk (maximalIdeal B) _ = Ideal.Quotient.mk (maximalIdeal B) _
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).symm

omit [IsLocalRing B] in
/-- Reduction modulo the zeroth power identifies all points. -/
theorem powReduction_zero (J : Ideal B) (y : H.affinePoints (CommAlgCat.of R B)) :
    powReduction H J 0 y = 1 := by
  rw [← map_one (powReduction H J 0), powReduction_eq_iff]
  intro a
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

end ResidueReduction

end ResidueCocycle

end Langlands.GroupScheme
