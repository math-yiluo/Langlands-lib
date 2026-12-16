import Langlands.AlgebraicGeometry.DvrFiniteFlatLifting
import Langlands.AlgebraicGeometry.AffineQuotientPullback
import Langlands.CommutativeAlgebra.AdicAlgHomLifting
import Langlands.CommutativeAlgebra.AdicAlgHomLiftingProof
import Langlands.CommutativeAlgebra.DvrIntegralDiagonalProof
import Langlands.AnthropicFLT.Theorems.Thm_IsAdicComplete_of_module_finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module

/-! # Uniform lifting into a finite flat scheme with étale generic fibre: proof

The proof passes to affine models `X ≅ Spec A` and `Y ≅ Spec C`, identifies the thickenings
of `Y` with spectra of quotients of `C`, and solves the resulting problem for `R`-algebra
maps `A → C` with the integral diagonal and the algebraic lifting statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

noncomputable section

namespace Langlands.AlgebraicGeometry

open AdicAffinePoints Langlands.CommutativeAlgebra

namespace DvrFiniteFlatLifting

section Thickening

variable {R : Type u} [CommRing R] (I : Ideal R)

instance mono_quotientMap (n : ℕ) : Mono (quotientMap I n) := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) Ideal.Quotient.mk_surjective
  unfold quotientMap
  infer_instance

/-- The closed immersion of the `n`th adic thickening in the `N`th one. -/
def quotientTransition {n N : ℕ} (h : n ≤ N) : quotientSpec I n ⟶ quotientSpec I N :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow I (Nat.add_le_add_right h 1)))

@[reassoc (attr := simp)]
lemma quotientTransition_quotientMap {n N : ℕ} (h : n ≤ N) :
    quotientTransition I h ≫ quotientMap I N = quotientMap I n := by
  unfold quotientTransition quotientMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]

/-- The inclusion of the `n`th thickening of `Y` in its `N`th thickening. -/
def thickeningInclusion {n N : ℕ} (h : n ≤ N) {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) :
    pullback (quotientMap I n) q ⟶ pullback (quotientMap I N) q :=
  pullback.lift (pullback.fst _ _ ≫ quotientTransition I h) (pullback.snd _ _)
    (by rw [Category.assoc, quotientTransition_quotientMap, pullback.condition])

@[reassoc (attr := simp)]
lemma thickeningInclusion_snd {n N : ℕ} (h : n ≤ N) {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) :
    thickeningInclusion I h q ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- Agreement after every test map whose structure map factors through the `n`th thickening
is agreement on the `n`th thickening of `Y`. -/
theorem agreement_iff {n N : ℕ} (h : n ≤ N) {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) (F : pullback (quotientMap I N) q ⟶ X) (g : Y ⟶ X) :
    (∀ (Z : Scheme.{u}) (z : Z ⟶ pullback (quotientMap I N) q),
      FactorsModPow I n (z ≫ pullback.snd _ q ≫ q) → z ≫ pullback.snd _ q ≫ g = z ≫ F) ↔
    thickeningInclusion I h q ≫ pullback.snd _ q ≫ g = thickeningInclusion I h q ≫ F := by
  constructor
  · intro H
    apply H
    unfold FactorsModPow
    exact ⟨pullback.fst _ _, by rw [thickeningInclusion_snd_assoc, pullback.condition]⟩
  · rintro H Z z ⟨b, hb⟩
    let w : Z ⟶ pullback (quotientMap I n) q :=
      pullback.lift b (z ≫ pullback.snd _ q) (by rw [hb, Category.assoc])
    have hw : w ≫ thickeningInclusion I h q = z := by
      rw [← cancel_mono (pullback.snd (quotientMap I N) q), Category.assoc,
        thickeningInclusion_snd, pullback.lift_snd]
    rw [← hw]
    simp only [Category.assoc]
    rw [H]

end Thickening

section Models

variable {R : Type u} [CommRing R]

/-- An affine scheme over `Spec R` is the spectrum of an `R`-algebra. -/
theorem exists_algebra_model {X : Scheme.{u}} [IsAffine X] (p : X ⟶ Spec (CommRingCat.of R)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (e : X ≅ Spec (CommRingCat.of A)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p := by
  let φ : CommRingCat.of R ⟶ Γ(X, ⊤) := Spec.preimage (X.isoSpec.inv ≫ p)
  let : Algebra R Γ(X, ⊤) := φ.hom.toAlgebra
  refine ⟨Γ(X, ⊤), inferInstance, this, X.isoSpec, ?_⟩
  have : CommRingCat.ofHom (algebraMap R Γ(X, ⊤)) = φ := rfl
  rw [this, Spec.map_preimage, Iso.hom_inv_id_assoc]

variable {A : Type u} [CommRing A] [Algebra R A] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of R)}

/-- A finite structure morphism makes the model algebra module-finite. -/
theorem moduleFinite_of_isFinite (e : X ≅ Spec (CommRingCat.of A))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p) (hp : IsFinite p) :
    Module.Finite R A := by
  have h : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap R A)) = e.inv ≫ p by
      rw [← he, Iso.inv_hom_id_assoc]]
    infer_instance
  rw [IsFinite.SpecMap_iff] at h
  exact RingHom.finite_algebraMap.mp h

/-- A flat structure morphism makes the model algebra flat. -/
theorem moduleFlat_of_flat (e : X ≅ Spec (CommRingCat.of A))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p) (hp : Flat p) :
    Module.Flat R A := by
  have h : Flat (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap R A)) = e.inv ≫ p by
      rw [← he, Iso.inv_hom_id_assoc]]
    infer_instance
  rw [Flat.SpecMap_iff] at h
  exact RingHom.flat_algebraMap_iff.mp h

/-- An étale base change to a field `K` makes `K ⊗[R] A` formally unramified over `K`. -/
theorem formallyUnramified_of_etale (e : X ≅ Spec (CommRingCat.of A))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p)
    (K : Type u) [Field K] [Algebra R K]
    (hp : Etale (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    Algebra.FormallyUnramified K (K ⊗[R] A) := by
  subst he
  set pA := Spec.map (CommRingCat.ofHom (algebraMap R A))
  set gK := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let φ := pullback.map (e.hom ≫ pA) gK pA gK e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  have h2 : inv φ ≫ pullback.snd (e.hom ≫ pA) gK = pullback.snd pA gK := by
    rw [IsIso.inv_comp_eq]
    simp [φ]
  have h3 : Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] A))) =
      (pullbackSpecIso R K A).inv ≫ (pullbackSymmetry gK pA).hom ≫ inv φ ≫
        pullback.snd (e.hom ≫ pA) gK := by
    rw [h2, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst']
  have h4 : Etale (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] A)))) := by
    rw [h3]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h4
  have : Algebra.Etale K (K ⊗[R] A) := RingHom.etale_algebraMap.mp h4
  infer_instance

/-- The `k`th thickening of an affine `R`-scheme with ring `C` is the spectrum of `C ⧸ L`,
where `L` is the extension of `J ^ (k + 1)`. -/
theorem exists_thickeningIso {C : Type u} [CommRing C] [Algebra R C] (J : Ideal R) (k : ℕ)
    {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of R)} (eY : Y ≅ Spec (CommRingCat.of C))
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) = q) (L : Ideal C)
    (hL : (J ^ (k + 1)).map (algebraMap R C) = L) :
    ∃ E : Spec (CommRingCat.of (C ⧸ L)) ≅ pullback (quotientMap J k) q,
      E.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L)) ≫ eY.inv := by
  subst hL hY
  set pC := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let E₂ : pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (k + 1))))) pC ≅
      pullback (quotientMap J k) (eY.hom ≫ pC) :=
    asIso (pullback.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (k + 1))))) pC
      (quotientMap J k) (eY.hom ≫ pC) (𝟙 _) eY.inv (𝟙 _) (by simp [quotientMap]) (by simp))
  refine ⟨affineQuotientPullbackIso (algebraMap R C) (J ^ (k + 1)) ≪≫ E₂, ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, pullback.lift_snd,
    affineQuotientPullbackIso_hom_snd_assoc]

end Models

section Lifting

variable {R : Type u} [CommRing R]

/-- The algebraic lifting statement, applied after restricting from precision `N + 1` to
precision `n + 1 + d`. -/
theorem existsUnique_algHom_lift (hAdic : AdicAlgHomLiftingStatement.{u, u, u})
    {A C : Type u} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    [Module.Projective R A] (t : R) {d n N : ℕ} (hd : HasIntegralDiagonal R A t d)
    (hdn : d ≤ n) (hN : n + 1 + d ≤ N + 1) (hnN : n + 1 ≤ N + 1)
    (hreg : IsLeftRegular (algebraMap R C t))
    (hcomp : IsAdicComplete (Ideal.span {algebraMap R C t}) C)
    (ψ : A →ₐ[R] C ⧸ Ideal.span {algebraMap R C t} ^ (N + 1)) :
    ∃! g : A →ₐ[R] C, ∀ x, Ideal.Quotient.mk (Ideal.span {algebraMap R C t} ^ (n + 1)) (g x) =
      Ideal.Quotient.factorPow (Ideal.span {algebraMap R C t}) hnN (ψ x) := by
  let f : A →ₐ[R] C ⧸ Ideal.span {algebraMap R C t} ^ (n + 1 + d) :=
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hN)).comp ψ
  have key : ∀ x, Ideal.Quotient.factorPow (Ideal.span {algebraMap R C t})
      (Nat.le_add_right (n + 1) d) (f x) =
      Ideal.Quotient.factorPow (Ideal.span {algebraMap R C t}) hnN (ψ x) := by
    intro x
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (ψ x)
    simp [f, ← hc]
  obtain ⟨g, hg, hu⟩ := hAdic R A C t d (n + 1) hd (by omega) hreg hcomp f
  exact ⟨g, fun x ↦ (hg x).trans (key x),
    fun g' hg' ↦ hu g' fun x ↦ (hg' x).trans (key x).symm⟩

/-- A morphism of spectra over `Spec R` is induced by an `R`-algebra homomorphism. -/
theorem exists_algHom_of_spec {A B : Type u} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ φ : A →ₐ[R] B, Spec.map (CommRingCat.ofHom (φ : A →+* B)) = f := by
  let φ₀ := Spec.preimage f
  have h : CommRingCat.ofHom (algebraMap R A) ≫ φ₀ = CommRingCat.ofHom (algebraMap R B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hf]
  exact ⟨{ φ₀.hom with commutes' := fun r ↦ congrArg (fun g ↦ g.hom r) h }, Spec.map_preimage f⟩

/-- The lifting problem for affine models of the source and the target. -/
theorem existsUnique_lift_of_models (hAdic : AdicAlgHomLiftingStatement.{u, u, u})
    {A C : Type u} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    [Module.Projective R A] (t : R) (J : Ideal R) (hJ : J = Ideal.span {t}) {d n N : ℕ}
    (hd : HasIntegralDiagonal R A t d) (hdn : d ≤ n) (hN : n + 1 + d ≤ N + 1) (hnN : n ≤ N)
    (hreg : IsLeftRegular (algebraMap R C t))
    (hcomp : IsAdicComplete (Ideal.span {algebraMap R C t}) C)
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
    (eX : X ≅ Spec (CommRingCat.of A))
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p)
    (eY : Y ≅ Spec (CommRingCat.of C))
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) = q)
    (F : pullback (quotientMap J N) q ⟶ X) (hF : F ≫ p = pullback.snd _ q ≫ q) :
    ∃! g : Y ⟶ X, g ≫ p = q ∧
      thickeningInclusion J hnN q ≫ pullback.snd _ q ≫ g =
        thickeningInclusion J hnN q ≫ F := by
  have hmap : ∀ k : ℕ, (J ^ (k + 1)).map (algebraMap R C) =
      Ideal.span {algebraMap R C t} ^ (k + 1) := by
    intro k
    rw [hJ, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  obtain ⟨EN, hEN⟩ := exists_thickeningIso J N eY hY _ (hmap N)
  obtain ⟨En, hEn⟩ := exists_thickeningIso J n eY hY _ (hmap n)
  have hle : n + 1 ≤ N + 1 := Nat.add_le_add_right hnN 1
  have hι : En.hom ≫ thickeningInclusion J hnN q =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow (Ideal.span {algebraMap R C t}) hle)) ≫ EN.hom := by
    rw [← cancel_mono (pullback.snd (quotientMap J N) q), Category.assoc,
      thickeningInclusion_snd, hEn, Category.assoc, hEN, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_spec (R := R) (EN.hom ≫ F ≫ eX.hom) (by
    rw [Category.assoc, Category.assoc, hX, hF, ← Category.assoc, hEN, Category.assoc, ← hY,
      Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
  have hΦp : ∀ γ : A →ₐ[R] C,
      (eY.hom ≫ Spec.map (CommRingCat.ofHom (γ : A →+* C)) ≫ eX.inv) ≫ p = q := by
    intro γ
    rw [← hX, ← hY]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  have hcond : ∀ γ : A →ₐ[R] C,
      thickeningInclusion J hnN q ≫ pullback.snd _ q ≫
          (eY.hom ≫ Spec.map (CommRingCat.ofHom (γ : A →+* C)) ≫ eX.inv) =
        thickeningInclusion J hnN q ≫ F ↔
      ∀ x, Ideal.Quotient.mk (Ideal.span {algebraMap R C t} ^ (n + 1)) (γ x) =
        Ideal.Quotient.factorPow (Ideal.span {algebraMap R C t}) hle (ψ x) := by
    intro γ
    rw [← cancel_epi En.hom, ← cancel_mono eX.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [thickeningInclusion_snd_assoc, reassoc_of% hEn, Iso.inv_hom_id_assoc,
      reassoc_of% hι, ← hψ, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    constructor
    · intro h x
      exact congrArg (fun f ↦ f.hom x) h
    · intro h
      ext x
      exact h x
  obtain ⟨g₀, hg₀, hu⟩ := existsUnique_algHom_lift hAdic t hd hdn hN hle hreg hcomp ψ
  refine ⟨eY.hom ≫ Spec.map (CommRingCat.ofHom (g₀ : A →+* C)) ≫ eX.inv,
    ⟨hΦp g₀, (hcond g₀).mpr hg₀⟩, ?_⟩
  rintro g ⟨hgp, hgF⟩
  obtain ⟨γ, hγ⟩ := exists_algHom_of_spec (R := R) (eY.inv ≫ g ≫ eX.hom) (by
    rw [Category.assoc, Category.assoc, hX, hgp, ← hY, Iso.inv_hom_id_assoc])
  have hg : g = eY.hom ≫ Spec.map (CommRingCat.ofHom (γ : A →+* C)) ≫ eX.inv := by
    rw [hγ]
    simp
  rw [hg] at hgF ⊢
  rw [hu γ ((hcond γ).mp hgF)]

end Lifting

/-- The uniform lifting statement over a complete discrete valuation ring follows from the
existence of integral diagonals and from the algebraic lifting statement. -/
theorem dvrFiniteFlatLifting_of_inputs (hDiag : DvrIntegralDiagonalStatement.{u, u, u})
    (hAdic : AdicAlgHomLiftingStatement.{u, u, u}) : DvrFiniteFlatLiftingStatement.{u} := by
  intro R K _ _ _ _ _ _ _ X p hpfin hpflat hpet m
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : maximalIdeal R = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht
  have : IsAffine X := isAffine_of_isAffineHom p
  obtain ⟨A, _, _, eX, hX⟩ := exists_algebra_model p
  have : Module.Finite R A := moduleFinite_of_isFinite eX hX hpfin
  have : Module.Flat R A := moduleFlat_of_flat eX hX hpflat
  have : Algebra.FormallyUnramified K (K ⊗[R] A) := formallyUnramified_of_etale eX hX K hpet
  have : Module.Free R A := Module.free_of_flat_of_isLocalRing
  obtain ⟨d, hd⟩ := hDiag R K A t ht
  have hnN : m + d ≤ m + d + d + 1 := by omega
  refine ⟨m + d, m + d + d + 1, by omega, by omega, ?_⟩
  intro Y q hqfin hqflat
  dsimp only
  intro F hF
  have : IsAffine Y := isAffine_of_isAffineHom q
  obtain ⟨C, _, _, eY, hY⟩ := exists_algebra_model q
  have : Module.Finite R C := moduleFinite_of_isFinite eY hY hqfin
  have : Module.Flat R C := moduleFlat_of_flat eY hY hqflat
  have hreg : IsLeftRegular (algebraMap R C t) := by
    have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C)
      (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
    intro a b hab
    exact h (by simpa only [Algebra.smul_def] using hab)
  have hcomp : IsAdicComplete (Ideal.span {algebraMap R C t}) C := by
    have h : IsAdicComplete ((maximalIdeal R).map (algebraMap R C)) C :=
      (IsAdicComplete.map_algebraMap_iff (S := C) (maximalIdeal R) C).mpr
        (IsAdicComplete.of_module_finite (maximalIdeal R) C)
    rwa [hm, Ideal.map_span, Set.image_singleton] at h
  have key := existsUnique_lift_of_models hAdic t (maximalIdeal R) hm hd (by omega) (by omega)
    hnN hreg hcomp eX hX eY hY F hF
  refine (existsUnique_congr fun g ↦ ?_).mp key
  exact and_congr_right fun _ ↦ (agreement_iff (maximalIdeal R) hnN q F g).symm

end DvrFiniteFlatLifting

/-- Uniform lifting of maps from finite flat sources into a finite flat scheme with étale
generic fibre over a complete discrete valuation ring. -/
theorem dvrFiniteFlatLifting : DvrFiniteFlatLiftingStatement.{u} :=
  DvrFiniteFlatLifting.dvrFiniteFlatLifting_of_inputs dvrIntegralDiagonal adicAlgHomLifting

end Langlands.AlgebraicGeometry
