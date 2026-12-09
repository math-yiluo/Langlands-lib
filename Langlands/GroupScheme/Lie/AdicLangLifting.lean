import Langlands.GroupScheme.Lie.SquareZeroKernelAdditive
import Langlands.GroupTheory.LangFixedOrbit
import Langlands.AlgebraicGeometry.AdicAffinePoints
import Mathlib.RingTheory.LocalRing.Module

/-! # Lifting Lang equations through affine congruence kernels -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Lie

open Langlands.AlgebraicGeometry.AdicAffinePoints Langlands.GroupTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section SquareZero

open SquareZero

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  {A : Type u} [CommRing A] [Algebra R A] (I : Ideal A)

attribute [local instance] coordinateOriginAlgebra

private theorem idealCotangentHomEquiv_eval (d : identityCotangent G →ₗ[R] I)
    (b : coordinateAlgebra G) :
    idealCotangentHomEquiv G I d b =
      d (1 ⊗ₜ[coordinateAlgebra G] KaehlerDifferential.D R (coordinateAlgebra G) b) := rfl

variable [IsLocalRing R] [Smooth G.X.hom]

/-- In a square-zero reduction kernel of a smooth affine group over a local
ring, surjectivity of the coefficient difference implies Lang surjectivity. -/
theorem exists_lang_of_squareZero (hI : I ^ 2 = ⊥) (σ : A →ₐ[R] A)
    (hσ : ∀ x ∈ I, σ x ∈ I)
    (hs : ∀ a : I, ∃ x : I, σ x.val - x.val = a.val)
    (a : kernel G I) :
    ∃ x : kernel G I, x.val⁻¹ * affineMap G σ x.val = a.val := by
  let e := (kernelAddEquiv G I hI).trans (idealCotangentHomEquiv G I).symm.toAddEquiv
  let d := e (Additive.ofMul a)
  let L : I →ₗ[R] I :=
    { toFun := fun x => ⟨σ x.val, hσ x.val x.property⟩
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      map_smul' := fun r x => Subtype.ext (σ.toLinearMap.map_smul r x.val) }
  let : Module.Free R (identityCotangent G) :=
    Module.free_of_flat_of_isLocalRing (R := R) (P := identityCotangent G)
  let b := Module.Free.chooseBasis R (identityCotangent G)
  choose c hc using fun j => hs (d (b j))
  let d' : identityCotangent G →ₗ[R] I := b.constr R c
  have hL : L.comp d' - d' = d := by
    apply b.ext
    intro j
    apply Subtype.ext
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, d', Module.Basis.constr_basis]
    exact hc j
  let x : kernel G I := (e.symm d').toMul
  have hx : e (Additive.ofMul x) = d' := e.apply_symm_apply d'
  let σ₀ := Ideal.quotientMapₐ I σ (fun y hy => hσ y hy)
  have hy : SquareZero.reduction G I (affineMap G σ x.val) = 1 := by
    change affineMap G (Ideal.Quotient.mkₐ R I) (affineMap G σ x.val) = 1
    rw [← affineMap_comp, ← Ideal.quotient_map_comp_mkₐ I σ (fun y hy => hσ y hy),
      affineMap_comp]
    change affineMap G σ₀ (SquareZero.reduction G I x.val) = 1
    rw [x.property, map_one]
  let y : kernel G I := ⟨affineMap G σ x.val, hy⟩
  have he (z : kernel G I) :
      idealCotangentHomEquiv G I (e (Additive.ofMul z)) =
        SquareZero.kernelDerivationEquiv G I hI z :=
    (idealCotangentHomEquiv G I).apply_symm_apply _
  have hF : e (Additive.ofMul y) = L.comp d' := by
    apply (idealCotangentHomEquiv G I).injective
    rw [he]
    ext z
    change (SquareZero.kernelDerivationEquiv G I hI y z : A) =
      (idealCotangentHomEquiv G I (L.comp d') z : A)
    rw [SquareZero.kernelDerivationEquiv_naturality G I I hI hI σ x y rfl, ← he x, hx,
      idealCotangentHomEquiv_eval, idealCotangentHomEquiv_eval]
    rfl
  have hxy : x⁻¹ * y = a := by
    apply e.injective
    change e (-Additive.ofMul x + Additive.ofMul y) = d
    rw [map_add, map_neg, hx, hF]
    simpa only [sub_eq_add_neg, add_comm] using hL
  exact ⟨x, congrArg Subtype.val hxy⟩

end SquareZero

section Lifting

variable {R : CommRingCat.{u}} [IsLocalRing R] (G : GroupScheme (Spec R))
  [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A solution lifts across a surjective coefficient map with square-zero
kernel if the difference of the coefficient endomorphism is onto that kernel. -/
theorem exists_lang_lift (q : B →ₐ[R] A) (hq : Function.Surjective q)
    (hJ : (RingHom.ker q) ^ 2 = ⊥) (σ : B →ₐ[R] B) (σ₀ : A →ₐ[R] A)
    (hqσ : q.comp σ = σ₀.comp q)
    (hs : ∀ a : RingHom.ker q, ∃ b : RingHom.ker q, σ b.val - b.val = a.val)
    (a : AffinePoints G B) (x : AffinePoints G A)
    (hx : x⁻¹ * affineMap G σ₀ x = affineMap G q a) :
    ∃ y : AffinePoints G B, affineMap G q y = x ∧ y⁻¹ * affineMap G σ y = a := by
  let : Algebra.Smooth R (coordinateAlgebra G) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth G
  let f := Algebra.FormallySmooth.liftOfSurjective (pointCoordinates G x) q hq ⟨2, hJ⟩
  let t := (pointCoordinates G).symm f
  have ht : affineMap G q t = x := by
    apply (pointCoordinates G).injective
    rw [pointCoordinates_naturality, Equiv.apply_symm_apply]
    ext b
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ q hq ⟨2, hJ⟩ b
  have hcomm (y : AffinePoints G B) :
      affineMap G q (affineMap G σ y) = affineMap G σ₀ (affineMap G q y) := by
    rw [← affineMap_comp, hqσ, affineMap_comp]
  let c := t * a * (affineMap G σ t)⁻¹
  have hc : affineMap G q c = 1 := by
    dsimp only [c]
    rw [map_mul, map_mul, map_inv, hcomm, ht, ← hx]
    simp
  let J := RingHom.ker q
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  have he : e.toAlgHom.comp (Ideal.Quotient.mkₐ R J) = q := by
    apply AlgHom.ext
    intro b
    rfl
  have hker (y : AffinePoints G B) :
      SquareZero.reduction G J y = 1 ↔ affineMap G q y = 1 := by
    have h (z : AffinePoints G (B ⧸ J)) :
        affineMap G e.symm.toAlgHom (affineMap G e.toAlgHom z) = z := by
      rw [← affineMap_comp, AlgEquiv.symm_comp, affineMap_id]
    change affineMap G (Ideal.Quotient.mkₐ R J) y = 1 ↔ _
    rw [← he, affineMap_comp]
    constructor
    · intro hy
      rw [hy, map_one]
    · intro hy
      rw [← h (affineMap G (Ideal.Quotient.mkₐ R J) y), hy, map_one]
  have hσ : ∀ b ∈ J, σ b ∈ J := by
    intro b hb
    change q b = 0 at hb
    change q (σ b) = 0
    rw [show q (σ b) = σ₀ (q b) from DFunLike.congr_fun hqσ b, hb, map_zero]
  let c' : SquareZero.kernel G J := ⟨c, (hker c).mpr hc⟩
  obtain ⟨b, hb⟩ := exists_lang_of_squareZero G J hJ σ hσ hs c'
  refine ⟨b.val * t, ?_, ?_⟩
  · rw [map_mul, (hker b.val).mp b.property, one_mul, ht]
  · calc
      (b.val * t)⁻¹ * affineMap G σ (b.val * t) =
          t⁻¹ * (b.val⁻¹ * affineMap G σ b.val) * affineMap G σ t := by
        rw [mul_inv_rev, map_mul]
        simp only [mul_assoc]
      _ = a := by
        rw [hb]
        change t⁻¹ * (t * a * (affineMap G σ t)⁻¹) * affineMap G σ t = a
        simp [mul_assoc]

end Lifting

section Adic

variable {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Algebra R A]
  (I : Ideal A)

private abbrev thickening (n : ℕ) := A ⧸ I ^ (n + 1)

private def adicReduction (n : ℕ) : A →ₐ[R] thickening I n :=
  Ideal.Quotient.mkₐ R (I ^ (n + 1))

private def adicTransition (n : ℕ) : thickening I (n + 1) →ₐ[R] thickening I n :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

private theorem adicTransition_surjective (n : ℕ) :
    Function.Surjective (adicTransition (R := R) I n) := by
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨adicReduction (R := R) I (n + 1) b, rfl⟩

private theorem adicTransition_ker (n : ℕ) :
    RingHom.ker (adicTransition (R := R) I n).toRingHom =
      (I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 2))) := by
  change RingHom.ker (Ideal.Quotient.lift (I ^ (n + 2)) (Ideal.Quotient.mk (I ^ (n + 1))) _) = _
  rw [Ideal.ker_quotient_lift, Ideal.mk_ker]

private def adicEnd (σ : A →ₐ[R] A) {π : A} (hπ : I = Ideal.span {π}) (hσ : σ π = π)
    (n : ℕ) : thickening I n →ₐ[R] thickening I n :=
  Ideal.quotientMapₐ _ σ (by
    rw [hπ, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    change σ (π ^ (n + 1)) ∈ Ideal.span {π ^ (n + 1)}
    rw [map_pow, hσ]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem adicEnd_sub_surjective (σ : A →ₐ[R] A) {π : A}
    (hπ : I = Ideal.span {π}) (hσ : σ π = π)
    (hs : ∀ t : A, ∃ z, σ z - z - t ∈ I) (n : ℕ)
    (c : RingHom.ker (adicTransition (R := R) I n)) :
    ∃ b : RingHom.ker (adicTransition (R := R) I n),
      adicEnd I σ hπ hσ (n + 1) b.val - b.val = c.val := by
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective c.val
  have htI : t ∈ I ^ (n + 1) := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change adicTransition (R := R) I n (Ideal.Quotient.mk (I ^ (n + 2)) t) = 0
    rw [ht]
    exact c.property
  rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at htI
  obtain ⟨t, rfl⟩ := htI
  obtain ⟨z, hz⟩ := hs t
  have hπn : π ^ (n + 1) ∈ I ^ (n + 1) := by
    rw [hπ, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  let w := π ^ (n + 1) * z
  have hw : w ∈ I ^ (n + 1) := Ideal.mul_mem_right _ _ hπn
  refine ⟨⟨Ideal.Quotient.mk (I ^ (n + 2)) w, ?_⟩, ?_⟩
  · change Ideal.Quotient.mk (I ^ (n + 1)) w = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hw
  · rw [← ht]
    change Ideal.Quotient.mk (I ^ (n + 2)) (σ w) - Ideal.Quotient.mk _ w =
      Ideal.Quotient.mk _ (π ^ (n + 1) * t)
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [w]
    rw [map_mul, map_pow, hσ, ← mul_sub, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul hπn hz

variable (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

private theorem affinePoints_adic_ext [IsHausdorff I A] {x y : AffinePoints G A}
    (h : ∀ n, affineMap G (adicReduction I n) x = affineMap G (adicReduction I n) y) : x = y := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply Over.OverMorphism.ext
  exact adic_ext I (fun n => congrArg (fun p : AffinePoints G (thickening I n) => p.left) (h n))

private theorem exists_adic_point [IsAdicComplete I A]
    (x : (n : ℕ) → AffinePoints G (thickening I n))
    (hx : ∀ n, affineMap G (adicTransition I n) (x (n + 1)) = x n) :
    ∃ y : AffinePoints G A, ∀ n, affineMap G (adicReduction I n) y = x n := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨g, hg⟩ := exists_adic_lift I (fun n => (x n).left)
    (fun n => congrArg (fun p : AffinePoints G (thickening I n) => p.left) (hx n))
  have hgR : g ≫ G.X.hom = Spec.algebraMap R A := by
    apply adic_ext I
    intro n
    rw [← Category.assoc, hg n, Over.w (x n)]
    change Spec.map (CommRingCat.ofHom (algebraMap R (thickening I n))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A))
    rw [← Spec.map_comp]
    rfl
  exact ⟨Over.homMk g hgR, fun n => Over.OverMorphism.ext (hg n)⟩

set_option maxHeartbeats 800000 in
/-- Over a complete coefficient ring with a principal ideal generated by a fixed
element, Lang surjectivity follows from the group Lang equation and the scalar
difference equation on the first quotient. -/
theorem langSurjective_of_adic_principal [IsLocalRing R] [Smooth G.X.hom] [IsAdicComplete I A]
    {π : A} (hπ : I = Ideal.span {π}) (σ : A →ₐ[R] A) (hσ : σ π = π)
    (σ₀ : A ⧸ I →ₐ[R] A ⧸ I)
    (hσ₀ : σ₀.comp (Ideal.Quotient.mkₐ R I) = (Ideal.Quotient.mkₐ R I).comp σ)
    (hLang : LangSurjective (affineMap G σ₀))
    (hsub : Function.Surjective (fun z : A ⧸ I => σ₀ z - z)) :
    LangSurjective (affineMap G σ) := by
  have hs (t : A) : ∃ z, σ z - z - t ∈ I := by
    obtain ⟨z₀, hz₀⟩ := hsub (Ideal.Quotient.mk I t)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z₀
    change σ₀ (Ideal.Quotient.mk I z) - Ideal.Quotient.mk I z = Ideal.Quotient.mk I t at hz₀
    refine ⟨z, (Ideal.Quotient.eq_zero_iff_mem).mp ?_⟩
    rw [map_sub, map_sub, ← show σ₀ (Ideal.Quotient.mk I z) = Ideal.Quotient.mk I (σ z)
      from DFunLike.congr_fun hσ₀ z, hz₀, sub_self]
  intro a
  let ψ := adicEnd I σ hπ hσ
  let a' (n : ℕ) := affineMap G (adicReduction I n) a
  let S (n : ℕ) := {x : AffinePoints G (thickening I n) |
    x⁻¹ * affineMap G (ψ n) x = a' n}
  have hbase : Nonempty (S 0) := by
    obtain ⟨b, hb⟩ := hLang (affineMap G (Ideal.Quotient.mkₐ R I) a)
    let e : (A ⧸ I) ≃ₐ[R] thickening I 0 :=
      Ideal.quotientEquivAlgOfEq R (pow_one I).symm
    have heReduce : e.toAlgHom.comp (Ideal.Quotient.mkₐ R I) = adicReduction I 0 := rfl
    have he : (ψ 0).comp e.toAlgHom = e.toAlgHom.comp σ₀ := by
      apply (AlgHom.cancel_right (f := Ideal.Quotient.mkₐ R I) Ideal.Quotient.mk_surjective).mp
      rw [AlgHom.comp_assoc (ψ 0), heReduce, AlgHom.comp_assoc e.toAlgHom σ₀,
        hσ₀, ← AlgHom.comp_assoc e.toAlgHom, heReduce]
      rfl
    refine ⟨⟨affineMap G e.toAlgHom b, ?_⟩⟩
    change (affineMap G e.toAlgHom b)⁻¹ * affineMap G (ψ 0) (affineMap G e.toAlgHom b) = a' 0
    rw [← affineMap_comp, he, affineMap_comp, ← map_inv, ← map_mul, hb, ← affineMap_comp, heReduce]
  have hstep (n : ℕ) (x : S n) :
      ∃ y : S (n + 1), affineMap G (adicTransition I n) y.val = x.val := by
    let q := adicTransition (R := R) I n
    have hq : q.comp (ψ (n + 1)) = (ψ n).comp q := by
      apply AlgHom.ext
      intro t
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      rfl
    have hJ : (RingHom.ker q) ^ 2 = ⊥ := by
      change (RingHom.ker (adicTransition (R := R) I n).toRingHom) ^ 2 = ⊥
      rw [adicTransition_ker, ← Ideal.map_pow, ← pow_mul]
      exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_le_pow_right (by omega))
    have hx : x.val⁻¹ * affineMap G (ψ n) x.val = affineMap G q (a' (n + 1)) := by
      dsimp only [a']
      rw [← affineMap_comp]
      exact x.property
    obtain ⟨y, hy, hy'⟩ := exists_lang_lift G q (adicTransition_surjective I n) hJ
      (ψ (n + 1)) (ψ n) hq (adicEnd_sub_surjective I σ hπ hσ hs n) (a' (n + 1)) x.val hx
    exact ⟨⟨y, hy'⟩, hy⟩
  let x : (n : ℕ) → S n := Nat.rec hbase.some (fun n y => (hstep n y).choose)
  have hx (n : ℕ) : affineMap G (adicTransition I n) (x (n + 1)).val = (x n).val :=
    (hstep n (x n)).choose_spec
  obtain ⟨y, hy⟩ := exists_adic_point I G (fun n => (x n).val) hx
  refine ⟨y, affinePoints_adic_ext I G (fun n => ?_)⟩
  have hψ : (adicReduction I n).comp σ = (ψ n).comp (adicReduction I n) := rfl
  rw [map_mul, map_inv, ← affineMap_comp, hψ, affineMap_comp, hy]
  exact (x n).property

end Adic

end Langlands.GroupScheme.Lie
