import Langlands.Ngo.Local.WeilReduction
import Langlands.Ngo.Local.WeilFibreComponentsProof
import Langlands.GroupScheme.RationalFamiliesProof
import Langlands.GroupScheme.FixedWeil.BaseChange

/-! # Specialization of branch evaluation and the component test -/

noncomputable section

universe u v w

namespace Langlands.Ngo.Local

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj HenselianComponents TensorProduct

namespace WeilReduction

variable {R K B X : Type u} [CommRing R] [Field K] [Algebra R K]
  [CommRing B] [Algebra R B] [AddCommGroup X] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : B →ₐ[R] K)

private def pt : K ⊗[R] B →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) p fun _ _ => Commute.all _ _

private theorem pt_tmul (x : K) (b : B) : pt p (x ⊗ₜ[R] b) = x * p b := rfl

private theorem act_tmul (w : W) (x : K) (b : B) :
    FixedWeil.baseAction K ρ w (x ⊗ₜ[R] b) = x ⊗ₜ[R] ρ w b := rfl

private theorem stabilizer (H : Subgroup W)
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H) (w : W) :
    (∀ z, pt p (FixedWeil.baseAction K ρ w z) = pt p z) ↔ w ∈ H := by
  rw [← hp]
  constructor
  · intro h z
    simpa only [act_tmul, pt_tmul, one_mul] using h (1 ⊗ₜ[R] z)
  · intro h z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [act_tmul, pt_tmul, pt_tmul, h]
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem transitive (ht : ∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = p (ρ w z))
    (q : K ⊗[R] B →ₐ[K] K) : ∃ w, ∀ z, q z = pt p (FixedWeil.baseAction K ρ w z) := by
  obtain ⟨w, hw⟩ := ht ((q.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  refine ⟨w, fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have hy : q (1 ⊗ₜ[R] y) = p (ρ w y) := hw y
    rw [act_tmul, pt_tmul, ← hy, ← smul_eq_mul]
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

local notation "k" => CommAlgCat.of (CommRingCat.of K) K
local notation "kR" => CommAlgCat.of (CommRingCat.of R) K

private def restricted (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    CommAlgCat.{u} (CommRingCat.of R) :=
  (AffineWeil.restrictScalars R K).obj (CommAlgCat.of (CommRingCat.of K) K)

local notation "k₁" => restricted R K

open AffineWeil.BaseChange

private def coeff (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    restricted R K ⟶
      CommAlgCat.of (CommRingCat.of R) K :=
  CommAlgCat.ofHom (X := ↥(restricted R K)) (Y := K) (R := CommRingCat.of R)
    { toFun := fun x => x
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

private def tensorCoeff (B : Type u) [CommRing B] [Algebra R B] :
    B ⊗[R] k₁ →ₐ[R] B ⊗[R] K :=
  Algebra.TensorProduct.map (AlgHom.id R B) (coeff R K).hom

private theorem branch_cancel (z : (K ⊗[R] B) ⊗[K] K) :
    branchPoint (pt p) K z = branchPoint p K
      (tensorCoeff (R := R) (K := K) B (tensorEquiv R B K k z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul u a =>
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => erw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      rw [tensorEquiv_tmul]
      change x * p y * a = p y * (x * a)
      ac_rfl

private theorem evaluation (H : Subgroup W)
    (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ H)
    (z : FixedWeil.points (FixedWeil.baseAction K ρ) τ k) :
    neronEvaluation (FixedWeil.baseAction K ρ) τ H (pt p)
      (fun w hw => (stabilizer ρ p H hp w).mpr hw) K z =
      neronEvaluation ρ τ H p (fun w hw => (hp w).mpr hw) K
        (FixedWeil.map ρ τ (coeff R K) ((FixedWeil.baseIso K ρ τ).inv.app k z)) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  exact branch_cancel p (z.val x)

private theorem sections (G : GroupScheme (Spec (CommRingCat.of R)))
    (d : G.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ) (x : rationalPoints G) :
    let S := (baseChange (Spec.algebraMap R K)).obj G
    let y := baseChangeSectionHom (Spec.algebraMap R K) G x
    let q := d.hom.app (CommAlgCat.of (CommRingCat.of R) R) (rationalPointEquiv R G.X x)
    FixedWeil.map ρ τ (coeff R K) ((FixedWeil.baseIso K ρ τ).inv.app k
      ((FixedWeil.baseComparison K ρ τ d.hom).app k (rationalCoeffEquiv K S y))) =
      FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of R) (Algebra.ofId R K)) q := by
  intro S y q
  let f := CommAlgCat.ofHom (R := CommRingCat.of R) (Algebra.ofId R K)
  let u := (AffinePointComparison.scalarIso K G).hom.app k (rationalCoeffEquiv K S y)
  have hs : G.affinePointMap (coeff R K) u =
      G.affinePointMap f (rationalPointEquiv R G.X x) := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of K)) ≫
      ((AffinePointComparison.scalarIso K G).hom.app k (rationalCoeffEquiv K S y)).left = _
    erw [Spec.map_id, Category.id_comp]
    erw [AffinePointComparison.scalarIso_left, rationalCoeffEquiv_left]
    change y.left ≫ _ = Spec.algebraMap R K ≫ (rationalPointEquiv R G.X x).left
    rw [rationalPointEquiv_left]
    exact baseChangeSectionHom_fst (Spec.algebraMap R K) G x
  have hi : (FixedWeil.baseIso K ρ τ).inv.app k
      ((FixedWeil.baseComparison K ρ τ d.hom).app k (rationalCoeffEquiv K S y)) =
      d.hom.app k₁ u :=
    ConcreteCategory.congr_hom ((FixedWeil.baseIso K ρ τ).hom_inv_id_app k) (d.hom.app k₁ u)
  rw [hi]
  refine (ConcreteCategory.congr_hom (d.hom.naturality (coeff R K)).symm u).trans ?_
  change d.hom.app kR (G.affinePointMap (coeff R K) u) = _
  rw [hs]
  exact ConcreteCategory.congr_hom (d.hom.naturality f) (rationalPointEquiv R G.X x)

end WeilReduction

open WeilReduction

theorem weilReduction : WeilReductionStatement.{u,v,w} := by
  intro R K B X _ _ _ _ _ _ _ _ _ _ W _ _ ρ τ p hn ht I _ π α hα hp G _ _ d red ev x q
  let S := (baseChange (Spec.algebraMap R K)).obj G
  let y := baseChangeSectionHom (Spec.algebraMap R K) G x
  let F := FixedWeil.pointFunctor (FixedWeil.baseAction K ρ) τ
  have : IsIso (FixedWeil.baseComparison K ρ τ d.hom) := by
    unfold FixedWeil.baseComparison
    infer_instance
  let e : S.affinePointFunctor ≅ F := asIso (FixedWeil.baseComparison K ρ τ d.hom)
  refine (rationalFamilies S F e y).trans ?_
  have h := weilFibreComponents (FixedWeil.baseAction K ρ) τ (pt p) hn (transitive ρ p ht)
    π α hα (stabilizer ρ p π.range hp)
    ((FixedWeil.baseComparison K ρ τ d.hom).app (CommAlgCat.of (CommRingCat.of K) K)
      (rationalCoeffEquiv K S y))
  dsimp only at h
  erw [evaluation ρ τ p π.range hp, sections (K := K) ρ τ G d x] at h
  exact h.symm

end Langlands.Ngo.Local

