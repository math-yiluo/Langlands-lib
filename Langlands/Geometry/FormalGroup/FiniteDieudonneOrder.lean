import Langlands.Geometry.FormalGroup.FiniteDieudonneFitting
import Langlands.Geometry.FormalGroup.FiniteDieudonneNilOrder
import Langlands.Geometry.FormalGroup.PDivisibleSplitHeight

/-! # The order of a finite group scheme from its primitive module -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct Algebra.TensorProduct
universe u
namespace Langlands.FiniteDieudonneModule
open DieudonneCovectors DieudonneCovectors.CartierDual DieudonneCovectors.CartierSeries GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual
open Module (finrank)
attribute [local instance] coordinateCharP coordCocomm coordFinite

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {T U Z : FinitePGroupScheme p k} (h : PrimitiveAffinePointReconstructionStatement p k)
local notation "W" => WittVector p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" T "]" => (finiteModule p k T)

/-- The coordinate homomorphism specified by an intertwiner on primitive covectors. -/
def coordinateHom (i : D[U].Hom D[T]) : A[U] →ₐ[k] A[T] :=
  ((evalPoint_bijective U (h U)).surjective
    (precompose i (evalPoint T (AlgHom.id k A[T])))).choose

theorem eval_coordinateHom (i : D[U].Hom D[T]) {B : Type u} [CommRing B] [Algebra k B]
    [CharP B p] (a : A[T] →ₐ[k] B) :
    evalPoint U (a.comp (coordinateHom h i)) = precompose i (evalPoint T a) := by
  have he : evalPoint U (coordinateHom h i) = precompose i (evalPoint T (AlgHom.id k A[T])) :=
    ((evalPoint_bijective U (h U)).surjective
      (precompose i (evalPoint T (AlgHom.id k A[T])))).choose_spec
  apply entry_ext
  intro x
  exact congrArg (fun g : D[U].points A[T] => a (entry g x)) he

variable (s : (finiteModule p k T).OperatorSplit (finiteModule p k U) (finiteModule p k Z))
local notation "R" => (A[U] ⊗[k] A[Z])
local notation "ι₁" => (includeLeft : A[U] →ₐ[k] R)
local notation "ι₂" => (includeRight : A[Z] →ₐ[k] R)

include s in
private theorem factor_coordinates : ∃ a : A[T] →ₐ[k] R,
    a.comp (coordinateHom h s.left) = ι₁ ∧ a.comp (coordinateHom h s.right) = ι₂ := by
  let _ := (productMap (Bialgebra.counitAlgHom k A[U])
    (Bialgebra.counitAlgHom k A[Z])).toRingHom.domain_nontrivial
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨g,hg⟩ := (s.points_bijective R).surjective (evalPoint U ι₁,evalPoint Z ι₂)
  obtain ⟨a,rfl⟩ := (evalPoint_bijective T (h T)).surjective g
  refine ⟨a,(evalPoint_bijective U (h U)).injective ?_,(evalPoint_bijective Z (h Z)).injective ?_⟩
  · rw [eval_coordinateHom]; exact congrArg Prod.fst hg
  · rw [eval_coordinateHom]; exact congrArg Prod.snd hg

include h s in
theorem coordinate_dimension_mul : finrank k A[T] = finrank k A[U] * finrank k A[Z] := by
  obtain ⟨a,ha,hb⟩ := factor_coordinates h s
  let i := coordinateHom h s.left
  let j := coordinateHom h s.right
  let b := productMap i j
  have hl : b.comp ι₁ = i := productMap_left i j
  have hr : b.comp ι₂ = j := productMap_right i j
  have h₁ : a.comp b = AlgHom.id k R := by
    apply Algebra.TensorProduct.ext
    · change a.comp (b.comp ι₁) = ι₁
      rw [hl]; exact ha
    · change a.comp (b.comp ι₂) = ι₂
      rw [hr]; exact hb
  have h₂ : b.comp a = AlgHom.id k A[T] := by
    apply (evalPoint_bijective T (h T)).injective
    apply (s.points_bijective A[T]).injective
    apply Prod.ext
    · change precompose s.left _ = precompose s.left _
      rw [← eval_coordinateHom h,← eval_coordinateHom h]
      change evalPoint U (b.comp (a.comp (coordinateHom h s.left))) = evalPoint U i
      rw [ha,hl]
    · change precompose s.right _ = precompose s.right _
      rw [← eval_coordinateHom h,← eval_coordinateHom h]
      change evalPoint Z (b.comp (a.comp (coordinateHom h s.right))) = evalPoint Z j
      rw [hb,hr]
  rw [(AlgEquiv.ofAlgHom a b h₁ h₂).toLinearEquiv.finrank_eq,Module.finrank_tensorProduct]

include h

theorem coordinate_dimension (T : FinitePGroupScheme p k) :
    finrank k A[T] = p ^ (Module.length W D[T].X).toNat := by
  obtain ⟨P,Q,⟨t⟩⟩ := fitting D[T]
  obtain ⟨U,hU⟩ := essentiallySurjective P h
  obtain ⟨Z,hZ⟩ := essentiallySurjective Q h
  obtain ⟨r⟩ := t.transport hU hZ
  obtain ⟨m,hm⟩ := r.nilF
  obtain ⟨n,hn⟩ := r.nilV
  rw [coordinate_dimension_mul h r,r.length_eq,pow_add,order_of_F_nil p k h U m hm,
    order_of_V_nil p k h Z n hn]
  rfl

theorem order_eq (T : FinitePGroupScheme p k) (x : PrimeSpectrum k) :
    Module.rankAtStalk («R» := k) ((algΓ (CommRingCat.of k)).obj T.G.X).unop x =
      p ^ (Module.length W D[T].X).toNat := by
  have hh := congrFun (Module.rankAtStalk_eq_of_equiv (sectionsCoordinateEquiv T.G).toLinearEquiv) x
  exact hh.trans ((congrFun Module.rankAtStalk_eq_finrank_of_free x).trans
    (coordinate_dimension h T))

end Langlands.FiniteDieudonneModule
