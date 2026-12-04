import Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Scalar comparison in the Čech cochains of a finite open cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SiteCech

variable {X : TopCat.{u}} {k : ℕ} (U : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i)

set_option hygiene false in
local notation "P" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "I(" n ")" => Fin ((P).size n)
set_option hygiene false in
local notation "V(" n "," i ")" => (P).index n i
set_option hygiene false in
local notation "complex(" R "," L ")" => (finiteOpenCoverCochains U hU R).obj L
set_option hygiene false in
local notation "ext(" f ")" => ModuleCat.extendScalars f
set_option hygiene false in
local notation "complexExt(" f "," R "," L ")" => ((ext(f)).mapHomologicalComplex (.up ℕ)).obj (complex(R,L))
set_option hygiene false in
local notation "sec(" L "," O ")" => (L).obj.obj (op O)

section Coordinates

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  (L : X.Sheaf (ModuleCat.{u} R))

/-- Extension of scalars of an actual cochain term is the finite product of the
extensions of its intersection sections. -/
def finiteOpenCoverScalarCoordinates (n : ℕ) :
    (complexExt(f,R,L)).X n ≃ₗ[S] (∀ j : I(n), (ext(f)).obj sec(L,V(n,j))) :=
  letI : Algebra R S := f.toAlgebra
  (LinearEquiv.baseChange R S ((complex(R,L)).X n) (∀ j : I(n), sec(L,V(n,j)))
    (finiteOpenCoverCochainTermEquiv U hU R L n)).trans
    (TensorProduct.piRight R S S (fun j : I(n) => sec(L,V(n,j))))

set_option hygiene false in
local notation "coord(" n ")" => finiteOpenCoverScalarCoordinates U hU f L n

@[simp] theorem finiteOpenCoverScalarCoordinates_tmul (n : ℕ) (s : S) (x : (complex(R,L)).X n)
    (j : I(n)) :
    coord(n) (s ⊗ₜ[R,f] x) j = s ⊗ₜ[R,f] finiteOpenCoverCochainTermEquiv U hU R L n x j := rfl

/-- In the extended scalar coordinates the differential still uses the alternating
sum of the actual restriction maps, extended to the new scalar ring. -/
theorem finiteOpenCoverScalarCoordinates_d (n : ℕ) (x : (complexExt(f,R,L)).X n) (j : I(n+1)) :
    coord(n+1) ((complexExt(f,R,L)).d n (n + 1) x) j =
      ∑ a : Fin (n + 2), (-1 : ℤ) ^ (a : ℕ) •
        (ext(f)).map (L.obj.map (openTupleFace U hU n a j).op)
          (coord(n) x (cechTupleIndexMap (SimplexCategory.δ a) j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    change coord(n+1) (s ⊗ₜ[R,f] ((complex(R,L)).d n (n + 1) t)) j = _
    rw [finiteOpenCoverScalarCoordinates_tmul, finiteOpenCoverCochainTermEquiv_d]
    refine (map_sum (TensorProduct.mk R _ _ s) _ _).trans ?_
    apply Finset.sum_congr rfl
    intro a _
    exact map_zsmul (TensorProduct.mk R _ _ s) _ _
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, hx, hy]

end Coordinates

variable {R K S : Type u} [CommRing R] [CommRing K] [CommRing S]
  (f : R →+* S) (g : K →+* S) (L : X.Sheaf (ModuleCat.{u} R)) (N : X.Sheaf (ModuleCat.{u} K))
  (e : ∀ n (j : I(n)), (ext(f)).obj sec(L,V(n,j)) ≃ₗ[S] (ext(g)).obj sec(N,V(n,j)))
  (he : ∀ n (a : Fin (n + 2)) (j : I(n + 1))
    (x : (ext(f)).obj sec(L,V(n,cechTupleIndexMap (SimplexCategory.δ a) j))),
      e (n + 1) j ((ext(f)).map (L.obj.map (openTupleFace U hU n a j).op) x) =
        (ext(g)).map (N.obj.map (openTupleFace U hU n a j).op)
          (e n (cechTupleIndexMap (SimplexCategory.δ a) j) x))

/-- Natural isomorphisms on the sections after scalar extension give an isomorphism
of the extended Čech complexes of the same finite cover. -/
def finiteOpenCoverScalarCochainIso : complexExt(f,R,L) ≅ complexExt(g,K,N) := by
  let E (n : ℕ) := (finiteOpenCoverScalarCoordinates U hU f L n).trans
    ((LinearEquiv.piCongrRight (e n)).trans (finiteOpenCoverScalarCoordinates U hU g N n).symm)
  have hE (n : ℕ) (x : (complexExt(f,R,L)).X n) (j : I(n)) :
      finiteOpenCoverScalarCoordinates U hU g N n (E n x) j =
        e n j (finiteOpenCoverScalarCoordinates U hU f L n x j) := by
    change finiteOpenCoverScalarCoordinates U hU g N n
      ((finiteOpenCoverScalarCoordinates U hU g N n).symm _) j = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (E n).toModuleIso) ?_
  intro n n' hnn'
  change n + 1 = n' at hnn'
  subst n'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (finiteOpenCoverScalarCoordinates U hU g N (n + 1)).injective
  funext j
  change finiteOpenCoverScalarCoordinates U hU g N (n + 1)
      ((complexExt(g,K,N)).d n (n + 1) (E n x)) j =
    finiteOpenCoverScalarCoordinates U hU g N (n + 1)
      (E (n + 1) ((complexExt(f,R,L)).d n (n + 1) x)) j
  rw [hE, finiteOpenCoverScalarCoordinates_d, finiteOpenCoverScalarCoordinates_d, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_zsmul, hE, he n a j]

end Langlands.Cohomology.SiteCech
