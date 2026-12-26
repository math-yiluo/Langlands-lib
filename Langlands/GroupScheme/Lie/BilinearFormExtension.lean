import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.Adjoint

/-! # Extension of scalars and Galois descent for bilinear forms on Lie algebras

Let `G` be an affine group scheme locally of finite type over a field `k`. The natural finite
coordinates `finiteCoordinates G` give, over every commutative `k`-algebra `A`, a basis
`lieCoordinateBasis G A` of the Lie algebra `Additive (lieKernel G A)`, and these bases are carried to
each other by every change of coefficients. A bilinear form `B` on the Lie algebra over `k`
therefore extends to a bilinear form `formExtension B A` over `A` by applying `algebraMap k A`
to the Gram matrix entries. This construction is natural in `A` and recovers the values of `B`
on vectors from `k` via `algebraMap k A`. It preserves symmetry for every `A` and reflects
symmetry when `A` is nontrivial. Over a field extension it preserves and reflects nondegeneracy.
It also preserves invariance under the adjoint action of the rational points. Over a Galois
extension `L / k`, every Galois-equivariant bilinear form on the Lie algebra over `L` is the
extension of a unique form over `k` (`exists_formExtension_eq_of_galois`). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The basis of the Lie algebra over a test algebra `A` whose coordinates are the natural finite
coordinates of `G`. -/
def lieCoordinateBasis (A : Type u) [CommRing A] [Algebra k A] :
    Module.Basis (Fin (Module.finrank k (Additive (lieKernel G k)))) A
      (Additive (lieKernel G A)) :=
  Module.Basis.ofEquivFun ((finiteCoordinates G).equiv (CommAlgCat.of k A))

variable {G}

theorem lieCoordinateBasis_repr_apply {A : Type u} [CommRing A] [Algebra k A]
    (x : Additive (lieKernel G A)) (i : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    (lieCoordinateBasis G A).repr x i = (finiteCoordinates G).equiv (CommAlgCat.of k A) x i :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

/-- Coordinates are natural in the coefficient algebra. -/
theorem lieCoordinateBasis_repr_map {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (x : Additive (lieKernel G A))
    (i : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    (lieCoordinateBasis G B).repr (lieKernelMapLinear G f x) i =
      f ((lieCoordinateBasis G A).repr x i) := by
  rw [lieCoordinateBasis_repr_apply, lieCoordinateBasis_repr_apply]
  exact congrFun ((finiteCoordinates G).naturality (CommAlgCat.ofHom f) x) i

/-- A change of coefficients carries coordinate basis vectors to coordinate basis vectors. -/
theorem lieKernelMapLinear_lieCoordinateBasis {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (i : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    lieKernelMapLinear G f (lieCoordinateBasis G A i) = lieCoordinateBasis G B i := by
  apply (lieCoordinateBasis G B).repr.injective
  ext j
  rw [lieCoordinateBasis_repr_map, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The Gram matrix of a bilinear form on the Lie algebra over `k` in the coordinate basis. -/
def gram (B : LinearMap.BilinForm k (Additive (lieKernel G k))) :
    Matrix (Fin (Module.finrank k (Additive (lieKernel G k))))
      (Fin (Module.finrank k (Additive (lieKernel G k)))) k :=
  LinearMap.BilinForm.toMatrix (lieCoordinateBasis G k) B

/-- The extension of a bilinear form on the Lie algebra over `k` to the Lie algebra over a
`k`-algebra `A`: the bilinear form over `A` with the same Gram matrix in the coordinate bases. -/
def formExtension (B : LinearMap.BilinForm k (Additive (lieKernel G k)))
    (A : Type u) [CommRing A] [Algebra k A] :
    LinearMap.BilinForm A (Additive (lieKernel G A)) :=
  Matrix.toBilin (lieCoordinateBasis G A) ((gram B).map (algebraMap k A))

variable (B : LinearMap.BilinForm k (Additive (lieKernel G k)))

theorem toMatrix_formExtension (A : Type u) [CommRing A] [Algebra k A] :
    LinearMap.BilinForm.toMatrix (lieCoordinateBasis G A) (formExtension B A) =
      (gram B).map (algebraMap k A) :=
  LinearMap.BilinForm.toMatrix_toBilin _ _

theorem formExtension_lieCoordinateBasis (A : Type u) [CommRing A] [Algebra k A]
    (i j : Fin (Module.finrank k (Additive (lieKernel G k)))) :
    formExtension B A (lieCoordinateBasis G A i) (lieCoordinateBasis G A j) =
      algebraMap k A (B (lieCoordinateBasis G k i) (lieCoordinateBasis G k j)) := by
  rw [← LinearMap.BilinForm.toMatrix_apply, toMatrix_formExtension, Matrix.map_apply, gram,
    LinearMap.BilinForm.toMatrix_apply]

/-- The extension is natural in the coefficient algebra. -/
theorem formExtension_map {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (x y : Additive (lieKernel G A)) :
    formExtension B A' (lieKernelMapLinear G f x) (lieKernelMapLinear G f y) =
      f (formExtension B A x y) := by
  simp only [formExtension, Matrix.toBilin_apply, lieCoordinateBasis_repr_map, map_sum, map_mul,
    Matrix.map_apply, AlgHom.commutes]

/-- Over `k` itself the extension is the form itself. -/
theorem formExtension_self : formExtension B k = B := by
  refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis G k) fun i j => ?_
  rw [formExtension_lieCoordinateBasis, Algebra.algebraMap_self, RingHom.id_apply]

/-- On vectors coming from `k`, the extension takes the values of the form. -/
theorem formExtension_base (A : Type u) [CommRing A] [Algebra k A]
    (x y : Additive (lieKernel G k)) :
    formExtension B A (lieKernelMapLinear G (Algebra.ofId k A) x)
        (lieKernelMapLinear G (Algebra.ofId k A) y) =
      algebraMap k A (B x y) := by
  rw [formExtension_map, formExtension_self, Algebra.ofId_apply]

/-- The extension of a symmetric form is symmetric. -/
theorem formExtension_isSymm (hB : B.IsSymm) (A : Type u) [CommRing A] [Algebra k A] :
    (formExtension B A).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_basis (lieCoordinateBasis G A)]
  intro i j
  rw [formExtension_lieCoordinateBasis, formExtension_lieCoordinateBasis, hB.eq]

/-- Over a nontrivial algebra, a form whose extension is symmetric is symmetric. -/
theorem isSymm_of_formExtension (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    (hB : (formExtension B A).IsSymm) : B.IsSymm := by
  refine ⟨fun x y => (algebraMap k A).injective ?_⟩
  rw [← formExtension_base, ← formExtension_base, hB.eq]

/-- Over a field extension, the extension is nondegenerate exactly when the form is. -/
theorem formExtension_nondegenerate_iff (L : Type u) [Field L] [Algebra k L] :
    (formExtension B L).Nondegenerate ↔ B.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (lieCoordinateBasis G L),
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (lieCoordinateBasis G k),
    toMatrix_formExtension, ← RingHom.mapMatrix_apply, ← RingHom.map_det, gram]
  exact (map_ne_zero_iff _ (algebraMap k L).injective)

/-- Over a nontrivial algebra, the extension determines the form. -/
theorem formExtension_injective (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A] :
    Function.Injective fun B : LinearMap.BilinForm k (Additive (lieKernel G k)) =>
      formExtension B A := by
  intro B B' h
  refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis G k) fun i j => ?_
  apply (algebraMap k A).injective
  have h' := congrArg (fun D : LinearMap.BilinForm A (Additive (lieKernel G A)) =>
    D (lieCoordinateBasis G A i) (lieCoordinateBasis G A j)) h
  simp only [formExtension_lieCoordinateBasis] at h'
  exact h'

/-- Over a nontrivial algebra, if the extension is invariant under the adjoint action of the
rational points, then so is the form. -/
theorem adjoint_invariant_of_formExtension (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    (hB : ∀ (g : Lie.AffinePoints G k) (x y : Additive (lieKernel G A)),
      formExtension B A (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g) x)
        (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g) y) = formExtension B A x y)
    (g : Lie.AffinePoints G k) (x y : Additive (lieKernel G k)) :
    B (adjoint G k g x) (adjoint G k g y) = B x y := by
  apply (algebraMap k A).injective
  rw [← formExtension_base, ← formExtension_base, adjoint_naturality, adjoint_naturality, hB]

/-- If the form is invariant under the adjoint action of the rational points, then so is its
extension under the images of the rational points. -/
theorem formExtension_adjoint_base (hB : ∀ (g : Lie.AffinePoints G k)
      (x y : Additive (lieKernel G k)), B (adjoint G k g x) (adjoint G k g y) = B x y)
    (A : Type u) [CommRing A] [Algebra k A] (g : Lie.AffinePoints G k)
    (x y : Additive (lieKernel G A)) :
    formExtension B A (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g) x)
        (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g) y) = formExtension B A x y := by
  let D : LinearMap.BilinForm A (Additive (lieKernel G A)) :=
    (formExtension B A).compl₁₂ (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g))
      (adjoint G A (Lie.affineMap G (Algebra.ofId k A) g))
  have hD : D = formExtension B A := by
    refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis G A) fun i j => ?_
    simp only [D, LinearMap.compl₁₂_apply]
    rw [← lieKernelMapLinear_lieCoordinateBasis (Algebra.ofId k A) i,
      ← lieKernelMapLinear_lieCoordinateBasis (Algebra.ofId k A) j, ← adjoint_naturality,
      ← adjoint_naturality, formExtension_base, formExtension_base, hB]
  exact LinearMap.congr_fun₂ hD x y

/-- Galois descent of bilinear forms: over a Galois extension `L / k`, a bilinear form on the Lie
algebra over `L` that is equivariant for the Galois action on coefficients is the extension of a
bilinear form on the Lie algebra over `k`. -/
theorem exists_formExtension_eq_of_galois (L : Type u) [Field L] [Algebra k L] [IsGalois k L]
    (D : LinearMap.BilinForm L (Additive (lieKernel G L)))
    (hD : ∀ (σ : L ≃ₐ[k] L) (x y : Additive (lieKernel G L)),
      D (lieKernelMapLinear G σ.toAlgHom x) (lieKernelMapLinear G σ.toAlgHom y) = σ (D x y)) :
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)), formExtension B L = D := by
  have hfix (i j : Fin (Module.finrank k (Additive (lieKernel G k)))) :
      D (lieCoordinateBasis G L i) (lieCoordinateBasis G L j) ∈ Set.range (algebraMap k L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← hD, lieKernelMapLinear_lieCoordinateBasis, lieKernelMapLinear_lieCoordinateBasis]
  let N : Matrix (Fin (Module.finrank k (Additive (lieKernel G k))))
      (Fin (Module.finrank k (Additive (lieKernel G k)))) k := fun i j => (hfix i j).choose
  refine ⟨Matrix.toBilin (lieCoordinateBasis G k) N, ?_⟩
  refine LinearMap.BilinForm.ext_basis (lieCoordinateBasis G L) fun i j => ?_
  rw [formExtension_lieCoordinateBasis, ← LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.toMatrix_toBilin]
  exact (hfix i j).choose_spec

end Langlands.GroupScheme.Lie
