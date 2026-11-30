# Objects of a Galois category with prescribed action kernel

The module `Langlands.CategoryTheory.Galois.NormalSubgroupObject` proves that an open normal
subgroup of the fundamental group of a Galois category is the kernel of the action on the fibre
of some object, the direction of the Galois correspondence used to build covers with prescribed
monodromy (for finite étale covers, the cover with group `Aut F ⧸ W`). It uses Mathlib's
`CategoryTheory.PreGaloisCategory` and the fibre kernels `fiberKernel F X` of
`Langlands.CategoryTheory.Galois.FiberActionKernel`, the automorphisms of `F` acting trivially on
`F.obj X`.

## Elementary facts

- `forall_smul_eq_self_iff_of_iso`: for `F : C ⥤ FintypeCat` and an isomorphism `X ≅ Y`, an
  automorphism of `F` acts trivially on `F X` exactly when it acts trivially on `F Y`, by
  naturality of the action (`mulAction_naturality`). No Galois structure is needed.
- `eq_one_of_forall_smul_eq_self`: an automorphism of `F` acting trivially on every fibre is the
  identity.

## The object with fibre kernel `W`

`exists_fiberKernel_eq`: let `C` be a Galois category with fibre functor `F` and `W` an open
normal subgroup of `Aut F`. Then there is `X : C` with `fiberKernel F X = W`.

Proof. The quotient `Aut F ⧸ W` is finite since `W` is open. The theorem
`exists_fiberKernel_eq_comap` of `Langlands.CategoryTheory.Galois.FiberKernels` gives, for a
homomorphism `q : Aut F →* Q` with open kernel to a finite group `Q` in the universe of the fibres
and a normal subgroup `N` of `Q`, an object with fibre kernel `q⁻¹(N)`. The quotient `Aut F ⧸ W`
lives in a larger universe than the fibres in general, so take `Q = Shrink (Aut F ⧸ W)`, a group
isomorphic to `Aut F ⧸ W` (`Shrink.mulEquiv`), and for `q` the quotient map followed by this
isomorphism. Its kernel is `W`, which is open, and with `N = ⊥` the object obtained has fibre
kernel `q⁻¹(⊥) = ker q = W`.

`exists_obj_smul_eq_self_iff_mem` restates this elementwise: there is `X : C` with
`(∀ x : F.obj X, g • x = x) ↔ g ∈ W` for every `g : Aut F`.
