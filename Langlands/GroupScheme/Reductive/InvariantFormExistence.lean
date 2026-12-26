import Langlands.LinearAlgebra.AveragedForm
import Langlands.GroupScheme.Reductive.InvariantFormExtension
import Langlands.Ngo.GoodCharacteristicProof

/-! # Existence of invariant forms on split reductive Lie algebras

Let `G` be a connected reductive group over a field `k` of characteristic zero with a split
pinning `p`. Then `Lie(G)(k)` carries a symmetric nondegenerate bilinear form invariant under the
adjoint action of `G(k)` (`exists_invariantForm`).

On the toral points `Hom(X, k)`, where `X` is the character lattice of the pinned torus, the
average over the finite Weyl group of the standard form of a basis of `X` is symmetric,
nondegenerate and Weyl invariant (`AveragedForm`). It extends to an `Ad(G(k))`-invariant
symmetric nondegenerate form on `Lie(G)(k)` (`InvariantFormExtension.exists_invariantForm`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.InvariantFormExistence

open Langlands.GroupScheme.Lie Langlands.LinearAlgebra.AveragedForm

/-- **Existence of invariant forms.** A split connected reductive group over a field of
characteristic zero has a symmetric nondegenerate `Ad(G(k))`-invariant form on its Lie algebra. -/
theorem exists_invariantForm {k : Type u} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : SplitPinning G) :
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)), B.IsSymm ∧ B.Nondegenerate ∧
      ∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
        B (adjoint G k g x) (adjoint G k g y) = B x y := by
  classical
  obtain ⟨hfree, hfin⟩ :=
    TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  have : Finite p.rootDatum.weylGroup := Ngo.finite_weylGroup p.rootDatum
  let _ : Fintype p.rootDatum.weylGroup := Fintype.ofFinite _
  let b := Module.Free.chooseBasis ℤ (characterLattice p.torus)
  let ρ := (RootPairing.Equiv.weightHom p.rootDatum).comp p.rootDatum.weylGroup.subtype
  obtain ⟨B, hs, hnd, hinv, -, -⟩ := InvariantFormExtension.exists_invariantForm p
    (averagedForm b ρ k) (averagedForm_isSymm b ρ k) (averagedForm_nondegenerate b ρ k)
    (fun w U V => averagedForm_invariant b ρ k w U V)
  exact ⟨B, hs, hnd, hinv⟩

end Langlands.GroupScheme.InvariantFormExistence
