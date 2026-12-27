import Langlands.Endoscopy.LieKernel.InnerIsometry

/-! # Invariant pairings transported through the inner twist of an ordinary context

For an ordinary endoscopic context `C` with connected reductive `G` over a field `F` of
characteristic zero and `K` an algebraic closure of `F`, every invariant pairing `B` on the Lie
algebra of `G` is carried by the inner twist to an invariant pairing `D` on the Lie algebra of
the quasi-split form `S`, so that every inner identification `C.InnerAt X Z a h` of the tori of
regular charts induces an isometry of the centralizers (`OrdinaryContext.exists_pairing_inner`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieTrace

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.Lie
open Langlands.Endoscopy.LieKernel Langlands.Endoscopy.Weighted
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.TransferFactor
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

namespace OrdinaryContext

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The Galois conjugates of the inner twist differ from it by the inner automorphisms of the
cochain `u`: `ψ(σ z) = c_σ σ(ψ z) c_σ⁻¹`. -/
theorem twist_conjugate (C : OrdinaryContext K G S H) (σ : K ≃ₐ[F] K)
    (z : affinePoints G (CommAlgCat.of F K)) :
    C.twist (GaloisPoint.conjugate F K G σ z) =
      coverPoints F K C.sc (C.u σ) * GaloisPoint.conjugate F K S σ (C.twist z) *
        (coverPoints F K C.sc (C.u σ))⁻¹ := by
  have h := C.inner σ (σ • C.twist z)
  rw [inv_smul_smul, MulEquiv.symm_apply_apply] at h
  exact h

/-- Every invariant pairing on the Lie algebra of `G` is transported by the inner twist to an
invariant pairing on the Lie algebra of `S` for which every inner identification of the tori of
regular charts induces an isometry of the centralizers. -/
theorem exists_pairing_inner [CharZero F] [IsAlgClosure F K] (hG : IsConnectedReductive G)
    (C : OrdinaryContext K G S H) (B : Pairing G) :
    ∃ D : Pairing S, ∀ {x z} (X : RegularChart x) (Z : RegularChart z) (a : X.T ≅ Z.T)
      (h : affinePoints C.sc.cover (CommAlgCat.of F K)),
      C.InnerAt X Z a h → ∃ e, X.Induces Z a e ∧
        ∀ v w, D.form (e v).val (e w).val = B.form v.val w.val := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have := hG.smooth
  have := isReduced_baseChange_of_smooth K G
  obtain ⟨φ, hφ⟩ := C.algebraic
  have hB : ∀ (g : Lie.AffinePoints G F) (x y : Additive (lieKernel G F)),
      B.form (adjoint G F g x) (adjoint G F g y) = B.form x y := fun g x y => by
    obtain ⟨g, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F G).surjective g
    exact B.invariant g x y
  obtain ⟨D, hD, hinv, hsymm, hnd⟩ := exists_transport_form hG B.form hB φ C.twist hφ
    (fun σ => coverPoints F K C.sc (C.u σ)) C.twist_conjugate
  refine ⟨⟨D, hsymm B.symmetric, hnd B.nonsingular, fun g x y => hinv _ x y⟩,
    fun X Z a h hX => ?_⟩
  exact X.isometry_of_inner hG B.form hB φ C.twist hφ D hD Z a (coverPoints F K C.sc h) hX

end OrdinaryContext

end Langlands.Endoscopy.LieTrace
