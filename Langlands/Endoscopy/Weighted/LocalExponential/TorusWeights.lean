import Langlands.Endoscopy.Weighted.LocalExponential.EigenvalueLimit
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential
import Langlands.GroupScheme.Torus.Weights

/-! # Eigenvalues of matrices and differentials on split tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.MatrixRepresentation GroupScheme.Lie

universe u

variable {K : Type u} [Field K] {E : Type*} [Field E] {n : ℕ}

/-- A left eigenvector after extension of scalars must have a nonzero pairing
with some member of a spanning family of eigenspaces. -/
theorem root_of_spanning {A : Matrix (Fin n) (Fin n) K} {I : Type*}
    (V : I → Submodule K (Fin n → K)) (hV : (⨆ i, V i) = ⊤)
    (c : I → K) (hc : ∀ i, ∀ v ∈ V i, A *ᵥ v = c i • v)
    (f : K →+* E) (z : E) (hz : (A.map f).charpoly.IsRoot z) :
    ∃ i, z = f (c i) := by
  rw [← Matrix.charpoly_transpose, root_iff_mulVec] at hz
  obtain ⟨w, hw, hw0⟩ := hz
  rw [mulVec_transpose] at hw
  by_contra! hent
  have hzero (v : Fin n → K) : w ⬝ᵥ (f ∘ v) = 0 := by
    have hv : v ∈ ⨆ i, V i := by rw [hV]; trivial
    refine Submodule.iSup_induction V (motive := fun x => w ⬝ᵥ (f ∘ x) = 0) hv ?_ ?_ ?_
    · intro i x hx
      have hmap : (A.map f) *ᵥ (f ∘ x) = f (c i) • (f ∘ x) := by
        ext j
        rw [← RingHom.map_mulVec, hc i x hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, map_mul, Function.comp_apply]
      have he := congrArg (fun y => w ⬝ᵥ y) hmap
      simp only [dotProduct_mulVec, hw, smul_dotProduct, dotProduct_smul, smul_eq_mul] at he
      exact of_not_not fun hn => hent i (mul_right_cancel₀ hn he)
    · simp [Function.comp_def]
    · intro x y hx hy
      have he : f ∘ (x + y) = f ∘ x + f ∘ y := by ext; simp
      rw [he, dotProduct_add, hx, hy, add_zero]
  apply hw0
  ext i
  have he : f ∘ Pi.single i 1 = Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [h]
  simpa only [he, dotProduct_single_one, Pi.zero_apply] using hzero (Pi.single i 1)

variable {T : CommGroupScheme (Spec (CommRingCat.of K))} [IsAffineHom T.toGrp.X.hom]

set_option backward.isDefEq.respectTransparency false in
theorem root_tangentMatrix (hT : IsSplitTorus T.toGrp) (ρ : MatrixRepresentation T.toGrp (Fin n))
    (X : lieKernel T.toGrp K) (f : K →+* E) (z : E)
    (hz : ((ρ.tangentMatrix K X).map f).charpoly.IsRoot z) :
    ∃ χ : characterLattice T, z = f (characterValue χ X.val : DualNumber K).snd := by
  obtain ⟨χ, he⟩ := root_of_spanning ρ.characterSpace
    (iSup_characterSpace_eq_top_of_isSplitTorus hT ρ) (fun χ => characterTangentScalar χ X)
    (fun χ _ hv => ρ.tangentMatrix_mulVec_of_mem_characterSpace χ hv X) f z hz
  exact ⟨rationalCharacters.equivCharacterLattice T χ, he⟩

set_option backward.isDefEq.respectTransparency false in
theorem root_affineMatrix (hT : IsSplitTorus T.toGrp) (ρ : MatrixRepresentation T.toGrp (Fin n))
    (t : AffinePoints T.toGrp K) (f : K →+* E) (z : E)
    (hz : ((ρ.affineMatrix (CommAlgCat.of K K) t).val.map f).charpoly.IsRoot z) :
    ∃ χ : characterLattice T, z = f (characterValue χ t : K) := by
  obtain ⟨χ, he⟩ := root_of_spanning ρ.characterSpace
    (iSup_characterSpace_eq_top_of_isSplitTorus hT ρ)
    (fun χ => (characterValue (rationalCharacters.equivCharacterLattice T χ) t : K))
    (A := (ρ.affineMatrix (CommAlgCat.of K K) t).val)
    (fun _ _ hv => characterSpace_affine hv (CommAlgCat.of K K) t) f z hz
  exact ⟨rationalCharacters.equivCharacterLattice T χ, he⟩

end Langlands.Endoscopy.Weighted.LocalExp
