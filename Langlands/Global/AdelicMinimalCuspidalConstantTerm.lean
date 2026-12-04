import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicParabolicConstantTermTransitivity

/-! # The constant term of least Levi rank is cuspidal -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints RealTorusSpace

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (R : StandardIndex F G fam.i fam.ν)
  {Kinf : Subgroup (InfiniteAdelicGroupPoints F G)}

/-- Every automorphic function with a nonzero proper standard constant term
has a nonzero proper constant term cuspidal on its standard Levi. -/
def NonzeroCuspidalConstantTermStatement : Prop :=
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    {f : AdelicGroupPoints F G → ℂ},
    fam.IsAutomorphicOn hsmooth Kinf rho R f → ¬ fam.IsCuspidalAlong R f →
    ∃ Q : StandardIndex F G fam.i fam.ν, Q < R ∧
      fam.constantTerm Q f ≠ 0 ∧ fam.IsAutomorphicOn hsmooth Kinf rho Q (fam.constantTerm Q f) ∧
        fam.IsCuspidalAlong Q (fam.constantTerm Q f)

theorem exists_nonzero_cuspidalConstantTerm :
    NonzeroCuspidalConstantTermStatement fam R (Kinf := Kinf) := by
  intro N d rho hsmooth hρ f hf hn
  classical
  let P (n : ℕ) := ∃ Q : StandardIndex F G fam.i fam.ν,
    Q < R ∧ Q.val.ncard = n ∧ fam.constantTerm Q f ≠ 0
  have hex : ∃ n, P n := by
    by_contra h
    exact hn fun Q hQR => by
      by_contra hz
      exact h ⟨Q.val.ncard, Q, hQR, rfl, hz⟩
  obtain ⟨Q, hQR, hQ, hz⟩ := Nat.find_spec hex
  refine ⟨Q, hQR, hz, constantTermAutomorphy F G fam Kinf rho hsmooth hρ R Q hQR.le f hf, ?_⟩
  intro J hJ
  rw [fam.constantTerm_constantTerm_of_parabolicQuotient hJ.le hQR.le hf.2.1.1 hf.1]
  by_contra hzJ
  have hfin := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  have hlt : J.val.ncard < Q.val.ncard := Set.ncard_lt_ncard hJ (hfin.subset Q.property)
  have hmin := Nat.find_min' hex (show P J.val.ncard from ⟨J, hJ.trans hQR, rfl, hzJ⟩)
  rw [hQ] at hlt
  exact (not_lt_of_ge hmin) hlt

end Langlands.Global.StandardParabolicFamily
