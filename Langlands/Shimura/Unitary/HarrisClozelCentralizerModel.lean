import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.Shimura.Unitary.HarrisClozelCentralizerTorus

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open AlgebraInvolution AlgebraInvolution.SchemeModel KottwitzLocal UnitaryFundamentalLemma

variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra ℚ A]
local notation "Fp" => BaseField p
local notation "Test" => CommAlgCat (CommRingCat.of Fp)

/-- A commutative reductive centralizer model, with the point functor fixed. -/
def HasCommutativeModel (C : ∀ R : Test, Subgroup ((Fp ⊗[Fp] R) ⊗[ℚ] A)ˣ) : Prop :=
  ∃ M : CentralizerModelOn C, IsCommMonObj M.group.X

section Model
variable (σ : AlgebraInvolution ℚ A) (g₀ : σ.similitudes) {d : ℕ}
  (b : Module.Basis (Fin d) ℚ (σ.similitudeCentralizerAlgebra g₀))

local notation "Z" => (GroupScheme.baseChange (Spec.algebraMap ℚ (CommAlgCat.of ℚ Fp))).obj
  (unitaryGroupScheme b (σ.similitudeCentralizerInvolution g₀))

/-- A torus structure on the base-changed unitary scheme of the centralizer algebra
supplies the required model on the diagonal test centralizers. -/
theorem hasCommutativeModel_of_torus (ht : IsTorus Z) :
    HasCommutativeModel (p := p) (A := A)
      (fun R => σ.diagonalUnitaryCentralizer g₀ (Fp ⊗[Fp] R)) := by
  let M : CentralizerModelOn (p := p) (A := A)
      (fun R => σ.diagonalUnitaryCentralizer g₀ (Fp ⊗[Fp] R)) :=
    { group := Z
      affine := by
        let := RelativeTorus.IsTorus.isAffineHom ht.isRelativeTorus
        exact isAffine_of_isAffineHom (Z).X.hom
      reductive := ht.isConnectedReductive_of_fieldSplitting
      points := fun R => unitaryCentralizerTestEquiv (k := ℚ) (L := Fp) σ g₀ b R
      naturality := fun {R R'} f z =>
        unitaryCentralizerTestEquiv_naturality (k := ℚ) (L := Fp) σ g₀ b f z }
  exact ⟨M, ht.isRelativeTorus.isCommMonObj⟩

end Model

section Diagonal
variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Algebra E A] [Algebra K A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  (g₀ : D.rationalInvolution.similitudes) {gamma : UnitaryPoints p D}

/-- A rational diagonal unitary point with commutative centralizer algebra in the division
datum has a commutative model over the local field. -/
theorem hasCommutativeModel_diagonal (hD : D.IsDivision)
    (hc : ∀ x y : D.rationalInvolution.similitudeCentralizerAlgebra g₀, x * y = y * x)
    (hg : unitaryUnit p D gamma = extendUnit Fp (D.rationalInvolution.underlyingUnit g₀)) :
    HasCommutativeModel (p := p) (A := A) (unitaryCentralizerOn D gamma) := by
  let : Module.Finite ℚ A := D.finite_rat
  let b := Module.finBasis ℚ (D.rationalInvolution.similitudeCentralizerAlgebra g₀)
  have he : unitaryCentralizerOn D gamma = fun R : Test =>
      D.rationalInvolution.diagonalUnitaryCentralizer g₀ (Fp ⊗[Fp] R) :=
    funext (unitaryCentralizerOn_eq_diagonal D g₀ hg)
  rw [he]
  exact hasCommutativeModel_of_torus (p := p) D.rationalInvolution g₀ b
    (chartCentralizerGroup_isTorus (p := p) D g₀ b hD hc)

end Diagonal
end Langlands.Shimura.HarrisClozel
