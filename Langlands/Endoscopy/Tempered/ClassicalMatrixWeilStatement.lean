import Langlands.Endoscopy.Tempered.MinimalKottwitzStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

/-- Matrix trace pairings in the classical endoscopic decompositions. The empty
    orthogonal factor is modeled by the zero Lie algebra of the rank-zero symplectic group. -/
inductive ClassicalTriple {F : Type} [Field F] :
    ∀ {V V₁ V₂ : Type} [AddCommGroup V] [Module F V] [AddCommGroup V₁] [Module F V₁]
      [AddCommGroup V₂] [Module F V₂], LinearMap.BilinForm F V → LinearMap.BilinForm F V₁ →
      LinearMap.BilinForm F V₂ → CartanLines F → CartanLines F → CartanLines F → Prop where
  | splitPair (b : SplitBC.Family) (m n : ℕ) :
      ClassicalTriple (SplitBC.lieTrace b (m+n) F) (SplitBC.lieTrace b m F)
        (SplitBC.lieTrace b n F) (split (m+n)) (split m) (split n)
  | symplectic (m n : ℕ) (a : Fˣ) :
      ClassicalTriple (SplitBC.lieTrace .sp (m+n+1) F) (SplitBC.lieTrace .sp m F)
        (EvenOrthogonal.lieTrace n a) (split (m+n+1)) (split m) (evenSO n a)
  | orthogonal (m n : ℕ) (a b c : Fˣ) (h : IsSquare (a / (b * c))) :
      ClassicalTriple (EvenOrthogonal.lieTrace (m+n+1) a) (EvenOrthogonal.lieTrace m b)
        (EvenOrthogonal.lieTrace n c) (evenSO (m+n+1) a) (evenSO m b) (evenSO n c)
  | emptyRight (m : ℕ) (a : Fˣ) :
      ClassicalTriple (EvenOrthogonal.lieTrace m a) (EvenOrthogonal.lieTrace m a)
        (SplitBC.lieTrace .sp 0 F) (evenSO m a) (evenSO m a) (split 0)
  | emptyLeft (m : ℕ) (a : Fˣ) :
      ClassicalTriple (EvenOrthogonal.lieTrace m a) (SplitBC.lieTrace .sp 0 F)
        (EvenOrthogonal.lieTrace m a) (evenSO m a) (split 0) (evenSO m a)
  | unitaryPair (m n : ℕ) (a : Fˣ) [Fact (¬ IsSquare (a : F))] :
      ClassicalTriple (UnitaryRegular.lieTrace a (m+n)) (UnitaryRegular.lieTrace a m)
        (UnitaryRegular.lieTrace a n) (.unitary (m+n) a) (.unitary m a) (.unitary n a)

/-- Numerical data for the direct classical D.5 calculation on the matrix Lie algebras,
    including the low ranks. -/
def ClassicalMatrixWeilStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ),
    ∀ {V V' V₁ V₂ : Type}
      [AddCommGroup V] [Module F.Carrier V] [FiniteDimensional F.Carrier V]
      [TopologicalSpace V] [IsModuleTopology F.Carrier V]
      [AddCommGroup V'] [Module F.Carrier V'] [FiniteDimensional F.Carrier V']
      [TopologicalSpace V'] [IsModuleTopology F.Carrier V']
      [AddCommGroup V₁] [Module F.Carrier V₁] [FiniteDimensional F.Carrier V₁]
      [TopologicalSpace V₁] [IsModuleTopology F.Carrier V₁]
      [AddCommGroup V₂] [Module F.Carrier V₂] [FiniteDimensional F.Carrier V₂]
      [TopologicalSpace V₂] [IsModuleTopology F.Carrier V₂]
      (β : LinearMap.BilinForm F.Carrier V) (β' : LinearMap.BilinForm F.Carrier V')
      (β₁ : LinearMap.BilinForm F.Carrier V₁) (β₂ : LinearMap.BilinForm F.Carrier V₂)
      (C C₁ C₂ : CartanLines F.Carrier), ClassicalTriple β β₁ β₂ C C₁ C₂ →
      ∀ e : V' ≃ₗ[F.Carrier] V₁ × V₂,
      (∀ x y, β' x y = β₁ (e x).1 (e y).1 + β₂ (e x).2 (e y).2) →
      ∀ Δw Δspl : ℂ, Δspl ≠ 0 →
      Δw = tateProduct T ψ μ C / (tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂) * Δspl →
      ∃ D : WeilData ψ β β', D.Kottwitz ∧ D.Δw = Δw ∧ D.Δs = Δspl ∧ D.Δopp = Δspl ∧
        (D.εT ψ : ℂ) = tateProduct T ψ μ C ∧
        (D.εT' ψ : ℂ) = tateProduct T ψ μ C₁ * tateProduct T ψ μ C₂ ∧
        D.εS = D.εT' ∧ D.Q = D.q ∧ D.Q' = D.q' ∧ OppositeIsotropic D.Q'

end Langlands.Endoscopy.Tempered
