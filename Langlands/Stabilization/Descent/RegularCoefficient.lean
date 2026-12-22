import Langlands.Stabilization.Descent.DescentVolume
import Langlands.Stabilization.Descent.DescentKernels

/-! # The coefficient in the regular auxiliary sum -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Local.Weighted Endoscopy.Data Endoscopy.Parameter

/-- Split components in MW VI.6.10 (3)–(4) for a fixed parameter and a fixed
family of elliptic local data. A common upper Levi is indexed by its family
of split components. `G'` is the diagonal ambient endoscopic component. -/
structure RegularSpaces (V E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : V → Submodule ℝ E
  R : V → Submodule ℝ E
  L : V → Submodule ℝ E
  G : Submodule ℝ E
  G' : Submodule ℝ E
  A : Submodule ℝ E
  M : Submodule ℝ E
  upper : Finset (V → Submodule ℝ E)
  orthogonal : Pairwise fun i j => P i ⟂ P j
  total : iSup P = ⊤
  r_le : ∀ v, R v ≤ P v
  l_le : ∀ v, L v ≤ P v
  diagonal : A ≤ M
  intermediate : iSup R ≤ M
  central : G ≤ G'
  endoscopic : G' ≤ A ⊓ (iSup R ⊓ iSup L)
  lower : ∀ Z ∈ upper, G' ≤ iSup Z
  common : ∀ Z ∈ upper, ∀ v, Z v ≤ R v ⊓ L v
  realized : G' = G → (fun v => R v ⊓ L v) ∈ upper

variable {W : Type*} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
  {a : W → ComplexGL B.n} {b : W → ComplexGL C.n}
  {D : EndoscopicDatum B a} {F : EndoscopicDatum C b}
  {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace RegularSpaces

variable (s : RegularSpaces V E) (c : CentreDiagram D F V)

/-- The product of the global stable descent coefficient and the local ones
at a common upper family `Z` with local fixed centres `T`. -/
def term (Z : V → Submodule ℝ E) (T : ∀ v, Subgroup (c.place v).H) : ℝ :=
  descentE s.G' s.M s.A (iSup Z) c.G' ⊤
    (⨅ v, ((T v).subgroupOf (c.place v).M).comap (c.loc v)) *
  ∏ v, descentE (Z v) (s.P v) (s.R v) (s.L v) (T v) (c.place v).R (c.place v).L

/-- The sum `E` in MW VI.6.10 (4), with fixed-centre subgroups for each family. -/
def coefficient (T : (V → Submodule ℝ E) → ∀ v, Subgroup (c.place v).H) : ℝ :=
  (iLevi D F : ℝ) * ∑ Z ∈ s.upper, s.term c Z (T Z)

end RegularSpaces

/-- MW VI.6.10 (5)–(6) for the indicated split components and diagram of
relative centres at the intersection family. -/
def RegularCoefficientStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
    {a : W → ComplexGL B.n} {b : W → ComplexGL C.n}
    {D : EndoscopicDatum B a} {F : EndoscopicDatum C b}
    {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : RegularSpaces V E) (c : CentreDiagram D F V)
    (T : (V → Submodule ℝ E) → ∀ v, Subgroup (c.place v).H)
    (d : (c.M ⧸ c.G.subgroupOf c.M) →* ∀ v, (c.place v).X × (c.place v).Y),
    (D.IsElliptic ↔ s.G' = s.G) → barredCentreOrder F ≠ 0 →
    (∀ v, T (fun i => s.R i ⊓ s.L i) v = (c.place v).Z) →
    let iso := Function.Bijective (descentPair s.G s.A s.M (iSup s.R) (iSup s.L))
    (iso → Function.Surjective c.vertical ∧ Function.Surjective c.diagonal ∧
      Function.Surjective d ∧ c.Commutes d) →
    (¬iso → s.coefficient c T = 0) ∧
    (iso → D.IsElliptic ∧ s.coefficient c T =
      descentPairVolume s.G s.A s.M (iSup s.R) (iSup s.L) / (Nat.card d.ker : ℝ) *
        ∏ v, ((c.place v).weight : ℝ))

end Langlands.Stabilization.Descent
