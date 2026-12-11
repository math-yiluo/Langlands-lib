import Langlands.Global.AdelicContinuedEisensteinCenterMonicEquation
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicProperParabolicCentralRay
import Langlands.Global.AdelicEisensteinRegularizedPairingSpectralSeparation

/-! # A common monic central equation for a finite family -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (u : U ⟶ P) {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs)
  (hsM : SmoothOfRelativeDimension e M.X.hom)

local notation "GA" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "V" => InfinitePlotSmoothFunctions F G
local notation "Z" => AdelicEnvelopingCenter F G hs
local notation "Act" => plotSmoothCenterAction F G hs hc
local notation "monic[" n "," z "," κ "]" => (κ ^ n • (1 : Z) + ∑ j : Fin n, κ ^ j.val • z j)

/-- For a fixed proper inducing parabolic and a finite family, one monic central
equation holds for all the continued series on their common holomorphy domain. -/
def FiniteContinuedEisensteinCenterEquationStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsAffineHom G.X.hom›
  have := hsM
  IsConnectedReductive G → SubgroupFunctor.range p ≠ ⊤ →
  LeviSubgroup.IsGeometricUnipotentRadical u → IsIso (subgroupMultiplication l u) →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ {I : Type} [Fintype I] (v : I → GA → ℂ),
    (∀ i, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p u l (v i)) →
    ∀ (E : I → Λ → GA → ℂ) (D : I → Set Λ),
      (∀ i g, IsMeromorphicInCoordinatesOn (fun lam => E i lam g) (D i)) →
      (∀ i, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        E i lam = hK.eisensteinSeries (v i) lam) →
      ∃ (C : RealCharacterDual F P) (n : ℕ) (z : Fin n → Z),
        0 < C (Lie.adjointDeterminantCharacter P) ∧
        ∀ lam ∈ ⋂ i, D i,
          (∀ i, IsAdelicSmoothFunction F G (E i lam)) ∧
          ∀ i (b : Gf) (hb : functionInfiniteSlice F G (E i lam) b ∈ V),
            let κ := complexParameterPairing F P (halfModulusParameter F P + lam) C
            Act (monic[n, z, κ]) ⟨_, hb⟩ = 0

set_option maxHeartbeats 2400000 in
theorem finiteContinuedEisensteinCenterEquation :
    FiniteContinuedEisensteinCenterEquationStatement u r hA hT hK rho hs hc hsM := by
  classical
  intro hG hproper hU hMul hN hρ hmax I _ v hv E D hE hReg
  obtain ⟨c, C, hCs, hc0, hadd, hCent, hSplit, hLog, hpos⟩ :=
    properParabolicPositiveModulusRay r hG hproper hsM
  have hMonic (i : I) := continuedEisensteinCenterMonicEquation hs hc u l r hA hT hK rho
    eisensteinMeromorphicContinuation hG hU hMul hN hρ hmax (v i) (hv i)
    hsM c C hCs hc0 hadd hCent hSplit hLog
  choose k w hw using hMonic
  obtain ⟨n, z, hprod⟩ := exists_monic_expression_of_finset_prod k w
  refine ⟨C, n, z, hpos, fun lam hlam => ?_⟩
  have hEq (i : I) := hw i (E i) (D i) (hE i) (hReg i) lam (mem_iInter.mp hlam i)
  refine ⟨fun i => (hEq i).1, fun i b hb => ?_⟩
  let κ := complexParameterPairing F P (halfModulusParameter F P + lam) C
  let v₀ : V := ⟨_, hb⟩
  have hz (j : I) : (monic[k j, w j, κ]).val = monicCenterOperator hs (w j) κ := by
    change (Subalgebra.val Z) (monic[k j, w j, κ]) = _
    simp only [map_add, map_smul, map_one, map_sum, monicCenterOperator, Subalgebra.val_apply]
  have hzero : Act (monic[k i, w i, κ]) v₀ = 0 := by
    change plotSmoothEnvelopingAction F G hs hc (monic[k i, w i, κ]).val v₀ = 0
    rw [hz i]
    exact (hEq i).2 b hb
  change Act (monic[n, z, κ]) v₀ = 0
  rw [← hprod κ, ← Finset.prod_erase_mul Finset.univ (fun j => monic[k j, w j, κ]) (Finset.mem_univ i),
    map_mul, Module.End.mul_apply, hzero, map_zero]

end Langlands.Global
