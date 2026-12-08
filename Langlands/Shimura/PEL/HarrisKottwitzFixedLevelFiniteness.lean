import Langlands.Shimura.PEL.HarrisGKFinitenessProof
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.PEL.HarrisKottwitzNormalizedRealFactor

/-! # Finiteness of Harris summands at a common level and infinitesimal character -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Archimedean Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
  Langlands.TraceFormula

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "G₁" => normOne s
local notation "G∞" => InfiniteAdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "𝔤" => D.complexLieAlgebra

/-- In the compact quotient, only finitely many orthogonal irreducible summands
have a vector fixed at a common finite level and carry real factors of common
central and infinitesimal characters. The real factors are embedded isometrically
for their norm-one actions. -/
theorem finite_harrisSummands_of_fixedLevel_of_infinitesimalCharacter
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hG : IsConnectedReductive G) (hX : CompactSpace (CanonicalQuotient ℚ G))
    (K : Subgroup Gf) (hK : IsOpen (K : Set Gf))
    {I : Type} (V : I → Submodule ℂ L₂)
    (hV : ∀ i, IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) (V i))
    (horth : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (P : I → RealRepresentation.{0, 0, 0, 0} D C)
    (χ : Z →* ℂˣ) (κ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) → ℂ)
    (hPu : ∀ i, (P i).IsUnitaryOnNormOne)
    (hPc : ∀ i, HasCentralCharacter s (P i).linearAction χ)
    (hPκ : ∀ i (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤)),
      UniversalEnvelopingAlgebra.lift ℂ (P i).lie z = κ z • 1)
    (hfix : ∀ i, ∃ x ∈ V i, x ≠ 0 ∧ ∀ b ∈ K,
      canonicalL2RightAction ℚ G centralSplitTorusCharacter hG (ofFinite ℚ G b) x = x)
    (hemb : ∀ i, ∃ f : (P i).Space →ₗᵢ[ℂ] L₂, (∀ x, f x ∈ V i) ∧
      ∀ (g : G₁) x, f ((P i).action g.val x) = D.harrisNormOneRightAction hG g (f x)) :
    Finite I := by
  classical
  obtain ⟨m, M, MAdd, MModule, ρM, πM, -, hcover⟩ :=
    harrisGKFiniteness.{0, 0, 0, 0} D C κ
  let (j : Fin m) : AddCommGroup (M j) := MAdd j
  let (j : Fin m) : Module ℂ (M j) := MModule j
  have hmatch (i : I) := hcover _ (P i).compactAction (P i).lie (P i).isGKModule
    (harrisRealFinitePartIrreducibility D C hr χ (P i) (hPc i))
    (isAdmissibleGKModule_compactAction D C (P i)) (hPκ i)
  choose label e heK heL using hmatch
  let fiber (j : Fin m) : Set I := {i | label i = j}
  have hex (j : Fin m) (i : I) (hi : i ∈ fiber j) :
      ∃ a : (P i).finitePart.toSubmodule ≃ₗ[ℂ] M j,
        (∀ k x, a ((P i).compactAction k x) = ρM j k (a x)) ∧
        ∀ X x, a ((P i).lie X x) = πM j X (a x) := by
    change label i = j at hi
    subst j
    exact ⟨e i, heK i, heL i⟩
  have hfin (j : Fin m) : (fiber j).Finite := by
    rcases (fiber j).eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
    · rw [h]
      exact Set.finite_empty
    let π := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (D.normalizedInfiniteAction C (P i₀))
    refine finite_fixedLevel_of_mem hG hX K hK π
      (D.normalizedInfiniteAction_irreducible C (P i₀) (hPc i₀)) V hV horth (fiber j) ?_
    intro i hi
    obtain ⟨e₀, he₀K, he₀L⟩ := hex j i₀ hi₀
    obtain ⟨eᵢ, heᵢK, heᵢL⟩ := hex j i hi
    have hPi : (P i₀).IsInfinitesimallyEquivalent (P i) := by
      refine ⟨e₀.trans eᵢ.symm, ?_, ?_⟩
      · intro k x
        apply eᵢ.injective
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₀K, heᵢK]
      · intro X x
        apply eᵢ.injective
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he₀L, heᵢL]
    obtain ⟨a, ha⟩ := D.exists_normOneIsometry_of_infinitesimallyEquivalent C hr (P i₀) (P i)
      (hPu i₀) (hPu i) (hPc i₀) (hPc i) hPi
    obtain ⟨f, hf, hfG⟩ := hemb i
    refine ⟨hfix i, f.comp a.toLinearIsometry, fun x => hf (a x), ?_⟩
    intro g x
    let u := D.normOneOfInfinite g
    change f (a ((P i₀).action u.val x)) = canonicalL2BoundedRightAction hG
      (ofInfinite ℚ G g) (f (a x))
    rw [ha, hfG, D.canonicalInfiniteAction_eq_normOne hD hG]
  exact Set.finite_univ_iff.mp ((Set.finite_iUnion hfin).subset fun i _ =>
    Set.mem_iUnion.mpr ⟨label i, rfl⟩)

end Langlands.Shimura.CentralSimpleUnitaryData
