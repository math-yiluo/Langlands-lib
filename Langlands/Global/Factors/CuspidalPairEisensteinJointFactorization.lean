import Langlands.Global.Factors.CuspidalPairEisensteinJointCell
import Langlands.Global.Factors.CuspidalPairEisensteinJointSections
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
import Langlands.Global.Factors.CuspidalPairEisensteinJointModerate
import Langlands.Global.GeneralLinearResidualBlockSwapArchimedeanReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointOpenCell
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransportIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationTransportProof
import Langlands.Representation.Shahidi.IntertwiningConvergenceProof

/-! # Factorization of the archimedean block-swap integral into local intertwining operators -/

noncomputable section

universe u w

open scoped TensorProduct Classical ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein

open MeasureTheory NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean GeneralLinearResidual Shahidi Semilocal Oneplace
open ArchimedeanPlaceModel ArchimedeanBridge ArchimedeanSection FiniteAdelicGL HarmonicAnalysis
  SmoothWeakIntegral OpenCellExhaustion FiniteTranslation

open private semilocalIntegral_of_kernel padicAdmissible shahidi_convergence_addHaar modulusScaling
  padicSmooth from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
open private component_openCellWeyl from
  Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanBridge

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "MatInf" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t
set_option quotPrecheck false in
local notation "padicData" v:max => (CompletionPadic.padicField v).canonicalTopologicalData

private local instance : MeasurableSpace MatInf := borel _
private local instance : BorelSpace MatInf := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : SecondCountableTopology MatInf :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace MatInf :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

/-! ### The base point and the points of the cell -/

variable (r t) in
/-- The point `w g` with its components at the places of `S` and at all infinite places replaced
by the identity. -/
def blockSwapFiniteBase (S : Finset (FinitePlace F)) (g : AdelicGL F N) : AdelicGL F N :=
  AdelicGL.ofFinite F N (AdelicGL.finite F N (openCellWeyl F r t * g *
    semilocalAt F N S fun v => (comp F N v.1 (openCellWeyl F r t * g))⁻¹))

theorem infinite_blockSwapFiniteBase (S : Finset (FinitePlace F)) (g : AdelicGL F N) :
    AdelicGL.infinite F N (blockSwapFiniteBase r t S g) = 1 :=
  AdelicGL.infinite_ofFinite _ _ _

theorem comp_blockSwapFiniteBase {S : Finset (FinitePlace F)} (g : AdelicGL F N)
    {v : FinitePlace F} (hv : v ∈ S) : comp F N v (blockSwapFiniteBase r t S g) = 1 := by
  change FiniteAdelicGL.localProjection F N v
    (AdelicGL.finite F N (AdelicGL.ofFinite F N _)) = 1
  rw [AdelicGL.finite_ofFinite]
  change comp F N v (openCellWeyl F r t * g *
    semilocalAt F N S fun v => (comp F N v.1 (openCellWeyl F r t * g))⁻¹) = 1
  rw [map_mul, comp_semilocalAt N S _ ⟨v, hv⟩, mul_inv_cancel]

theorem comp_blockSwapFiniteBase_of_notMem {S : Finset (FinitePlace F)} (g : AdelicGL F N)
    {v : FinitePlace F} (hv : v ∉ S) :
    comp F N v (blockSwapFiniteBase r t S g) = comp F N v (openCellWeyl F r t * g) := by
  change FiniteAdelicGL.localProjection F N v
    (AdelicGL.finite F N (AdelicGL.ofFinite F N _)) = _
  rw [AdelicGL.finite_ofFinite]
  change comp F N v (openCellWeyl F r t * g *
    semilocalAt F N S fun v => (comp F N v.1 (openCellWeyl F r t * g))⁻¹) = _
  rw [map_mul, comp_semilocalAt_of_notMem N S _ hv, mul_one]

/-- The local block-swap point at a finite place does not see an archimedean matrix. -/
theorem padicBlockSwapPoint_archimedeanMatrix (v : FinitePlace F) (X : MatInf)
    (g : AdelicGL F N) :
    padicBlockSwapPoint v (archimedeanMatrix F r t X) g = padicBlockSwapPoint v 0 g := by
  unfold padicBlockSwapPoint
  congr 1
  rw [Unfolding.openCellUnipotent_zero, one_mul, map_mul]
  change FiniteAdelicGL.localProjection F N v
    (AdelicGL.finite F N (openCellUnipotent F r t (archimedeanMatrix F r t X))) * _ = _
  rw [ArchimedeanJacquet.finite_openCellUnipotent_archimedeanMatrix, map_one, one_mul]

/-- The semilocal base point of the block-swap cell at an assembled archimedean matrix: the joint
inclusion of the local open-cell points `w u'(X_i) g_i` times `blockSwapFiniteBase`. -/
theorem padicBlockSwapSemilocalAway_jointMatrix (S : Finset (FinitePlace F))
    (X : ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)) (g : AdelicGL F N) :
    padicBlockSwapSemilocalAway S (archimedeanMatrix F r t (jointMatrix r t X)) g =
      jointInclusion N (fun i => LocalJacquet.openCellWeyl (placeField i) r t *
          LocalJacquet.openCellUnipotent (placeField i) r t (X i) * (placeModel i).component g) *
        blockSwapFiniteBase r t S g := by
  have hfin : AdelicGL.finite F N (openCellWeyl F r t *
      openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X)) * g) =
      AdelicGL.finite F N (openCellWeyl F r t * g) := by
    rw [map_mul, map_mul, map_mul,
      ArchimedeanJacquet.finite_openCellUnipotent_archimedeanMatrix, mul_one]
  have hcomp : ∀ v : FinitePlace F,
      comp F N v (openCellWeyl F r t *
        openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X)) * g) =
        comp F N v (openCellWeyl F r t * g) := fun v => by
    change FiniteAdelicGL.localProjection F N v (AdelicGL.finite F N _) =
      FiniteAdelicGL.localProjection F N v (AdelicGL.finite F N _)
    rw [hfin]
  have hAway : padicBlockSwapSemilocalAway S (archimedeanMatrix F r t (jointMatrix r t X)) g =
      openCellWeyl F r t * openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X)) *
        g * semilocalAt F N S fun v => (comp F N v.1 (openCellWeyl F r t * g))⁻¹ := by
    change openCellWeyl F r t * openCellUnipotent F r t
      (archimedeanMatrix F r t (jointMatrix r t X)) * g *
      (semilocalAt F N S fun v => (comp F N v.1 (openCellWeyl F r t *
        openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X)) * g))⁻¹) = _
    simp only [hcomp]
  rw [hAway]
  refine ext_placeModel ?_ fun i => ?_
  · simp only [map_mul, ArchimedeanJacquet.finite_openCellUnipotent_archimedeanMatrix, mul_one,
      finite_jointInclusion, one_mul, blockSwapFiniteBase, AdelicGL.finite_ofFinite]
  · simp only [map_mul, component_jointInclusion, blockSwapFiniteBase, semilocalAt,
      component_ofFinite, mul_one, component_openCellWeyl (placeModel i),
      component_openCellUnipotent_jointMatrix]

/-! ### The parameters at the infinite places -/

/-- The difference of the two archimedean parameters is `s`. -/
theorem placeParameter_sub (s : ℂ) :
    placeParameter r t s (0 : Fin 2) - placeParameter r t s (1 : Fin 2) = s := by
  have h : ((r + t + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r + t + 2 ≠ 0)
  simp only [placeParameter, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  push_cast
  ring

/-- The only inversion of the interchange of two blocks is the pair `(0, 1)`. -/
theorem eq_of_mem_permutationInversions_swapBlocks {ab : Fin 2 × Fin 2}
    (h : ab ∈ Langlands.GeneralLinear.permutationInversions 2 LocalJacquet.swapBlocks) : ab = ((0 : Fin 2), (1 : Fin 2)) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ab
  have hab : a < b := (Finset.mem_filter.mp h).2.1
  have h0 : a = 0 := by omega
  have h1 : b = 1 := by omega
  subst h0 h1
  rfl

/-! ### The factorization -/

variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
  (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T'))

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)

variable (r t) in
/-- **Factorization of the archimedean block-swap integral (statement).** There is `a` such that
for `a < Re s` and every `g` at which the joint block-swap kernel is integrable, there are
Shahidi source sections `f_fin j v` at the places `v ∈ S`, linear maps `Λ_j` into the finite parts
of the two cusp forms and `K`-finite induced vectors `f_inf j i` at the infinite places such that
(i) the section near the base point `blockSwapFiniteBase r t S g` is expanded through them and the
joint transport of `Θ = cuspidalJointRealization e₀ e₁`, and (ii) for all intertwining maps
`A_i` given by intertwining integrals for `μ_i`, `blockSwapArchimedeanIntegral r t S φ s g` is
`jointCellFactor r t μ` times the product over `S` of the determinant characters and measure
ratios at `y_v = padicBlockSwapPoint v 0 g`, times the sum over `j` of the joint transports, for
the permuted joint realization `Θ^σ`, of the tensors built from the values at `y_v` of Shahidi's
operators applied to `f_fin j v` and from the open-cell forms `A_i ∘ (swapSigns)` applied to
`f_inf j i`, at the components `g_i` of `g`. -/
def JointBlockSwapFactorizationStatement (S : Finset (FinitePlace F))
    (φ : AdelicGL F N → ℂ) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) : Prop :=
  ∃ a : ℝ, ∀ s : ℂ, a < s.re → ∀ g : AdelicGL F N,
    Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
        blockSwapTwistedKernel φ s g (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
      ((archimedeanOpenCellHaar F r t).prod
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) →
    ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
        (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
      (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
      (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s)),
      (∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
        (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
        twisted (r := r) (t := t) φ s
            (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
          (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
            ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
              (Λ j (PiTensorProduct.tprod ℂ fun v =>
                (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f_fin j v).val
                  (y v)) ⊗ₜ
                PiTensorProduct.tprod ℂ (f_inf j)) g') ∧
      ∀ A : ∀ i, InducedMap (B := blockShape r t)
          (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
          (placeParameter r t s)
          (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
          (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks (placeParameter r t s)),
        (∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
          LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i)) →
        blockSwapArchimedeanIntegral r t S φ s g =
          ((jointCellFactor r t μ : ℝ) : ℂ) *
            ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 0 g) : ℂ) *
                ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
              ∑ j, jointTransport (B := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
                (fun _ => NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
                  (placeParameter r t s))
                (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks
                  (cuspidalJointRealization e₀ e₁))
                (Λ j (PiTensorProduct.tprod ℂ fun v => pairFlip.symm
                    ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
                      ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
                        (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
                        (padicSmooth v.1 (Dd.localFactor v.1)) (f_fin j v))
                      (padicBlockSwapPoint v.1 0 g))) ⊗ₜ
                  PiTensorProduct.tprod ℂ fun i => openCellIntertwining (A i) (f_inf j i))
                (fun i => (placeModel i).component g))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- At each place of `S`, Shahidi's integral converges on the whole source space for `Re s`
large. -/
theorem exists_shahidiSourceDomain_eq_top (S : Finset (FinitePlace F))
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure] (v : S) :
    ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v) = ⊤ := by
  let K := CompletionPadic.padicField v.1
  let L := padicData v.1
  let ρ₁ := π₁ v.1
  let ρ₂ := π₂ v.1
  have hρ₁ := padicAdmissible v.1 (D.localFactor v.1) (hπ₁ v.1 v.2)
  have hρ₂ := padicAdmissible v.1 (Dd.localFactor v.1) (hπ₂ v.1 v.2)
  have hs₁ := hπ₁simple v.1 v.2
  have hs₂ := hπ₂simple v.1 v.2
  let := L.topology
  let := L.valuativeRel
  let := L.localField
  let := L.secondCountableTopology
  let := padicBlockSwapCanonicalBorel v.1
  let := padicBlockSwapCanonicalHaar v.1 (μS v)
  obtain ⟨a, ha⟩ := shahidi_convergence_addHaar K hm hn ρ₁ ρ₂
    (Langlands.PadicField.TopologicalData.shahidiIntertwiningConvergence L hm hn) hρ₁ hs₁ hρ₂ hs₂
  exact ⟨a, ha (μS v)⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The semilocal block-swap integral at the archimedean matrix assembled from local matrices
`X i`: if the section near the base point `blockSwapFiniteBase r t S g` is expanded through
source sections `f' j v`, linear maps `Λ j` and induced vectors `f_inf j`, the semilocal integral
is the product over `S` of the determinant characters and measure ratios times the sum of the
joint transports of the tensors built from Shahidi's operators applied to the `f' j v`, at the
open-cell points `w_i u_i(X i) g_i`. -/
theorem semilocalIntegral_jointMatrix (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (s : ℂ) (g : AdelicGL F N) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    {d : ℕ}
    (f' : Fin d → ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s))
    (hloc : ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
      (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
      twisted (r := r) (t := t) φ s
          (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f' j v).val
                (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g')
    (X : ∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i))
    (hX : Integrable (fun Y => blockSwapTwistedKernel φ s g
        (localMatricesHom r t S Y + archimedeanMatrix F r t (jointMatrix r t X)))
      (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) :
    blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t (jointMatrix r t X)) =
      (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 0 g) : ℂ) *
        ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
      ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
        (Λ j (PiTensorProduct.tprod ℂ fun v => pairFlip.symm
          ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
            ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
              (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
              (padicSmooth v.1 (Dd.localFactor v.1)) (f' j v))
            (padicBlockSwapPoint v.1 0 g))) ⊗ₜ PiTensorProduct.tprod ℂ (f_inf j))
        (fun i => LocalJacquet.openCellWeyl (placeField i) r t *
          LocalJacquet.openCellUnipotent (placeField i) r t (X i) * (placeModel i).component g) := by
  let gX : ∀ i : Index F, Langlands.GeneralLinear N (placeField i) := fun i =>
    LocalJacquet.openCellWeyl (placeField i) r t *
      LocalJacquet.openCellUnipotent (placeField i) r t (X i) * (placeModel i).component g
  let L : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] ℂ := fun j =>
    (LinearMap.proj (R := ℂ) (φ := fun _ : (∀ i : Index F,
        Langlands.GeneralLinear N (placeField i)) => ℂ) gX) ∘ₗ
      jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁) ∘ₗ
        (TensorProduct.mk ℂ _ _).flip (PiTensorProduct.tprod ℂ (f_inf j)) ∘ₗ Λ j
  let Λ' : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ := fun j =>
    (L j).compMultilinearMap (PiTensorProduct.tprod ℂ)
  have hb : ∀ Y : ∀ v : S, Rect v.1,
      blockSwapTwistedKernel φ s g
          (localMatricesHom r t S Y + archimedeanMatrix F r t (jointMatrix r t X)) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s
          (padicBlockSwapPoint v.1 (archimedeanMatrix F r t (jointMatrix r t X)) g) : ℂ)) *
          ∑ j, Λ' j (fun v => (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
            (f' j v).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (Y v) *
              padicBlockSwapPoint v.1 (archimedeanMatrix F r t (jointMatrix r t X)) g)) := by
    intro Y
    refine (blockSwapTwistedKernel_localMatricesHom S _ g φ s Y).trans ?_
    refine (congrArg (fun x => twisted (r := r) (t := t) φ s (blockSemilocal r t S _ * x))
      (padicBlockSwapSemilocalAway_jointMatrix S X g)).trans ?_
    refine (congrArg (twisted (r := r) (t := t) φ s) (mul_assoc _ _ _).symm).trans ?_
    refine (hloc _ gX).trans ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_) rfl
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (determinantTwist_blockSwap v.1 s (Y v) _)
  refine (semilocalIntegral_of_kernel D Dd S s μS φ g _ d f' Λ' hb hX).trans ?_
  have hpt0 : ∀ v : S,
      padicBlockSwapPoint v.1 (archimedeanMatrix F r t (jointMatrix r t X)) g =
        padicBlockSwapPoint v.1 0 g :=
    fun v => padicBlockSwapPoint_archimedeanMatrix v.1 _ g
  simp only [hpt0]
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 4000000 in
/-- The slot integrability of the joint realization of the pair of cusp forms, for `Re s` beyond
the bound `c` given by `exists_isSlotIntegrable`. -/
theorem isSlotIntegrable_cuspidalJoint
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      IsSlotIntegrable μ LocalJacquet.swapBlocks (fun _ => placeParameter r t s)
        (cuspidalJointRealization e₀ e₁) := by
  obtain ⟨c₀, hc₀⟩ := exists_isModerate_cuspidalJoint T (dualRealization T')
  have hmod : IsModerateJoint (cuspidalJointRealization e₀ e₁) c₀ := hc₀ π e₀ e₁
  have hΘ : IsJointRealization (cuspidalJointRealization e₀ e₁) :=
    isJointRealization_cuspidalJoint e₀ e₁ he₀ he₁
  obtain ⟨c, hc⟩ := exists_isSlotIntegrable (W := PairFinite T (dualRealization T'))
    (B := blockShape r t) μ LocalJacquet.swapBlocks c₀
  refine ⟨c, fun s hcs => ?_⟩
  have hc' := hc π (fun _ => placeParameter r t s)
  refine hc' (fun i ab hab => ?_) _ hΘ hmod
  obtain rfl := eq_of_mem_permutationInversions_swapBlocks hab
  change c < (placeParameter r t s (0 : Fin 2)).re - (placeParameter r t s (1 : Fin 2)).re
  rw [← Complex.sub_re, placeParameter_sub]
  exact hcs

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The archimedean block-swap integral in terms of the archimedean intertwining operators: if
the section near the base point `blockSwapFiniteBase r t S g` is expanded through source sections
`f' j v`, linear maps `Λ j` and induced vectors `f_inf j`, the joint kernel is integrable and the
joint realization is slot integrable, then `blockSwapArchimedeanIntegral r t S φ s g` is
`jointCellFactor r t μ` times the product over `S` of the determinant characters and measure
ratios times the sum of the joint transports, for the permuted joint realization, of the tensors
built from Shahidi's operators applied to the `f' j v` and the open-cell forms of the `A i`
applied to the `f_inf j i`. -/
theorem blockSwapArchimedeanIntegral_eq_sum (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (hirr : ∀ i k, (π i k).IsIrreducibleAdmissible)
    (s : ℂ) (g : AdelicGL F N) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) {d : ℕ}
    (f' : Fin d → ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
    (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
    (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s))
    (hloc : ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
      (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
      twisted (r := r) (t := t) φ s
          (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
            (Λ j (PiTensorProduct.tprod ℂ fun v =>
              (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f' j v).val
                (y v)) ⊗ₜ
              PiTensorProduct.tprod ℂ (f_inf j)) g')
    (hInt : Integrable (fun p : MatInf × (∀ v : S, Rect v.1) =>
        blockSwapTwistedKernel φ s g (archimedeanMatrix F r t p.1 + localMatricesHom r t S p.2))
      ((archimedeanOpenCellHaar F r t).prod
        (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)))
    (hslot : IsSlotIntegrable μ LocalJacquet.swapBlocks (fun _ => placeParameter r t s)
      (cuspidalJointRealization e₀ e₁))
    (A : ∀ i, InducedMap (B := blockShape r t)
      (B' := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks) (π i)
      (placeParameter r t s)
      (permutedBlocks (B := blockShape r t) LocalJacquet.swapBlocks (π i))
      (NormalizedIntertwining.permutedParameter (B := blockShape r t) LocalJacquet.swapBlocks
        (placeParameter r t s)))
    (hA : ∀ i, IsIntertwiningIntegral (F := placeField i) (B := blockShape r t) (μ i)
      LocalJacquet.swapBlocks (π i) (placeParameter r t s) (A i)) :
    blockSwapArchimedeanIntegral r t S φ s g =
      ((jointCellFactor r t μ : ℝ) : ℂ) *
        ((∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 0 g) : ℂ) *
            ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)) *
          ∑ j, jointTransport
            (B := NormalizedIntertwining.permutedShape (blockShape r t) LocalJacquet.swapBlocks)
            (fun _ => NormalizedIntertwining.permutedParameter (B := blockShape r t)
              LocalJacquet.swapBlocks (placeParameter r t s))
            (jointPermuted (B := blockShape r t) LocalJacquet.swapBlocks
              (cuspidalJointRealization e₀ e₁))
            (Λ j (PiTensorProduct.tprod ℂ fun v => pairFlip.symm
                ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
                  ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
                    (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
                    (padicSmooth v.1 (Dd.localFactor v.1)) (f' j v))
                  (padicBlockSwapPoint v.1 0 g))) ⊗ₜ
              PiTensorProduct.tprod ℂ fun i => openCellIntertwining (A i) (f_inf j i))
            (fun i => (placeModel i).component g)) := by
  have hadm : ∀ i k, IsAdmissibleGKModule (π i k).gkRep := fun i k => (hirr i k).2
  let K : ℂ := ∏ v : S,
    (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 0 g) : ℂ) *
      ((padicBlockSwapMeasureRatio v.1 (μS v) : ℝ) : ℂ)
  let cvec : Fin d → PairFinite T (dualRealization T') := fun j =>
    Λ j (PiTensorProduct.tprod ℂ fun v => pairFlip.symm
      ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
        ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
          (modulusScaling v.1 (μS v)) (padicSmooth v.1 (D.localFactor v.1))
          (padicSmooth v.1 (Dd.localFactor v.1)) (f' j v))
        (padicBlockSwapPoint v.1 0 g)))
  let gc : ∀ i : Index F, Langlands.GeneralLinear N (placeField i) := fun i =>
    (placeModel i).component g
  let G : (∀ i : Index F, Matrix (Fin (t + 1)) (Fin (r + 1)) (placeField i)) → ℂ := fun X =>
    ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
      (cvec j ⊗ₜ PiTensorProduct.tprod ℂ (f_inf j))
      fun i => LocalJacquet.openCellWeyl (placeField i) r t *
        LocalJacquet.openCellUnipotent (placeField i) r t (X i) * gc i
  have hae : ∀ᵐ X ∂jointCellMeasure r t μ,
      blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t (jointMatrix r t X)) =
        K * G X := by
    filter_upwards [ae_jointMatrix μ hInt.prod_right_ae] with X hX
    refine semilocalIntegral_jointMatrix e₀ e₁ D Dd S s g μS f' Λ f_inf hloc X
      (hX.congr (ae_of_all _ fun Y => ?_))
    exact congrArg (blockSwapTwistedKernel φ s g) (add_comm _ _)
  have hstep : blockSwapArchimedeanIntegral r t S φ s g =
      ((jointCellFactor r t μ : ℝ) : ℂ) * (K * ∫ X, G X ∂jointCellMeasure r t μ) := by
    unfold blockSwapArchimedeanIntegral
    rw [integral_archimedeanOpenCellHaar μ, integral_congr_ae hae, integral_const_mul,
      Complex.real_smul]
  refine hstep.trans (congrArg (((jointCellFactor r t μ : ℝ) : ℂ) * ·) ?_)
  by_cases hK0 : K = 0
  · exact ((congrArg (· * _) hK0).trans (zero_mul _)).trans
      ((zero_mul _).symm.trans (congrArg (· * _) hK0.symm))
  have hSL : Integrable
      (fun Z => blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t Z))
      (archimedeanOpenCellHaar F r t) := by
    refine hInt.integral_prod_left.congr (ae_of_all _ fun Z => ?_)
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    exact congrArg (blockSwapTwistedKernel φ s g) (add_comm _ _)
  have hGint : Integrable G (jointCellMeasure r t μ) := by
    refine ((integrable_comp_jointMatrix μ hSL).const_mul K⁻¹).congr (hae.mono fun X hX => ?_)
    exact (congrArg (K⁻¹ * ·) hX).trans (inv_mul_cancel_left₀ hK0 _)
  have hfin := integral_sum_jointTransport_openCell realizationTransport
    (isJointRealization_cuspidalJoint e₀ e₁ he₀ he₁) hadm μ hA hslot cvec f_inf gc hGint
  exact congrArg (K * ·) hfin


set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
/-- The joint local sections near the base point `blockSwapFiniteBase r t S g`, with the source
sections in the domain of Shahidi's integral at each place of `S`, provided that this domain is
the whole source space at every place of `S`. -/
theorem exists_sourceDomain_sections (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (s : ℂ) (g : AdelicGL F N) (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (hdom : ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v) = ⊤) :
    ∃ (d : ℕ) (f_fin : Fin d → ∀ v : S,
        (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v))
      (Λ : Fin d → (⨂[ℂ] v : S, PairSpace D Dd v.1) →ₗ[ℂ] PairFinite T (dualRealization T'))
      (f_inf : Fin d → ∀ i, inducedKFinite (π i) (placeParameter r t s)),
      ∀ (y : ∀ v : S, FiniteLocalGL F Nv v.1)
        (g' : ∀ i : Index F, Langlands.GeneralLinear N (placeField i)),
        twisted (r := r) (t := t) φ s
            (blockSemilocal r t S y * jointInclusion N g' * blockSwapFiniteBase r t S g) =
          (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
            ∑ j, jointTransport (fun _ => placeParameter r t s) (cuspidalJointRealization e₀ e₁)
              (Λ j (PiTensorProduct.tprod ℂ fun v =>
                (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f_fin j v).val
                  (y v)) ⊗ₜ
                PiTensorProduct.tprod ℂ (f_inf j)) g' := by
  have hS : ∀ v ∈ S, comp F N v (blockSwapFiniteBase r t S g) = 1 :=
    fun v hv => comp_blockSwapFiniteBase g hv
  have hinf : AdelicGL.infinite F N (blockSwapFiniteBase r t S g) = 1 :=
    infinite_blockSwapFiniteBase S g
  have hJ : JointLocalSectionsStatement e₀ e₁ D Dd S φ s (blockSwapFiniteBase r t S g) :=
    jointLocalSections e₀ e₁ D Dd S hφ hspan he₀ he₁ s hS hinf
  obtain ⟨d, f, Λ, f_inf, hloc⟩ := hJ
  exact ⟨d, fun j v => ⟨f j v, Submodule.eq_top_iff'.mp (hdom v) (f j v)⟩, Λ, f_inf, hloc⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **Factorization of the archimedean block-swap integral.** Under the block-model and
irreducible-admissibility hypotheses at the infinite places, `HasFiniteSliceSpan`, and
admissibility and simplicity of the local factors at the places of `S`,
`JointBlockSwapFactorizationStatement` holds for all Haar measures `μS` and `μ`. -/
theorem jointBlockSwapFactorization (S : Finset (FinitePlace F)) {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (hirr : ∀ i k, (π i k).IsIrreducibleAdmissible)
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure]
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i)) :
    JointBlockSwapFactorizationStatement r t e₀ e₁ D Dd S φ μS μ := by
  choose a ha using exists_shahidiSourceDomain_eq_top D Dd S hπ₁ hπ₁simple hπ₂ hπ₂simple μS
  obtain ⟨c, hc⟩ := isSlotIntegrable_cuspidalJoint e₀ e₁ he₀ he₁ μ
  refine ⟨∑ v, |a v| + |c|, fun s hs g hInt => ?_⟩
  have hsum : 0 ≤ ∑ v, |a v| := Finset.sum_nonneg fun v _ => abs_nonneg (a v)
  have hsv (v : S) : a v < s.re :=
    lt_of_le_of_lt ((le_abs_self (a v)).trans
      (Finset.single_le_sum (fun w _ => abs_nonneg (a w)) (Finset.mem_univ v)))
      (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg c)) hs)
  have hcs : c < s.re :=
    lt_of_le_of_lt ((le_abs_self c).trans (le_add_of_nonneg_left hsum)) hs
  have hdom : ∀ v : S,
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μS v) = ⊤ :=
    fun v => ha v s (hsv v)
  have hsec := exists_sourceDomain_sections (r := r) (t := t) (φ := φ) e₀ e₁ D Dd S hφ hspan
    he₀ he₁ s g μS hdom
  obtain ⟨d, f', Λ, f_inf, hloc⟩ := hsec
  refine ⟨d, f', Λ, f_inf, hloc, fun A hA => ?_⟩
  exact blockSwapArchimedeanIntegral_eq_sum (r := r) (t := t) (φ := φ) e₀ e₁ D Dd S
    he₀ he₁ hirr s g μS μ f' Λ f_inf hloc hInt (hc s hcs) A hA

end Langlands.Global.CuspidalPairEisenstein
