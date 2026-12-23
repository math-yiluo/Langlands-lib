import Langlands.Global.HermitianDualGram
import Langlands.Global.HermitianPlaneQuotient

/-! # Weighted displacements of plane isometries -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Matrix NumberField
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel

variable {B D ι : Type} [Ring B] [Algebra ℚ B] [DivisionRing D] [Algebra ℚ D]
    [Fintype ι] [DecidableEq ι]
section Weight
variable (e : B ≃ₐ[ℚ] Matrix ι ι D) (k : ι → Dˣ) (S : Type) [CommRing S] [Algebra ℚ S]
local notation "A" => S ⊗[ℚ] D
local notation "U" => S ⊗[ℚ] B

/-- Entries of the matrix after weighting the rows by a reference diagonal. -/
def gramRows : U →ₗ[S] (ι → ι → A) where
  toFun x := Matrix.diagonal (fun j => (1:S) ⊗ₜ[ℚ] (k j:D)) * tensorMatrixChart e S x
  map_add' x y := by rw [map_add,mul_add]
  map_smul' r x := by rw [map_smul,mul_smul_comm]; rfl

theorem gramRows_apply (x : U) (i j : ι) :
    gramRows e k S x i j = ((1:S) ⊗ₜ[ℚ] (k i:D)) * tensorMatrixChart e S x i j :=
  Matrix.diagonal_mul _ _ _ _

theorem gramRows_injective : Function.Injective (gramRows e k S) := by
  intro x y h
  apply (tensorMatrixChart e S).injective
  ext i j
  have hu := (k i).isUnit.map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] A)
  have he := congrFun (congrFun h i) j
  rw [gramRows_apply,gramRows_apply] at he
  exact hu.mul_left_cancel he

/-- A chart with diagonal `d` in which the right diagonal factor separates
from the row weighting and the relative coefficient `a`. -/
def IsWeightedGramChart (a : B) (f : B ≃ₐ[ℚ] Matrix ι ι D) (d : ι → D) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra ℚ T] (z : T ⊗[ℚ] B), tensorMatrixChart f T z =
    Matrix.of (gramRows e k T (((1:T) ⊗ₜ[ℚ] a) * z)) *
      Matrix.diagonal (fun i => (1:T) ⊗ₜ[ℚ] d i)

theorem isWeightedGramChart_dual (a : B) (d : ι → Dˣ)
    (ha : (diagonalGramUnit k : Matrix ι ι D) * e a = diagonalGramUnit d) :
    IsWeightedGramChart e k a (dualGramChart e d) (fun i => (↑(d i)⁻¹:D)) := by
  intro T _ _ z
  exact tensorMatrixChart_dualGram k a ha T z
end Weight

variable {σ τ : AlgebraInvolution ℚ B} {θ : AlgebraInvolution ℚ D} {a : B}
    {e f : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {k : Option ι → Dˣ} {d : Option ι → D}
    (ht : IsFrameAdjoint σ a τ) (h : IsDiagonalChart τ θ f d)
    (b : D) (hb : b + θ b = d none)
section Scalar
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "A" => S ⊗[ℚ] D
local notation "U" => S ⊗[ℚ] B
local notation "L" => frameLineGroup (σ.baseChange S) ((1:S) ⊗ₜ[ℚ] a)
local notation "K" => extendedPlaneStabilizer θ (d ∘ some) b S
local notation "V" => ((ι → A) × A × A)
local notation "bs" => (1:S) ⊗ₜ[ℚ] b
local notation "cs" => (fun i => (1:S) ⊗ₜ[ℚ] d (some i))

/-- Read selected entries of the displacement on test columns. -/
def planeBlockEntries (θ : AlgebraInvolution ℚ D) (c : ι → D) (S : Type) [CommRing S] [Algebra ℚ S]
    (u : ι → S ⊗[ℚ] D) (g : pairingIsometries S
      (extendedFramePair (θ.baseChange S) (fun j => (1:S) ⊗ₜ[ℚ] c j)))
    (i j : Option ι) : S ⊗[ℚ] D :=
  let v := planeTest u (Pi.single j 1)
  planeRead (g.val v - v) i

variable [Module.Finite ℚ B] [Module.Finite ℚ D] [TopologicalSpace S] [IsTopologicalRing S]
private local instance : TopologicalSpace U := moduleTopology S U
private local instance : IsModuleTopology S U := ⟨rfl⟩
private local instance : IsTopologicalRing U := IsModuleTopology.isTopologicalRing S U

/-- Local line group as the plane stabilizer. -/
def IsFrameAdjoint.planeFactorEquiv (ht : IsFrameAdjoint σ a τ) (h : IsDiagonalChart τ θ f d)
    (b : D) (hb : b + θ b = d none) (S : Type) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace S] [IsTopologicalRing S] :
    frameLineGroup (σ.baseChange S) ((1:S) ⊗ₜ[ℚ] a) ≃ₜ* extendedPlaneStabilizer θ (d ∘ some) b S :=
  (ht.baseChange S).continuousEquiv.trans ((h.baseChange S).planeHomeomorphism
    ((1:S) ⊗ₜ[ℚ] b) (IsDiagonalChart.planeTrace_baseChange b hb S))

local notation "Φ" => ht.planeFactorEquiv h b hb S

/-- The common weighted matrix controls the entire displacement. -/
theorem IsWeightedGramChart.displacement (hw : IsWeightedGramChart e k a f d) (g : L) (v : V) :
    (Φ g).val.val v - v = planeInsert bs
      (Matrix.of (gramRows e k S (((1:S) ⊗ₜ[ℚ] a) * (g.val.val - 1))) *ᵥ
        planeDualColumn (θ.baseChange S) cs bs v) := by
  exact (h.baseChange S).planeEquiv_displacement bs (IsDiagonalChart.planeTrace_baseChange b hb S)
    ((ht.baseChange S).equiv g) _ (hw S (g.val.val - 1)) v

/-- Testing on the inverse diagonal recovers every entry. -/
theorem IsWeightedGramChart.blockEntries (hw : IsWeightedGramChart e k a f d) (g : L)
    (u : ι → A) (hu : ∀ j, cs j * u j = 1) :
    planeBlockEntries θ (d ∘ some) S u (Φ g).val =
      gramRows e k S (((1:S) ⊗ₜ[ℚ] a) * (g.val.val - 1)) := by
  funext i j
  simp only [planeBlockEntries,hw.displacement ht h b hb S,planeRead_insert,
    planeDualColumn_test (θ.baseChange S) bs hu]
  simp [mulVec,dotProduct,Pi.single_apply,mul_ite]
end Scalar

variable [Module.Finite ℚ B] [Module.Finite ℚ D]
local notation "Af" => FiniteAdeles ℚ

theorem IsFrameAdjoint.linePlaneEquiv_apply (t : rationalLevels σ) (ht : IsFrameAdjoint σ (t:B) τ)
    (x : adelicFrameLineGroup σ t) :
    ht.linePlaneEquiv t h b hb x = (ht.planeFactorEquiv h b hb ℝ x.1,
      ht.planeFactorEquiv h b hb Af x.2) := rfl

end Langlands.Global.WeilSiegel
