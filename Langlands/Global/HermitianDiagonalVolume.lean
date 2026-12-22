import Langlands.Global.HermitianDiagonalColumns
import Langlands.Global.HermitianDiagonalSpanning

/-! # Finite covolume of rational diagonal isometries and plane stabilizers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField Set
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

section General
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "V" => (ι → D)
local notation "U" => pairingIsometries ℚ (diagonalPair θ c)
local notation "G" => adelicDiagonalIsometries θ c
local notation "Z" => adelicDiagonalSpace ι D
local notation "j₀" => diagonalIsometryDiagonal θ c

/-- Full algebra-valued Gram matrix in a rational basis. -/
def diagonalBasisGram {κ : Type} (b : Basis κ ℚ (ι → D)) (i j : κ) :=
  diagonalPair θ c (b i) (b j)

theorem exists_isometry_of_diagonalBasisGram {κ : Type} (a b : Basis κ ℚ (ι → D))
    (h : diagonalBasisGram θ c a = diagonalBasisGram θ c b) :
    ∃ γ : U, ∀ i, γ.val (a i) = b i := by
  let f := a.equiv b (Equiv.refl κ)
  have hf (i : κ) : f (a i) = b i := by simp [f]
  let P := diagonalBilinear θ c
  have he : P.compl₁₂ f.toLinearMap f.toLinearMap = P := by
    apply a.ext
    intro i
    apply a.ext
    intro k
    change diagonalPair θ c (f (a i)) (f (a k)) = diagonalPair θ c (a i) (a k)
    rw [hf,hf]
    exact (congrFun (congrFun h i) k).symm
  exact ⟨⟨f,fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩,hf⟩

variable [Module.Finite ℚ D]
private theorem basis_in_spanning_set {S : Set (ι → D)} (h : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin (finrank ℚ V)) ℚ V, ∀ i, b i ∈ S := by
  let a := Basis.ofSpan h.ge
  let e := a.indexEquiv (finBasis ℚ V)
  refine ⟨a.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h.ge (mem_range_self _)

local notation "Af" => FiniteAdeles ℚ
private local instance : TopologicalSpace (ℝ ⊗[ℚ] D) := moduleTopology ℝ _
private local instance : TopologicalSpace (Af ⊗[ℚ] D) := moduleTopology Af _
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] diagonalIsometriesOver_locallyCompact

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
include hc hu

/-- In the anisotropic case all right orbits of rational isometries
can be reduced into a single compact set. -/
theorem exists_compact_diagonal_reduction (ha : IsAnisotropicDiagonal θ c) :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ γ : U, g * j₀ γ ∈ K := by
  obtain ⟨C,hC,hspan⟩ := exists_compact_diagonal_span θ c hc hu ha
  obtain ⟨S,hS,hgram⟩ := exists_finite_diagonalGram θ c hC
  choose b hb using fun g => basis_in_spanning_set (hspan g)
  let n := finrank ℚ V
  let M : G → Fin n → Fin n → S := fun g i k =>
    ⟨diagonalBasisGram θ c (b g) i k,hgram g _ _ (hb g i) (hb g k)⟩
  have : Finite S := hS
  choose r hr using fun m : range M => m.property
  choose K hK hk using fun m : range M => exists_compact_diagonal_columns θ c hu (b (r m)) hC
  refine ⟨_,isCompact_iUnion hK,?_⟩
  intro g
  let m : range M := ⟨M g,mem_range_self _⟩
  have he : diagonalBasisGram θ c (b (r m)) = diagonalBasisGram θ c (b g) := by
    funext i k
    exact congrArg (fun a => (a i k).val) (hr m)
  obtain ⟨γ,hγ⟩ := exists_isometry_of_diagonalBasisGram θ c _ _ he
  refine ⟨γ,mem_iUnion.mpr ⟨m,hk m _ ?_⟩⟩
  intro i
  change diagonalApply θ c g (diagonalApply θ c (j₀ γ) (diagonalVector (b (r m) i))) ∈ C
  rw [diagonalApply_diagonal,hγ]
  exact hb g i

theorem hasFiniteHaarDomain_anisotropic (ha : IsAnisotropicDiagonal θ c) :
    HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range := by
  obtain ⟨K,hK,h⟩ := exists_compact_diagonal_reduction θ c hc hu ha
  apply HasFiniteHaarDomain.of_compact (isDiscrete_diagonalIsometryDiagonal θ c)
    (hK.image continuous_inv)
  intro g
  obtain ⟨γ,hγ⟩ := h g⁻¹
  exact ⟨j₀ γ⁻¹,⟨_,rfl⟩,_,hγ,by simp⟩
end General

variable {ι D : Type} [Fintype ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    (θ : AlgebraInvolution ℚ D) (hθ : θ.IsSecondKind) (c : ι → D)
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
include hc hu hθ

theorem hasFiniteHaarDomain_diagonal : HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range :=
  hasFiniteHaarDomain_diagonal_of_anisotropic θ hθ
    (fun _ _ d => hasFiniteHaarDomain_anisotropic θ d) c hc hu

/-- All rational levels, including zero, have stabilizers of finite covolume. -/
theorem finitePlaneStabilizers (i : rationalLevels θ) :
    HasFinitePlaneStabilizerVolume θ c (planeParameter θ i) :=
  finitePlaneStabilizers_of_anisotropic θ hθ
    (fun _ _ d => hasFiniteHaarDomain_anisotropic θ d) c hc hu i

end Langlands.Global.WeilSiegel
