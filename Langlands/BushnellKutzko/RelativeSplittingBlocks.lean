import Langlands.BushnellKutzko.RelativeSplittingAdapted
import Langlands.BushnellKutzko.CuspidalMatrixIntertwining
import Langlands.BushnellKutzko.LevelZeroCuspidalSum

/-! # Block-diagonal integral units in an adapted splitting basis

For an `E`-basis `w` indexed by `Fin f × Fin e`, a family of `f × f` matrices over the
integers of `E` defines a block-diagonal `E`-linear endomorphism. Its membership in the steps
of the endomorphism filtration of a chain split by `w` is read from the indices of the basis
vectors, and for an adapted basis its layer reduction is the family of residues, conjugated by
the change of basis `transition`. This gives a dichotomy for a second chain `𝓛'`: either the
layer reduction of `U(𝓛) ∩ U¹(𝓛')` contains a conjugate of the unipotent radical of a proper
parabolic in one factor, or the layer reduction of `U(𝓛) ∩ U(𝓛')` is surjective.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

variable {e f : ℕ} (w : Module.Basis (Fin f × Fin e) E V)

/-- The `E`-linear endomorphism with block-diagonal matrix `diag(Z 0, …, Z (e-1))` in the
basis `w`, for matrices `Z i` over the integers of `E`. -/
def blockEnd : (Fin e → Matrix (Fin f) (Fin f) 𝔬E) →+* Module.End E V :=
  ((Matrix.toLinAlgEquiv w : Matrix (Fin f × Fin e) (Fin f × Fin e) E ≃ₐ[E] Module.End E V) :
      Matrix (Fin f × Fin e) (Fin f × Fin e) E →+* Module.End E V).comp
    ((Matrix.blockDiagonalRingHom (Fin f) (Fin e) E).comp
      (RingHom.pi fun i => (RingHom.mapMatrix (algebraMap 𝔬E E)).comp (Pi.evalRingHom _ i)))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [Module F V]
  [IsScalarTower F E V] in
theorem blockEnd_apply (Z : Fin e → Matrix (Fin f) (Fin f) 𝔬E) :
    blockEnd w Z = Matrix.toLin w w
      (Matrix.blockDiagonal fun i => (Z i).map (algebraMap 𝔬E E)) :=
  rfl

variable {w}

include hL in
omit [FiniteDimensional F E] in
/-- A block-diagonal integral endomorphism lies in step `s` of the filtration of a chain
split by `w` when `ν(w (c, i)) + s ≤ ν(w (a, i))` at every nonzero entry `(a, c)` of every
block `i`. -/
theorem blockEnd_mem_endFiltration (hw : Splits E 𝓛 w)
    (Z : Fin e → Matrix (Fin f) (Fin f) 𝔬E) (s : ℤ)
    (h : ∀ i a c, Z i a c ≠ 0 → 𝓛.index hπ (w (c, i)) + s ≤ 𝓛.index hπ (w (a, i))) :
    (blockEnd w Z).restrictScalars F ∈ 𝓛.endFiltration s := by
  rw [blockEnd_apply]
  refine toLin_mem_endFiltration 𝓛 hL hπ hw _ s fun j l hne => ?_
  obtain ⟨a, i⟩ := j
  obtain ⟨c, i'⟩ := l
  rw [Matrix.blockDiagonal_apply'] at hne ⊢
  by_cases hii : i = i'
  · subst hii
    simp only [↓reduceIte, Matrix.map_apply] at hne ⊢
    have hz : Z i a c ≠ 0 := by
      intro h0
      apply hne
      rw [h0, map_zero]
    have h1 := h i a c hz
    have h2 := shift_nonneg_of_integer 𝓛 hL (Z i a c)
    change 𝓛.index hπ (w (c, i)) + s ≤
      𝓛.index hπ (w (a, i)) + StratumEquivalence.shift 𝓛 hL ((Z i a c : 𝔬E) : E)
    omega
  · simp only [hii, ↓reduceIte, ne_eq, not_true_eq_false] at hne

variable (w) in
/-- The `E`-linear unit with block-diagonal matrix `diag(Y 0, …, Y (e-1))` in the basis `w`,
for invertible matrices `Y i` over the integers of `E`. -/
def blockUnit (Y : Fin e → GeneralLinear f 𝔬E) : (Module.End E V)ˣ :=
  Units.map (blockEnd w).toMonoidHom (MulEquiv.piUnits.symm Y)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [Module F V]
  [IsScalarTower F E V] in
theorem blockUnit_val (Y : Fin e → GeneralLinear f 𝔬E) :
    ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) =
      blockEnd w (fun i => (Y i : Matrix (Fin f) (Fin f) 𝔬E)) :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [Module F V]
  [IsScalarTower F E V] in
theorem blockUnit_inv_val (Y : Fin e → GeneralLinear f 𝔬E) :
    (((blockUnit w Y)⁻¹ : (Module.End E V)ˣ) : Module.End E V) =
      blockEnd w (fun i => ((Y i)⁻¹ : GeneralLinear f 𝔬E).val) :=
  rfl

include hL in
/-- If the indices of the basis vectors are constant on every block, block-diagonal integral
units and their inverses preserve the chain. -/
theorem blockUnit_mem_endFiltration_zero (hw : Splits E 𝓛 w)
    (hconst : ∀ i a c, 𝓛.index hπ (w (c, i)) = 𝓛.index hπ (w (a, i)))
    (Y : Fin e → GeneralLinear f 𝔬E) :
    ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V).restrictScalars F ∈
        𝓛.endFiltration 0 ∧
      (((blockUnit w Y)⁻¹ : (Module.End E V)ˣ) : Module.End E V).restrictScalars F ∈
        𝓛.endFiltration 0 := by
  constructor
  · rw [blockUnit_val]
    exact blockEnd_mem_endFiltration 𝓛 hL hπ hw _ 0 fun i a c _ => by
      rw [add_zero, hconst i a c]
  · rw [blockUnit_inv_val]
    exact blockEnd_mem_endFiltration 𝓛 hL hπ hw _ 0 fun i a c _ => by
      rw [add_zero, hconst i a c]

/-- An `E`-linear endomorphism preserving the chain lies in the order of the chain over the
integers of `E`. -/
theorem mem_order_subfieldChain {x : Module.End E V}
    (h : x.restrictScalars F ∈ 𝓛.endFiltration 0) : x ∈ (𝓛.subfieldChain E hL).order := by
  rw [LatticeChain.mem_order]
  intro i v hv
  have h1 := h i v hv
  rw [add_zero] at h1
  exact h1

variable (hw : Splits E 𝓛 w) (he : e = (𝓛.subfieldChain E hL).period)
  (hν : ∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ))

include hw hν in
/-- For an adapted basis, block-diagonal integral units lie in `U(𝓛)`. -/
theorem blockUnit_mem_unitFiltration (Y : Fin e → GeneralLinear f 𝔬E) :
    blockUnit w Y ∈ (𝓛.subfieldChain E hL).unitFiltration 0 := by
  have h := blockUnit_mem_endFiltration_zero 𝓛 hL hπ hw
    (fun i a c => by rw [hν c i, hν a i]) Y
  rw [LatticeChain.mem_unitFiltration_zero]
  exact ⟨mem_order_subfieldChain 𝓛 hL h.1, mem_order_subfieldChain 𝓛 hL h.2⟩

/-- **Layer reduction of a block-diagonal unit.** In an adapted basis, the `i`-th component of
the layer reduction of `diag(Y 0, …, Y (e-1))` is the conjugate of the residue of `Y i` by
`transition i`. -/
theorem layerReduction_blockUnit
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (Y : Fin e → GeneralLinear f 𝔬E) (i : Fin e) :
    φ ⟨blockUnit w Y, blockUnit_mem_unitFiltration 𝓛 hL hπ hw hν Y⟩ i =
      transition 𝓛 hL hπ hw he hν b i * Matrix.GeneralLinearGroup.map (residue 𝔬E) (Y i) *
        (transition 𝓛 hL hπ hw he hν b i)⁻¹ := by
  have h := layerReduction_mul_transition 𝓛 hL hπ hw he hν hφ
    ⟨blockUnit w Y, blockUnit_mem_unitFiltration 𝓛 hL hπ hw hν Y⟩
    (Matrix.blockDiagonal fun i => (Y i : Matrix (Fin f) (Fin f) 𝔬E).map (algebraMap 𝔬E E))
    rfl i (Y i : Matrix (Fin f) (Fin f) 𝔬E) (fun a c => by
      rw [Matrix.blockDiagonal_apply_eq]
      rfl)
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  exact h

end Langlands.BushnellKutzko.RelativeSplitting
