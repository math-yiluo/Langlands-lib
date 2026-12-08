import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Archimedean.HilbertGlobalizationStatement
import Langlands.Representation.Archimedean.RealGKSubmodule

/-!
# Blocks of matrix coefficients of Banach representations of `GL_n(ℝ)` and `GL_n(ℂ)`

For a jointly continuous representation `R` of `GL_n(F)` on a complex Banach space `H` and a
continuous linear functional `ℓ` on `H`, the matrix coefficients `g ↦ ℓ(R(g) v)` of the smooth
vectors `v` form a block. When `R` is topologically irreducible and `ℓ ≠ 0`, the coefficient
map is injective, and the `K`-finite functions of the block are the coefficients of the
`K`-finite smooth vectors. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

universe uH

section Coefficients

variable {F : Type} [RCLike F] {n : ℕ} {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (R : Langlands.GeneralLinear n F →* (H →L[ℂ] H)) (ℓ : H →L[ℂ] ℂ)

/-- The matrix coefficients `v ↦ (g ↦ ℓ(R(g) v))` of the smooth vectors of `R`. -/
def coefficientMap :
    DerivativeSmoothVectors (matrixModel F n) R →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) where
  toFun v g := ℓ (R g (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v : H))
  map_add' v w := by
    funext g
    simp
  map_smul' c v := by
    funext g
    simp

theorem coefficientMap_apply (v : DerivativeSmoothVectors (matrixModel F n) R)
    (g : Langlands.GeneralLinear n F) :
    coefficientMap R ℓ v g =
      ℓ (R g (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v : H)) :=
  rfl

/-- Matrix coefficients of smooth vectors are smooth. -/
theorem contMDiff_coefficientMap (v : DerivativeSmoothVectors (matrixModel F n) R) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (coefficientMap R ℓ v) :=
  (ℓ.restrictScalars ℝ).contDiff.contMDiff.comp
    (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v).2

/-- Right translation of a matrix coefficient is the coefficient of the translated vector. -/
theorem rightTranslation_coefficientMap (g : Langlands.GeneralLinear n F)
    (v : DerivativeSmoothVectors (matrixModel F n) R) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g (coefficientMap R ℓ v) =
      coefficientMap R ℓ (DerivativeSmoothVectors.representation (matrixModel F n) R g v) := by
  funext x
  change ℓ (R (x * g) _) = ℓ (R x _)
  rw [DerivativeSmoothVectors.toSmooth_representation, smoothRepresentation_apply, map_mul]
  rfl

/-- The right derivative of a matrix coefficient is the coefficient of the derived vector. -/
theorem rightDerivative_coefficientMap (X : Matrix (Fin n) (Fin n) F)
    (v : DerivativeSmoothVectors (matrixModel F n) R) :
    rightDerivative (matrixModel F n) X (coefficientMap R ℓ v) =
      coefficientMap R ℓ (DerivativeSmoothVectors.operator (matrixModel F n) R X v) := by
  funext g
  set w : H := (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v : H)
  have hv : Langlands.Archimedean.IsSmoothVector (matrixModel F n) R w :=
    (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v).2
  have hf : MDifferentiableAt (matrixModel F n) 𝓘(ℝ, H) (orbitMap R w) 1 :=
    hv.mdifferentiableAt (by simp)
  let A : H →L[ℝ] ℂ := (ℓ.comp (R g)).restrictScalars ℝ
  have hA : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, ℂ) A (orbitMap R w 1) :=
    A.differentiableAt.mdifferentiableAt
  have he : (fun h => coefficientMap R ℓ v (g * h)) = A ∘ orbitMap R w := by
    funext h
    simp only [coefficientMap_apply, Function.comp_apply, A, orbitMap, map_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp]
    rfl
  change mfderiv (matrixModel F n) 𝓘(ℝ, ℂ) (fun h => coefficientMap R ℓ v (g * h)) 1 X = _
  rw [he, mfderiv_comp 1 hA hf, ContinuousLinearMap.mfderiv_eq]
  change ℓ (R g (lieDerivative (matrixModel F n) R X w)) = _
  rw [coefficientMap_apply, DerivativeSmoothVectors.toSmooth_operator, smoothLieDerivative_apply]

variable [CompleteSpace H]

/-- Matrix coefficients of a jointly continuous representation have moderate growth. -/
theorem exists_norm_coefficientMap_le (hR : IsContinuousRepresentation R)
    (v : DerivativeSmoothVectors (matrixModel F n) R) :
    ∃ (C : ℝ) (k : ℕ), ∀ g : Langlands.GeneralLinear n F,
      ‖coefficientMap R ℓ v g‖ ≤ C * unitHeight (A := Matrix (Fin n) (Fin n) F) g ^ k := by
  obtain ⟨C, d, hC, hbound⟩ := exists_norm_le_unitHeight_pow F n R hR
  set w : H := (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v : H)
  refine ⟨‖ℓ‖ * C * ‖w‖, d, fun g => ?_⟩
  rw [coefficientMap_apply]
  calc ‖ℓ (R g w)‖ ≤ ‖ℓ‖ * ‖R g w‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (‖R g‖ * ‖w‖) := by gcongr; exact (R g).le_opNorm w
    _ ≤ ‖ℓ‖ * ((C * unitHeight (A := Matrix (Fin n) (Fin n) F) g ^ d) * ‖w‖) := by
        gcongr; exact hbound g
    _ = ‖ℓ‖ * C * ‖w‖ * unitHeight (A := Matrix (Fin n) (Fin n) F) g ^ d := by ring

/-- The block of matrix coefficients `g ↦ ℓ(R(g) v)` of the smooth vectors `v` of a jointly
continuous Banach representation `R` of `GL_n(F)`. -/
def coefficientBlock (hR : IsContinuousRepresentation R) : Block F n where
  space := LinearMap.range (coefficientMap R ℓ)
  smooth := by
    rintro _ ⟨v, rfl⟩
    exact contMDiff_coefficientMap R ℓ v
  translate := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨_, (rightTranslation_coefficientMap R ℓ g v).symm⟩
  derivative := by
    rintro X _ ⟨v, rfl⟩
    exact ⟨_, (rightDerivative_coefficientMap R ℓ X v).symm⟩
  moderateGrowth := by
    rintro _ ⟨v, rfl⟩
    exact exists_norm_coefficientMap_le R ℓ hR v

omit [CompleteSpace H] in
/-- For a topologically irreducible `R` and `ℓ ≠ 0` the coefficient map is injective: the
vectors `u` with `ℓ(R(g) u) = 0` for all `g` form a closed invariant subspace on which `ℓ`
vanishes, hence the zero subspace. -/
theorem coefficientMap_injective (hirr : IsTopologicallyIrreducible R) (hℓ : ℓ ≠ 0) :
    Function.Injective (coefficientMap R ℓ) := by
  let W : Submodule ℂ H :=
    { carrier := {u | ∀ g, ℓ (R g u) = 0}
      add_mem' := fun {u v} hu hv g => by
        simp only [map_add, hu g, hv g, add_zero]
      zero_mem' := fun g => by simp
      smul_mem' := fun c u hu g => by
        simp only [map_smul, hu g, smul_zero] }
  have hWc : IsClosed (W : Set H) := by
    have hset : (W : Set H) = ⋂ g, {u | ℓ (R g u) = 0} := by
      ext u
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [hset]
    exact isClosed_iInter fun g => isClosed_eq (ℓ.comp (R g)).continuous continuous_const
  have hWi : ∀ (g : Langlands.GeneralLinear n F), ∀ w ∈ W, R g w ∈ W := by
    intro g w hw h
    have hgh := hw (h * g)
    rw [map_mul] at hgh
    exact hgh
  have hWtop : W ≠ ⊤ := by
    intro htop
    apply hℓ
    ext u
    have hu : u ∈ W := htop ▸ Submodule.mem_top
    simpa using hu 1
  have hW : W = ⊥ := (hirr.2 W hWc hWi).resolve_right hWtop
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hmem : (DerivativeSmoothVectors.toSmooth (matrixModel F n) R v : H) ∈ W :=
    fun g => congrFun hv g
  rw [hW, Submodule.mem_bot] at hmem
  rw [Submodule.mem_bot]
  exact (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).map_eq_zero_iff.mp
    (Subtype.ext hmem)

end Coefficients

section KFinite

variable {F : Type} [RCLike F] {n : ℕ}

/-- For a representation of `GL_n(F)`, finiteness under the compact group `O(n)` or `U(n)`
acting through `Unitary.toUnits` is membership in the `K`-finite vectors: both orbits are the
same set of translates. -/
theorem isFiniteVector_comp_toUnits_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Langlands.GeneralLinear n F) W) (v : W) :
    FiniteVectors.IsFiniteVector (ρ.comp Unitary.toUnits) v ↔
      v ∈ kFiniteVectors ρ (unitaryCompact F n) := by
  have hspan : FiniteVectors.orbitSpan (ρ.comp Unitary.toUnits) v =
      FiniteVectors.orbitSpan (ρ.comp (unitaryCompact F n).subtype) v := by
    unfold FiniteVectors.orbitSpan
    congr 1
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨Unitary.toUnits u, u.2⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k : Langlands.GeneralLinear n F).val, k.2⟩, ?_⟩
      have hk : (Unitary.toUnits ⟨(k : Langlands.GeneralLinear n F).val, k.2⟩ :
          Langlands.GeneralLinear n F) = k := Units.ext rfl
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hk]
  change Module.Finite ℂ _ ↔ Module.Finite ℂ _
  rw [hspan]

end KFinite

section Hilbert

variable {F : Type} [RCLike F] {n : ℕ} {H : Type uH} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (R : Langlands.GeneralLinear n F →* (H →L[ℂ] H)) (ℓ : H →L[ℂ] ℂ)

/-- The coefficient map intertwines the compact action on smooth vectors with right
translation through `Unitary.toUnits`. -/
def coefficientIntertwining :
    (smoothHilbertCompactRepresentation F n R).IntertwiningMap
      ((Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)).comp Unitary.toUnits) where
  toLinearMap := coefficientMap R ℓ
  isIntertwining' k := LinearMap.ext fun v =>
    (rightTranslation_coefficientMap R ℓ (Unitary.toUnits k) v).symm

theorem coefficientIntertwining_apply (v : DerivativeSmoothVectors (matrixModel F n) R) :
    coefficientIntertwining R ℓ v = coefficientMap R ℓ v :=
  rfl

/-- A smooth vector is compact-finite exactly when its matrix coefficient is a `K`-finite
function, provided the coefficient map is injective. -/
theorem mem_smoothHilbertKFinite_iff (hinj : Function.Injective (coefficientMap R ℓ))
    (v : DerivativeSmoothVectors (matrixModel F n) R) :
    v ∈ smoothHilbertKFinite F n R ↔
      coefficientMap R ℓ v ∈
        kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F))
          (unitaryCompact F n) := by
  rw [← isFiniteVector_comp_toUnits_iff, ← coefficientIntertwining_apply,
    FiniteVectors.isFiniteVector_map_iff (coefficientIntertwining R ℓ) hinj]
  rfl

variable [CompleteSpace H]

/-- A smooth Hilbert globalization `R` of a `(𝔤, K)`-module `(ρ, π)` gives a block isomorphic
to `(ρ, π)`: the matrix coefficients `g ↦ ℓ(R(g) v)` of the smooth vectors for a nonzero
continuous functional `ℓ`; the isomorphism sends `v` to the coefficient of its image in the
compact-finite smooth vectors. -/
theorem exists_block_of_isSmoothHilbertGlobalization.{uV} {V : Type uV} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {e : V ≃ₗ[ℂ] smoothHilbertKFinite F n R}
    (he : IsSmoothHilbertGlobalization F n R ρ π e) :
    ∃ (J : Block F n) (T : V →ₗ[ℂ] J.KFinite),
      T ∈ HarishChandraPair.coefficientIntertwiners ρ π J.gkRep J.gkLie ∧
        Function.Bijective T := by
  obtain ⟨⟨hR, hirr, -⟩, -, hK, hL, -⟩ := he
  have : Nontrivial H := hirr.1
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  obtain ⟨ℓ, hℓ1, -⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.mpr hw)
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp at hℓ1
  have hinj := coefficientMap_injective R ℓ hirr hℓ
  set J := coefficientBlock R ℓ hR with hJ
  set y : V →ₗ[ℂ] DerivativeSmoothVectors (matrixModel F n) R :=
    smoothHilbertGlobalizationMap F n R e with hy
  have hy_inj : Function.Injective y :=
    (Submodule.injective_subtype _).comp e.injective
  have hmem : ∀ v, coefficientMap R ℓ (y v) ∈ J.KFinite := fun v =>
    Submodule.mem_inf.mpr ⟨LinearMap.mem_range_self _ _,
      (mem_smoothHilbertKFinite_iff R ℓ hinj (y v)).mp (e v).2⟩
  let T : V →ₗ[ℂ] J.KFinite := ((coefficientMap R ℓ).comp y).codRestrict _ hmem
  have hT : ∀ v, (T v : Langlands.GeneralLinear n F → ℂ) = coefficientMap R ℓ (y v) :=
    fun v => rfl
  have hTlie : ∀ (X : Matrix (Fin n) (Fin n) F) (v : V),
      T (π (1 ⊗ₜ[ℝ] X) v) = J.gkLie (1 ⊗ₜ[ℝ] X) (T v) := by
    intro X v
    apply Subtype.ext
    rw [hT, Block.gkLie, kFiniteLie_one_tmul_apply_coe, hT, hy, hL,
      rightDerivative_coefficientMap]
  refine ⟨J, T, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun x v => ?_⟩,
    ⟨fun v v' hvv' => ?_, fun f => ?_⟩⟩
  · apply Subtype.ext
    rw [hT, Block.gkRep, kFiniteRep_apply_coe, hT, hy, hK, rightTranslation_coefficientMap]
  · induction x using TensorProduct.inductionOn generalizing v with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul π, map_smul J.gkLie, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul, hTlie]
    | add x x' hx hx' =>
      rw [map_add π, map_add J.gkLie, LinearMap.add_apply, LinearMap.add_apply, map_add,
        hx, hx']
  · exact hy_inj (hinj (congrArg Subtype.val hvv'))
  · obtain ⟨⟨u, hu⟩, hfin⟩ := Submodule.mem_inf.mp f.2
    have hK' : u ∈ smoothHilbertKFinite F n R := by
      rw [mem_smoothHilbertKFinite_iff R ℓ hinj, hu]
      exact hfin
    refine ⟨e.symm ⟨u, hK'⟩, Subtype.ext ?_⟩
    rw [hT, hy, smoothHilbertGlobalizationMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Submodule.subtype_apply, hu]

end Hilbert

section Transfer

variable {K : Type*} [Group K] [TopologicalSpace K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}

omit [TopologicalSpace K] in
/-- Irreducibility of `(𝔤, K)`-modules transfers along a bijective intertwiner. -/
theorem isIrreducibleGKModule_of_bijective (hirr : IsIrreducibleGKModule ρV πV)
    {T : V →ₗ[ℂ] W} (hT : T ∈ HarishChandraPair.coefficientIntertwiners ρV πV ρW πW)
    (hbij : Function.Bijective T) : IsIrreducibleGKModule ρW πW := by
  obtain ⟨hTK, hTL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  have : Nontrivial V := hirr.1
  refine ⟨(LinearEquiv.ofBijective T hbij).symm.toEquiv.nontrivial, fun U hUK hUL => ?_⟩
  have hc : U.comap T = ⊥ ∨ U.comap T = ⊤ := by
    apply hirr.2
    · intro k v hv
      change T (ρV k v) ∈ U
      rw [hTK]
      exact hUK k _ hv
    · intro X v hv
      change T (πV X v) ∈ U
      rw [hTL]
      exact hUL X _ hv
  have hmap : (U.comap T).map T = U := Submodule.map_comap_eq_of_surjective hbij.2 U
  rcases hc with h | h
  · left
    rw [← hmap, h, Submodule.map_bot]
  · right
    rw [← hmap, h, Submodule.map_top, LinearMap.range_eq_top.mpr hbij.2]

/-- Admissibility of `(𝔤, K)`-modules transfers along a bijective intertwiner. -/
theorem isAdmissibleGKModule_of_bijective (hadm : IsAdmissibleGKModule ρV)
    {T : V →ₗ[ℂ] W} (hT : T ∈ HarishChandraPair.coefficientIntertwiners ρV πV ρW πW)
    (hbij : Function.Bijective T) : IsAdmissibleGKModule ρW := by
  obtain ⟨hTK, -⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  let E := LinearEquiv.ofBijective T hbij
  let A : ρW.IntertwiningMap ρV :=
    { toLinearMap := E.symm.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun w => E.injective (by
        change E (E.symm (ρW k w)) = E (ρV k (E.symm w))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply, hTK,
          show T (E.symm w) = w from E.apply_symm_apply w]) }
  exact hadm.of_injective A E.symm.injective

end Transfer

end Langlands.NormalizedIntertwining.Archimedean
