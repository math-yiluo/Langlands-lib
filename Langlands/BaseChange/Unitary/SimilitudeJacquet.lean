import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixCells
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeIwasawa
import Langlands.BaseChange.Unitary.SimilitudeLeviIwasawa
import Langlands.Representation.Aubert.General.GroupTransport

/-!
# Jacquet modules of unramified principal series of unitary similitude groups

The componentwise inverse transpose `g ↦ (gᵀ)⁻¹` of `∏_w GL_n(B_w)` commutes with the inverse
adjoint, so it restricts to a continuous automorphism of the similitude group, with multiplier
`λ(g)⁻¹` (`SimilitudeModel.inverseTransposeContinuousAut`); it also preserves every standard
Levi subgroup. Together with the uniqueness of the factorization of upper unipotent matrices
along a Bruhat cell, this verifies the hypotheses of
`BorelData.MatrixModel.jacquetStatement_of_inverseTranspose` for the principal-series Borel data
of the similitude group and of its standard Levi subgroups, which proves
`UnramifiedSimilitudePrincipalSeriesJacquet`.
-/

noncomputable section

open Topology
open Langlands.Shimura
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The componentwise inverse transpose on the product of general linear groups. -/
def transposePi :
    (∀ w, GeneralLinear n (C.unitary.B w)) ≃* ∀ w, GeneralLinear n (C.unitary.B w) :=
  MulEquiv.piCongrRight fun w => inverseTranspose n (C.unitary.B w)

theorem transposePi_apply (y : ∀ w, GeneralLinear n (C.unitary.B w)) (w : C.unitary.W) :
    C.transposePi y w = inverseTranspose n (C.unitary.B w) (y w) :=
  rfl

theorem transposePi_transposePi (y : ∀ w, GeneralLinear n (C.unitary.B w)) :
    C.transposePi (C.transposePi y) = y :=
  funext fun w => inverseTranspose_involutive _ _ (y w)

/-- The inverse transpose commutes with the inverse adjoint. -/
theorem twistPi_transposePi (y : ∀ w, GeneralLinear n (C.unitary.B w)) :
    C.twistPi (C.transposePi y) = C.transposePi (C.twistPi y) := by
  funext w
  apply Units.ext
  ext i j
  have h1 : ((C.transposePi y (C.unitary.bar w))⁻¹).val =
      (y (C.unitary.bar w)).val.transpose := by
    rw [transposePi_apply, ← map_inv, inverseTranspose_coe, inv_inv]
  have h2 : (C.transposePi (C.twistPi y) w).val = (C.twistPi y⁻¹ w).val.transpose := by
    rw [transposePi_apply, inverseTranspose_coe, map_inv, Pi.inv_apply]
  rw [h2, Matrix.transpose_apply, twistPi_entry, twistPi_entry, h1, Matrix.transpose_apply,
    Pi.inv_apply, inv_inv]

/-- The inverse transpose of a scalar is the inverse scalar. -/
theorem transposePi_scalar (μ : Sˣ) :
    C.transposePi (MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ)) =
      MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ⁻¹) := by
  rw [map_inv, map_inv]
  funext w
  rw [transposePi_apply, Pi.inv_apply]
  apply inverseTranspose_of_isDiag
  intro i j hij
  change C.scalarMatrix (μ : S) w i j = 0
  rw [C.scalarMatrix_apply, ite_eq_right hij]

theorem transposePi_toPi_mem (g : C.G) :
    (MulEquiv.piUnits.symm (C.transposePi (C.toPi g)), (C.multiplier g)⁻¹) ∈
      C.adjoint.similitudes := by
  apply C.mem_similitudes_of_twistPi
  rw [C.twistPi_transposePi, C.twistPi_toPi, map_mul, C.transposePi_scalar]

/-- The inverse transpose of an element of the similitude group, with multiplier `λ(g)⁻¹`. -/
def inverseTransposeFun (g : C.G) : C.G :=
  ⟨(MulEquiv.piUnits.symm (C.transposePi (C.toPi g)), (C.multiplier g)⁻¹),
    C.transposePi_toPi_mem g⟩

theorem toPi_inverseTransposeFun (g : C.G) :
    C.toPi (C.inverseTransposeFun g) = C.transposePi (C.toPi g) := by
  show MulEquiv.piUnits (C.matrixUnit (C.inverseTransposeFun g)) = _
  exact MulEquiv.apply_symm_apply MulEquiv.piUnits (C.transposePi (C.toPi g))

theorem multiplier_inverseTransposeFun (g : C.G) :
    C.multiplier (C.inverseTransposeFun g) = (C.multiplier g)⁻¹ :=
  rfl

theorem ext_toPi_multiplier {g h : C.G} (h1 : C.toPi g = C.toPi h)
    (h2 : C.multiplier g = C.multiplier h) : g = h :=
  Subtype.ext (Prod.ext (MulEquiv.piUnits.injective h1) h2)

/-- The inverse transpose automorphism of the similitude group. -/
def inverseTransposeAut : C.G ≃* C.G where
  toFun := C.inverseTransposeFun
  invFun := C.inverseTransposeFun
  left_inv g := C.ext_toPi_multiplier
    (by rw [toPi_inverseTransposeFun, toPi_inverseTransposeFun, transposePi_transposePi])
    (by rw [multiplier_inverseTransposeFun, multiplier_inverseTransposeFun, inv_inv])
  right_inv g := C.ext_toPi_multiplier
    (by rw [toPi_inverseTransposeFun, toPi_inverseTransposeFun, transposePi_transposePi])
    (by rw [multiplier_inverseTransposeFun, multiplier_inverseTransposeFun, inv_inv])
  map_mul' g h := C.ext_toPi_multiplier
    (by simp only [toPi_inverseTransposeFun, map_mul])
    (by simp only [multiplier_inverseTransposeFun, map_mul, mul_inv])

/-- The opposite unipotent radical in the product coordinates. -/
theorem mem_oppositeRadical_iff (g : C.G) :
    g ∈ C.oppositeRadical ↔ C.toPi g ∈ piLower n C.unitary.B := by
  change C.linearMatrix g ∈ lowerUnipotent n C.M ↔ _
  rw [mem_lowerUnipotent_iff, Subgroup.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ w _
    rw [mem_lowerUnipotent_iff]
    exact ⟨fun i j hij => congrFun (h1 i j hij) w, fun i => congrFun (h2 i) w⟩
  · intro h
    refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
    · exact ((mem_lowerUnipotent_iff _ _ _).mp (h w trivial)).1 i j hij
    · exact ((mem_lowerUnipotent_iff _ _ _).mp (h w trivial)).2 i

/-- A unipotent scalar is trivial. -/
theorem scalar_eq_one_of_mem_piUpper {μ : Sˣ}
    (h : (MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) :
      ∀ w, GeneralLinear n (C.unitary.B w)) ∈ piUpper n C.unitary.B) :
    (MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) :
      ∀ w, GeneralLinear n (C.unitary.B w)) = 1 := by
  funext w
  have hw := (mem_upperUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp h w trivial)
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Pi.one_apply, Units.val_one, Matrix.one_apply_eq]
    exact hw.2 i
  · rw [Pi.one_apply, Units.val_one, Matrix.one_apply_ne hij]
    change C.scalarMatrix (μ : S) w i j = 0
    rw [C.scalarMatrix_apply, ite_eq_right hij]

/-- The inverse adjoint commutes with conjugation by an element of the similitude group. -/
theorem twistPi_conj (x : C.G) (y : ∀ w, GeneralLinear n (C.unitary.B w)) :
    C.twistPi ((C.toPi x)⁻¹ * y * C.toPi x) = (C.toPi x)⁻¹ * C.twistPi y * C.toPi x := by
  rw [map_mul, map_mul, map_inv, C.twistPi_toPi, mul_inv_rev]
  set s : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier x)⁻¹)
  have hc : s * C.twistPi y = C.twistPi y * s := C.scalar_comm _ _
  calc (C.toPi x)⁻¹ * s⁻¹ * C.twistPi y * (s * C.toPi x)
      = (C.toPi x)⁻¹ * (s⁻¹ * (C.twistPi y * s)) * C.toPi x := by group
    _ = (C.toPi x)⁻¹ * C.twistPi y * C.toPi x := by rw [← hc]; group

/-- The two cell subgroups `U ∩ c U c⁻¹` and `U ∩ c Ū c⁻¹` of the product meet trivially. -/
theorem conjInter_inf_eq_bot (c : ∀ w, GeneralLinear n (C.unitary.B w)) :
    PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B) (piUpper n C.unitary.B) c ⊓
      PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B) (piLower n C.unitary.B) c =
        ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  rw [Subgroup.mem_inf, PrincipalSeries.BorelData.mem_conjInter,
    PrincipalSeries.BorelData.mem_conjInter] at hy
  have h1 : c⁻¹ * y * c = 1 := by
    funext w
    have hmem : (c⁻¹ * y * c) w ∈ upperUnipotent n (C.unitary.B w) ⊓
        lowerUnipotent n (C.unitary.B w) :=
      ⟨(Subgroup.mem_pi _).mp hy.1.2 w trivial, (Subgroup.mem_pi _).mp hy.2.2 w trivial⟩
    rwa [upperUnipotent_inf_lowerUnipotent, Subgroup.mem_bot] at hmem
  rw [Subgroup.mem_bot]
  calc y = c * (c⁻¹ * y * c) * c⁻¹ := by group
    _ = 1 := by rw [h1]; group

/-- **Factors of unipotent elements along a Bruhat cell lie in the group.** If `u ∈ N` and
`toPi u = a b` with `a ∈ U ∩ c U c⁻¹`, `b ∈ U ∩ c Ū c⁻¹` for `c = toPi x`, then `a` is the image
of an element of multiplier one. -/
theorem exists_toPi_eq_of_factorization (x u : C.G) (hu : u ∈ C.N)
    (a b : ∀ w, GeneralLinear n (C.unitary.B w)) (ha : a ∈ piUpper n C.unitary.B)
    (ha' : (C.toPi x)⁻¹ * a * C.toPi x ∈ piUpper n C.unitary.B)
    (hb : b ∈ piUpper n C.unitary.B)
    (hb' : (C.toPi x)⁻¹ * b * C.toPi x ∈ piLower n C.unitary.B)
    (hab : C.toPi u = a * b) : ∃ g : C.G, C.toPi g = a ∧ C.multiplier g = 1 := by
  have hu' := (C.mem_N_iff_toPi_mem_piUpper u).mp hu
  have hs := C.twistPi_toPi u
  set s : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier u)⁻¹)
  have hs1 : s = 1 := by
    have he : s = C.twistPi (C.toPi u) * (C.toPi u)⁻¹ := by rw [hs, mul_inv_cancel_right]
    have hsU : s ∈ piUpper n C.unitary.B := by
      rw [he]
      exact mul_mem (C.twistPi_mem_piUpper hu') (inv_mem hu')
    exact C.scalar_eq_one_of_mem_piUpper hsU
  have hfix : C.twistPi (a * b) = a * b := by rw [← hab, hs, hs1, one_mul]
  have hθA : ∀ y ∈ PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B)
      (piUpper n C.unitary.B) (C.toPi x), C.twistPi y ∈ PrincipalSeries.BorelData.conjInter
        (piUpper n C.unitary.B) (piUpper n C.unitary.B) (C.toPi x) := by
    intro y hy
    rw [PrincipalSeries.BorelData.mem_conjInter] at hy ⊢
    rw [← C.twistPi_conj]
    exact ⟨C.twistPi_mem_piUpper hy.1, C.twistPi_mem_piUpper hy.2⟩
  have hθB : ∀ y ∈ PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B)
      (piLower n C.unitary.B) (C.toPi x), C.twistPi y ∈ PrincipalSeries.BorelData.conjInter
        (piUpper n C.unitary.B) (piLower n C.unitary.B) (C.toPi x) := by
    intro y hy
    rw [PrincipalSeries.BorelData.mem_conjInter] at hy ⊢
    rw [← C.twistPi_conj]
    exact ⟨C.twistPi_mem_piUpper hy.1, C.twistPi_mem_piLower hy.2⟩
  have hfa := (NormalFormFixed.fixed_of_factorization (C.conjInter_inf_eq_bot (C.toPi x))
    C.twistPi hθA hθB ((PrincipalSeries.BorelData.mem_conjInter _ _ _ _).mpr ⟨ha, ha'⟩)
    ((PrincipalSeries.BorelData.mem_conjInter _ _ _ _).mpr ⟨hb, hb'⟩) hfix).1
  have hmem : (MulEquiv.piUnits.symm a, (1 : Sˣ)) ∈ C.adjoint.similitudes := by
    apply C.mem_similitudes_of_twistPi
    rw [inv_one, map_one, map_one, one_mul]
    exact hfa
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  show MulEquiv.piUnits (MulEquiv.piUnits.symm a) = a
  exact MulEquiv.apply_symm_apply MulEquiv.piUnits a

/-- The inverse transpose of the block scalar is its inverse. -/
theorem transposePi_blockScalar (P : StandardLeviShape C.unitary) :
    C.transposePi (C.blockScalar P) = (C.blockScalar P)⁻¹ := by
  funext w
  rw [transposePi_apply, Pi.inv_apply]
  exact inverseTranspose_of_isDiag (isDiag_diagonalUnits _)

theorem blockScalar_conj_mem_piUpper (P : StandardLeviShape C.unitary)
    {y : ∀ w, GeneralLinear n (C.unitary.B w)} (hy : y ∈ piUpper n C.unitary.B) :
    C.blockScalar P * y * (C.blockScalar P)⁻¹ ∈ piUpper n C.unitary.B :=
  (Subgroup.mem_pi _).mpr fun w _ =>
    diagonalUnits_conj_mem_upperUnipotent _ ((Subgroup.mem_pi _).mp hy w trivial)

theorem blockScalar_conj_mem_piLower (P : StandardLeviShape C.unitary)
    {y : ∀ w, GeneralLinear n (C.unitary.B w)} (hy : y ∈ piLower n C.unitary.B) :
    C.blockScalar P * y * (C.blockScalar P)⁻¹ ∈ piLower n C.unitary.B :=
  (Subgroup.mem_pi _).mpr fun w _ =>
    diagonalUnits_conj_mem_lowerUnipotent _ ((Subgroup.mem_pi _).mp hy w trivial)

/-- The Levi version of `exists_toPi_eq_of_factorization`: for `x, u` in a standard Levi, the
factor `a` comes from the Levi. -/
theorem exists_toPi_eq_of_factorization_standardLevi (P : StandardLeviShape C.unitary)
    (x u : C.G) (hx : x ∈ C.standardLevi P) (hu : u ∈ C.N) (huL : u ∈ C.standardLevi P)
    (a b : ∀ w, GeneralLinear n (C.unitary.B w)) (ha : a ∈ piUpper n C.unitary.B)
    (ha' : (C.toPi x)⁻¹ * a * C.toPi x ∈ piUpper n C.unitary.B)
    (hb : b ∈ piUpper n C.unitary.B)
    (hb' : (C.toPi x)⁻¹ * b * C.toPi x ∈ piLower n C.unitary.B)
    (hab : C.toPi u = a * b) : ∃ g ∈ C.standardLevi P, C.toPi g = a := by
  obtain ⟨g, hg, -⟩ := C.exists_toPi_eq_of_factorization x u hu a b ha ha' hb hb' hab
  refine ⟨g, ?_, hg⟩
  set c := C.blockScalar P
  have hxc : c * C.toPi x = C.toPi x * c := (C.mem_standardLevi_iff_comm P x).mp hx
  have hconj : ∀ y, (C.toPi x)⁻¹ * (c * y * c⁻¹) * C.toPi x =
      c * ((C.toPi x)⁻¹ * y * C.toPi x) * c⁻¹ := by
    intro y
    have hxc' : c⁻¹ * C.toPi x = C.toPi x * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hxc, mul_assoc, mul_inv_cancel, mul_one]
    calc (C.toPi x)⁻¹ * (c * y * c⁻¹) * C.toPi x
        = (C.toPi x)⁻¹ * c * y * (c⁻¹ * C.toPi x) := by group
      _ = (C.toPi x)⁻¹ * c * y * (C.toPi x * c⁻¹) := by rw [hxc']
      _ = (C.toPi x)⁻¹ * (c * C.toPi x) * ((C.toPi x)⁻¹ * y * C.toPi x) * c⁻¹ := by group
      _ = c * ((C.toPi x)⁻¹ * y * C.toPi x) * c⁻¹ := by rw [hxc]; group
  have hθA : ∀ y ∈ PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B)
      (piUpper n C.unitary.B) (C.toPi x), MulAut.conj c y ∈ PrincipalSeries.BorelData.conjInter
        (piUpper n C.unitary.B) (piUpper n C.unitary.B) (C.toPi x) := by
    intro y hy
    rw [PrincipalSeries.BorelData.mem_conjInter] at hy ⊢
    rw [MulAut.conj_apply, hconj]
    exact ⟨C.blockScalar_conj_mem_piUpper P hy.1, C.blockScalar_conj_mem_piUpper P hy.2⟩
  have hθB : ∀ y ∈ PrincipalSeries.BorelData.conjInter (piUpper n C.unitary.B)
      (piLower n C.unitary.B) (C.toPi x), MulAut.conj c y ∈ PrincipalSeries.BorelData.conjInter
        (piUpper n C.unitary.B) (piLower n C.unitary.B) (C.toPi x) := by
    intro y hy
    rw [PrincipalSeries.BorelData.mem_conjInter] at hy ⊢
    rw [MulAut.conj_apply, hconj]
    exact ⟨C.blockScalar_conj_mem_piUpper P hy.1, C.blockScalar_conj_mem_piLower P hy.2⟩
  have hfix : MulAut.conj c (a * b) = a * b := by
    rw [MulAut.conj_apply, ← hab, (C.mem_standardLevi_iff_comm P u).mp huL, mul_inv_cancel_right]
  have hfa := (NormalFormFixed.fixed_of_factorization (C.conjInter_inf_eq_bot (C.toPi x))
    (MulAut.conj c) hθA hθB ((PrincipalSeries.BorelData.mem_conjInter _ _ _ _).mpr ⟨ha, ha'⟩)
    ((PrincipalSeries.BorelData.mem_conjInter _ _ _ _).mpr ⟨hb, hb'⟩) hfix).1
  rw [MulAut.conj_apply] at hfa
  rw [C.mem_standardLevi_iff_comm, hg]
  calc c * a = c * a * c⁻¹ * c := by group
    _ = a * c := by rw [hfa]

/-- The inverse transpose preserves every standard Levi subgroup. -/
theorem mem_standardLevi_iff_inverseTransposeFun (P : StandardLeviShape C.unitary) (g : C.G) :
    g ∈ C.standardLevi P ↔ C.inverseTransposeFun g ∈ C.standardLevi P := by
  have key : ∀ y, Commute (C.blockScalar P) y → Commute (C.blockScalar P) (C.transposePi y) := by
    intro y h
    have h' := h.map C.transposePi
    rw [C.transposePi_blockScalar] at h'
    exact Commute.inv_left_iff.mp h'
  rw [C.mem_standardLevi_iff_comm, C.mem_standardLevi_iff_comm, toPi_inverseTransposeFun]
  refine ⟨key _, fun h => ?_⟩
  have := key _ h
  rwa [transposePi_transposePi] at this

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem continuous_inverseTransposeFun : Continuous C.inverseTransposeFun := by
  rw [C.isClosedEmbedding_toPi.isEmbedding.continuous_iff]
  have h : C.toPi ∘ C.inverseTransposeFun = C.transposePi ∘ C.toPi :=
    funext C.toPi_inverseTransposeFun
  rw [h]
  exact continuous_pi fun w => (continuous_inverseTranspose n _).comp
    ((continuous_apply w).comp C.isClosedEmbedding_toPi.continuous)

/-- The inverse transpose as a continuous automorphism of the similitude group. -/
def inverseTransposeContinuousAut : C.G ≃ₜ* C.G where
  toMulEquiv := C.inverseTransposeAut
  continuous_toFun := C.continuous_inverseTransposeFun
  continuous_invFun := C.continuous_inverseTransposeFun

theorem inverseTransposeContinuousAut_apply (g : C.G) :
    C.inverseTransposeContinuousAut g = C.inverseTransposeFun g :=
  rfl

/-- **Jacquet modules of the unramified principal series of the similitude group.** -/
theorem principalSeriesBorel_jacquetStatement (h2 : IsUnit (2 : S)) :
    C.principalSeriesBorel.JacquetStatement := by
  have := C.compactSpace_leftQuotient_B
  exact (C.principalSeriesMatrixModel h2).jacquetStatement_of_inverseTranspose
    C.isClosedEmbedding_toPi.isEmbedding C.mem_oppositeRadical_iff
    C.inverseTransposeContinuousAut (fun g w => congrFun (C.toPi_inverseTransposeFun g) w)
    (fun x _ u hu a b ha ha' hb hb' hab =>
      (C.exists_toPi_eq_of_factorization x u hu a b ha ha' hb hb' hab).imp fun _ hg => hg.1)
    (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
    (C.continuous_principalSeriesBorel_projection h2)

/-- **Jacquet modules of the unramified principal series of a standard Levi subgroup.** -/
theorem standardLeviPrincipalSeriesBorel_jacquetStatement (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) :
    (C.standardLeviPrincipalSeriesBorel P).JacquetStatement := by
  have := C.compactSpace_leftQuotient_standardLevi P
  have : SecondCountableTopology C.G := C.secondCountableTopology
  have : SecondCountableTopology (C.standardLevi P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let θ : C.standardLevi P ≃ₜ* C.standardLevi P :=
    Aubert.General.GroupTransport.subgroupEquiv C.inverseTransposeContinuousAut
      (C.mem_standardLevi_iff_inverseTransposeFun P)
  exact (C.standardLeviMatrixModel h2 P).jacquetStatement_of_inverseTranspose
    (C.isClosedEmbedding_toPi_comp_standardLevi P).isEmbedding
    (fun g => C.mem_oppositeRadical_iff g.val) θ
    (fun g w => congrFun (C.toPi_inverseTransposeFun g.val) w)
    (fun x _ u hu a b ha ha' hb hb' hab => by
      obtain ⟨g, hgL, hg⟩ := C.exists_toPi_eq_of_factorization_standardLevi P x.val u.val x.2
        hu u.2 a b ha ha' hb hb' hab
      exact ⟨⟨g, hgL⟩, hg⟩)
    (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P)
    (C.continuous_standardLeviPrincipalSeriesBorel_projection h2 P)

end SimilitudeModel

end Langlands.BaseChange.Unitary
