import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixBruhat
import Langlands.Group.GL.LocalFieldUpperUnipotentCompactSubgroup

/-!
# Topological inputs for Borel data realized in products of general linear groups

For Borel data with a matrix model `e : G →* ∏_s GL_n(L_s)` that is a topological
embedding, the Levi projection `P → M` of the Borel is continuous: in the model it takes
the diagonal part of an upper triangular matrix. If `e` is a closed embedding and every
`L_s` is a nonarchimedean local field, the unipotent radical `U` is a limit of compact
subgroups, because its image lies in the product of the upper unipotent groups over the
fields `L_s`.
-/

noncomputable section

open Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

universe u v w

namespace BorelData

namespace MatrixModel

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {n : ℕ} {S : Type v}
  {L : S → Type w} [∀ s, Field (L s)] (X : B.MatrixModel n L)

/-- In the model, the Levi component of an element of the Borel is the diagonal part of
its matrices. -/
theorem toHom_projection_val (p : B.borel.P) (s : S) :
    (X.toHom (B.decomposition.projection p : G) s).val =
      Matrix.diagonal fun i => (X.toHom (p : G) s).val i i := by
  set t : G := (B.decomposition.projection p : G)
  have htM : t ∈ B.borel.M := (B.decomposition.projection p).property
  have hv : t⁻¹ * (p : G) ∈ B.borel.U := B.decomposition.projection_inv_mul_mem p
  have hdiag : Matrix.IsDiag (X.toHom t s).val := (X.mem_M_iff t).mp htM s
  have hup : X.toHom (t⁻¹ * (p : G)) s ∈ upperUnipotent n (L s) :=
    (X.mem_U_iff _).mp hv s (Set.mem_univ s)
  have hp : (p : G) = t * (t⁻¹ * (p : G)) := (mul_inv_cancel_left t _).symm
  have hentry (i : Fin n) : (X.toHom (p : G) s).val i i = (X.toHom t s).val i i := by
    rw [hp, map_mul, Pi.mul_apply, Units.val_mul]
    conv_lhs => rw [← hdiag.diagonal_diag]
    rw [Matrix.diagonal_mul]
    change Matrix.diag _ i * (X.toHom (t⁻¹ * (p : G)) s) i i = _
    rw [hup.2 i, mul_one]
    rfl
  rw [← hdiag.diagonal_diag]
  congr 1
  funext i
  exact (hentry i).symm

/-- The inverse of the Levi component is the diagonal part of the inverse matrices. -/
theorem toHom_projection_inv_val (p : B.borel.P) (s : S) :
    ((X.toHom (B.decomposition.projection p : G) s)⁻¹).val =
      Matrix.diagonal fun i => ((X.toHom (p : G) s)⁻¹).val i i := by
  have h := X.toHom_projection_val p⁻¹ s
  rw [map_inv] at h
  simpa only [Subgroup.coe_inv, map_inv, Pi.inv_apply] using h

variable [∀ s, TopologicalSpace (L s)]

/-- For a matrix model that is a topological embedding, the Levi projection of the Borel
is continuous. -/
theorem continuous_projection (hX : IsEmbedding X.toHom) :
    Continuous B.decomposition.projection := by
  have hc : Continuous fun p : B.borel.P => X.toHom (p : G) :=
    hX.continuous.comp continuous_subtype_val
  have hval : Continuous fun p : B.borel.P => (B.decomposition.projection p : G) := by
    rw [hX.continuous_iff]
    refine continuous_pi fun s => Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun p : B.borel.P =>
        (X.toHom (B.decomposition.projection p : G) s).val
      simp_rw [X.toHom_projection_val]
      refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      exact (Continuous.matrix_elem (Units.continuous_val.comp
        ((continuous_apply s).comp hc)) i i)
    · change Continuous fun p : B.borel.P =>
        ((X.toHom (B.decomposition.projection p : G) s)⁻¹).val
      simp_rw [X.toHom_projection_inv_val]
      refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      exact (Continuous.matrix_elem (Units.continuous_coe_inv.comp
        ((continuous_apply s).comp hc)) i i)
  exact hval.subtype_mk _

variable [∀ s, ValuativeRel (L s)] [∀ s, IsNonarchimedeanLocalField (L s)]

/-- The `s`-component of the model on the unipotent radical, valued in the upper
unipotent group over `L s`. -/
def unipotentComponent (s : S) : B.borel.U →* upperUnipotent n (L s) :=
  ((Pi.evalMonoidHom (fun s => GeneralLinear n (L s)) s).comp
    (X.toHom.comp B.borel.U.subtype)).codRestrict _ fun u =>
      (X.mem_U_iff u).mp u.property s (Set.mem_univ s)

/-- For a matrix model over nonarchimedean local fields that is a closed embedding, the
unipotent radical is a limit of compact subgroups. -/
theorem isLimitOfCompactSubgroups (hX : IsClosedEmbedding X.toHom) :
    Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U := by
  intro C hC
  have hf (s : S) : Continuous (X.unipotentComponent s) :=
    (((continuous_apply s).comp hX.continuous).comp continuous_subtype_val).subtype_mk _
  choose K hK hCK using fun s =>
    localField_upperUnipotent_isLimitOfCompactSubgroups (L s) n
      (X.unipotentComponent s '' C) (hC.image (hf s))
  let K' : Subgroup B.borel.U := ⨅ s, (K s).comap (X.unipotentComponent s)
  let T : Set (∀ s, GeneralLinear n (L s)) :=
    Set.pi Set.univ fun s => Subtype.val '' (K s : Set (upperUnipotent n (L s)))
  have hT : IsCompact T := isCompact_univ_pi fun s => (hK s).image continuous_subtype_val
  have hK' : (K' : Set B.borel.U) = Subtype.val ⁻¹' (X.toHom ⁻¹' T) := by
    ext u
    simp only [K', T, SetLike.mem_coe, Subgroup.mem_iInf, Subgroup.mem_comap, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_image]
    refine forall_congr' fun s => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨k, hk, he⟩
    have : X.unipotentComponent s u = k := Subtype.ext he.symm
    rw [this]
    exact hk
  refine ⟨K', ?_, fun c hc => ?_⟩
  · rw [hK']
    exact B.borel.closed_U.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hX.isCompact_preimage hT)
  · simp only [K', SetLike.mem_coe, Subgroup.mem_iInf, Subgroup.mem_comap]
    exact fun s => hCK s ⟨c, hc, rfl⟩

end MatrixModel

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
