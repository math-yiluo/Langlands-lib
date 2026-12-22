import Langlands.Endoscopy.Weighted.IntegralRepresentative

/-! # Transport of both Jordan factors along the regular stable class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField

universe o
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

attribute [local instance] sepTopology

namespace DiagramJordan

/-- The discrepancy of a rational change of representative belongs to the
centralizer of the full point. Regularity makes it commute with the unipotent factor. -/
theorem conjugate_fixed (Q : DiagramJordan D gamma)
    (hr : Z.RationalH gamma) (y : D.H.affinePoints 𝔸) (hy : Z.RationalH (MulAut.conj y gamma))
    (σ : Γ) : σ • MulAut.conj y Q.unipotent = MulAut.conj y Q.unipotent := by
  have h := hy σ
  rw [MulAut.conj_apply, smul_mul', smul_mul', smul_inv', hr σ, ← mul_assoc (σ • y),
    Subgroup.mem_center_iff.mp (Z.centerH σ), mul_assoc _ (σ • y) gamma,
    mul_assoc _ ((σ • y) * gamma)] at h
  have he : MulAut.conj (σ • y) gamma = MulAut.conj y gamma := mul_left_cancel h
  have hk : y⁻¹ * (σ • y) ∈ Subgroup.centralizer ({gamma} : Set _) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply,
      map_mul, MulAut.mul_apply, he, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      MulAut.one_apply]
  have hu : Q.unipotent ∈ Subgroup.centralizer ({gamma} : Set _) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    calc
      _ = Q.unipotent * (Q.unipotent * Q.ε) := congrArg (Q.unipotent * ·) Q.product
      _ = Q.unipotent * Q.ε * Q.unipotent := by rw [mul_assoc, Q.commute.eq]
      _ = _ := congrArg (· * Q.unipotent) Q.product.symm
  have hc : MulAut.conj (y⁻¹ * (σ • y)) Q.unipotent = Q.unipotent := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact Subgroup.le_centralizer_iff_isMulCommutative.mpr Q.centralizer hu _ hk
  have hf := congrArg (MulAut.conj y) hc
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left] at hf
  simpa only [MulAut.conj_apply, smul_mul', smul_inv', Q.rational] using hf

/-- Transport the decomposition without choosing a new Jordan decomposition. -/
def conjugate (Q : DiagramJordan D gamma) (T : RegularDiagramFibre O gamma)
    (hr : Z.RationalH gamma) (y : D.H.affinePoints 𝔸)
    (hy : Z.RationalH (MulAut.conj y gamma)) : DiagramJordan D (MulAut.conj y gamma) := by
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  let := LocalGalois.Separable.sepClosureNormedField F
  have : IsTopologicalGroup (D.H.affinePoints 𝔸) := D.H.affinePointsIsTopologicalGroup 𝔸
  have : T2Space (D.H.affinePoints 𝔸) := D.H.affinePointsT2Space 𝔸
  let f := MulAut.conj y
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨f Q.unipotent, f Q.ε, (congrArg f Q.product).trans (map_mul f _ _), Q.commute.map f,
    compactElement_image f.toMonoidHom hc Q.compact, (T.conjugate y).endoscopic,
    Q.conjugate_fixed hr y hy, ?_, ?_⟩
  · simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using (hc.tendsto 1).comp Q.top
  · obtain ⟨n, hn, hp, he⟩ := Q.torsion
    exact ⟨n, hn, hp, by rw [← map_pow, he, map_one]⟩

/-- Combine a rational change of representative with the final integral correction. -/
theorem combine (Q : DiagramJordan D gamma) (T : RegularDiagramFibre O gamma)
    (hr : Z.RationalH gamma) (y : D.H.affinePoints 𝔸) (hy : Z.RationalH (MulAut.conj y gamma))
    (V : IntegralRepresentative O (Q.conjugate T hr y hy))
    (hd : DiagramRemovalStatement.{0,o}) (he : DiagramExistenceStatement.{o})
    (hg : DiagramGeometricClassStatement.{0,o}) (hp : D.HasPinning)
    (hdir : HasFixedRegularDirection D.t D.α) : Nonempty (IntegralRepresentative O Q) := by
  have hr' : Z.RationalH (MulAut.conj (V.y * y) gamma) := by
    rw [map_mul, MulAut.mul_apply]
    exact V.rational
  have hunit : MulAut.conj (V.y * y) Q.ε ∈ unramifiedUnit D.N := by
    rw [map_mul, MulAut.mul_apply]
    have h := V.unit
    rw [V.second] at h
    exact h
  exact ⟨V.y * y, Q.conjugate T hr _ hr', rfl, rfl, hr', hunit,
    T.locus_conj _ hd he hg hp hdir hr hr'⟩

end DiagramJordan
end Langlands.Endoscopy.Weighted.Unramified
