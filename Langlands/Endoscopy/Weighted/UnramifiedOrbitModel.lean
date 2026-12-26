import Langlands.Endoscopy.Weighted.UnramifiedOrbitDescent
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # An integral model of the centralizer obtained by diagonalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

section Transport
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G H T : GroupScheme (Spec (CommRingCat.of K))}

private theorem point_comp (a : H ⟶ T) (b : T ⟶ G) (v : rationalPoints H) :
    rationalPoints.map (a ≫ b) v = rationalPoints.map b (rationalPoints.map a v) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem retarget_units (N : IntegralModel R K T) (U : Subgroup (rationalPoints G))
    (j : H ⟶ G) (t : T ⟶ G) (e : H ≅ T) (k : rationalPoints G) (hk : k ∈ U)
    (he : e.hom ≫ t = j ≫ (G.innerIso k).hom)
    (hu : N.integralPoints = U.comap (rationalPoints.map t)) :
    (N.retarget e.symm).integralPoints = U.comap (rationalPoints.map j) := by
  have h (v : rationalPoints H) : rationalPoints.map e.hom v ∈ N.integralPoints ↔
      rationalPoints.map j v ∈ U := by
    rw [hu, Subgroup.mem_comap, ← point_comp, he, point_comp, rationalPoints_map_innerIso]
    change k * rationalPoints.map j v * k⁻¹ ∈ U ↔ _
    rw [U.mul_mem_cancel_right (U.inv_mem hk), U.mul_mem_cancel_left hk]
  rw [IntegralModel.retarget_integralPoints]
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply (h _).mp
    rw [Iso.symm_hom, ← point_comp, Iso.inv_hom_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    exact ha
  · intro hv
    refine ⟨_, (h v).mpr hv, ?_⟩
    rw [Iso.symm_hom, ← point_comp, Iso.hom_inv_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

private theorem conjugated_rep [IsAffineHom G.X.hom] (j : H ⟶ G) (x : Space G)
    (hj : (Lie.elementCentralizer G x.toMul).IsRepresentedBy j) (k : rationalPoints G) :
    (Lie.elementCentralizer G (k • x).toMul).IsRepresentedBy (j ≫ (G.innerIso k).hom) := by
  refine ⟨(hj.comp_iso _).1, ?_⟩
  ext V w
  rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff, hj.2,
    LieKernel.mem_elementCentralizer_smul]
end Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)
local notation "L" => inertiaFixedField F
local notation "G₀" => baseChanged F (L) G
local notation "U" => M.baseChangeUnramified.integralPoints
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

/-- A smooth connected model over the maximal unramified integers of the rational
centralizer after extension, with units cut out by the ambient integral model. -/
structure UnramifiedCentralizerModel (x : Space G) where
  H : GroupScheme (Spec (CommRingCat.of F))
  affine : IsAffineHom H.X.hom
  j : H ⟶ G
  represents : (Lie.elementCentralizer G x.toMul).IsRepresentedBy j
  model : IntegralModel (fixedFieldIntegers F) (L) (baseChanged F (L) H)
  smooth : model.IsSmooth
  connected : model.HasConnectedFibres
  units : model.integralPoints = (U).comap (rationalPoints.map
    ((GroupScheme.baseChange (baseMap F (L))).map j))

/-- Integral conjugation to a vector with a known centralizer model transports
that model to the base change of the actual rational centralizer. -/
theorem unramifiedCentralizerModel_of_conjugate [LocallyOfFiniteType G.X.hom]
    {x : Space G} {z : Space G₀} {T : GroupScheme (Spec (CommRingCat.of (L)))}
    (t : T ⟶ G₀) (ht : (Lie.elementCentralizer G₀ z.toMul).IsRepresentedBy t)
    (N : IntegralModel (fixedFieldIntegers F) (L) T) (hn : N.IsSmooth)
    (hc : N.HasConnectedFibres) (hu : N.integralPoints = (U).comap (rationalPoints.map t))
    (k : rationalPoints G₀) (hk : k ∈ U) (hx : k • extend (L) x = z) :
    Nonempty (UnramifiedCentralizerModel M x) := by
  obtain ⟨H, j, hj, hclosed⟩ := Lie.elementCentralizer_isClosedRepresentable G x.toMul
  let : IsAffineHom H.X.hom := hclosed.isAffineHom
  let i := (GroupScheme.baseChange (baseMap F (L))).map j
  have hi : (Lie.elementCentralizer G₀ (extend (L) x).toMul).IsRepresentedBy i :=
    Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) x.toMul j hj
  have hr := conjugated_rep i _ hi k
  rw [hx] at hr
  let e := hr.isoOfIsRepresentedBy ht
  exact ⟨⟨H, inferInstance, j, hj, N.retarget e.symm, hn, hc,
    retarget_units N (U) i t e k hk (hr.isoOfIsRepresentedBy_hom_comp ht) hu⟩⟩

/-- Two integral diagonalizers with the same target give an integral rational
transporter whenever the target has a smooth connected centralizer model with
the indicated intersection of integral points. -/
theorem integral_transporter_of_common_target [LocallyOfFiniteType G.X.hom]
    {x y : Space G} {z : Space G₀} {T : GroupScheme (Spec (CommRingCat.of (L)))}
    (t : T ⟶ G₀) (ht : (Lie.elementCentralizer G₀ z.toMul).IsRepresentedBy t)
    (N : IntegralModel (fixedFieldIntegers F) (L) T) (hn : N.IsSmooth)
    (hc : N.HasConnectedFibres) (hu : N.integralPoints = (U).comap (rationalPoints.map t))
    (k l : rationalPoints G₀) (hk : k ∈ U) (hl : l ∈ U)
    (hx : k • extend (L) x = z) (hy : l • extend (L) y = z) :
    ∃ a ∈ M.integralPoints, a • x = y := by
  obtain ⟨D⟩ := unramifiedCentralizerModel_of_conjugate M t ht N hn hc hu k hk hx
  let : IsAffineHom D.H.X.hom := D.affine
  refine descend_integral_transporter M D.j D.represents D.model D.smooth D.connected D.units
    (l⁻¹ * k) ((U).mul_mem ((U).inv_mem hl) hk) ?_
  rw [mul_smul, hx, ← hy, inv_smul_smul]

end Langlands.Endoscopy.Weighted.RationalLie
