import Langlands.Endoscopy.Weighted.UnramifiedOrbitModel

/-! # Descent modulo the integral points of a conjugated centralizer -/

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

open private point_comp from Langlands.Endoscopy.Weighted.UnramifiedOrbitModel

/-- Pull the units in the image of `t` back through conjugation by `k`. -/
def conjugatedUnits (t : T ⟶ G) (U : Subgroup (rationalPoints G)) (k : rationalPoints G) :
    Subgroup (rationalPoints G) :=
  (U ⊓ (rationalPoints.map t).range).comap (MulAut.conj k).toMonoidHom

private theorem retarget_conj (N : IntegralModel R K T) (U : Subgroup (rationalPoints G))
    (j : H ⟶ G) (t : T ⟶ G) (e : H ≅ T) (k : rationalPoints G)
    (he : e.hom ≫ t = j ≫ (G.innerIso k).hom)
    (hu : N.integralPoints = U.comap (rationalPoints.map t)) :
    (N.retarget e.symm).integralPoints = (U.comap (MulAut.conj k).toMonoidHom).comap
      (rationalPoints.map j) ∧
    (N.retarget e.symm).integralPoints.map (rationalPoints.map j) = conjugatedUnits t U k := by
  have hm (v : rationalPoints H) : rationalPoints.map t (rationalPoints.map e.hom v) =
      k * rationalPoints.map j v * k⁻¹ := by
    rw [← point_comp, he, point_comp, rationalPoints_map_innerIso]
    rfl
  have hi (v : rationalPoints T) : rationalPoints.map e.hom (rationalPoints.map e.inv v) = v := by
    rw [← point_comp, Iso.inv_hom_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have hi' (v : rationalPoints H) : rationalPoints.map e.inv (rationalPoints.map e.hom v) = v := by
    rw [← point_comp, Iso.hom_inv_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have h (v : rationalPoints H) : v ∈ (N.retarget e.symm).integralPoints ↔
      k * rationalPoints.map j v * k⁻¹ ∈ U := by
    rw [IntegralModel.retarget_integralPoints, Iso.symm_hom, hu, ← hm]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hi]
      exact ha
    · exact fun hv => ⟨_, hv, hi' v⟩
  refine ⟨Subgroup.ext h, ?_⟩
  ext x
  change x ∈ Subgroup.map _ _ ↔ k * x * k⁻¹ ∈ U ⊓ (rationalPoints.map t).range
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(h v).mp hv, _, hm v⟩
  · rintro ⟨hu', v, hv⟩
    have hx : rationalPoints.map j (rationalPoints.map e.inv v) = x := by
      apply (MulAut.conj k).injective
      change k * _ * k⁻¹ = k * x * k⁻¹
      rw [← hm, hi, hv]
    exact ⟨_, (h _).mpr (by rw [hx]; exact hu'), hx⟩

end Transport

open private conjugated_rep from Langlands.Endoscopy.Weighted.UnramifiedOrbitModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
local notation "L" => inertiaFixedField F
local notation "G₀" => baseChanged F (L) G
local notation "α" => rationalConjugate F (L) G
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

/-- A rational representative modulo the transported units requires only
Galois stability of these units. The diagonalizer `k` may be nonintegral. -/
theorem conjugated_coset_descent (x : Space G) (k : rationalPoints G₀)
    {T : GroupScheme (Spec (CommRingCat.of (L)))} (t : T ⟶ G₀)
    (ht : (Lie.elementCentralizer G₀ (k • extend (L) x).toMul).IsRepresentedBy t)
    (N : IntegralModel (fixedFieldIntegers F) (L) T) (hn : N.IsSmooth)
    (hc : N.HasConnectedFibres) (U : Subgroup (rationalPoints G₀))
    (hu : N.integralPoints = U.comap (rationalPoints.map t))
    (hs : ∀ σ : (L) ≃ₐ[F] (L), ∀ v : rationalPoints G₀,
      k * v * k⁻¹ ∈ U ⊓ (rationalPoints.map t).range → k * α σ v * k⁻¹ ∈ U) :
    HasRationalCosetRepresentatives F (L) G (conjugatedUnits t U k) := by
  obtain ⟨H, j, hj, hclosed⟩ := Lie.elementCentralizer_isClosedRepresentable G x.toMul
  let : IsAffineHom H.X.hom := hclosed.isAffineHom
  let : Mono j.hom.hom := hj.1
  let i := (GroupScheme.baseChange (baseMap F (L))).map j
  have hi : (Lie.elementCentralizer G₀ (extend (L) x).toMul).IsRepresentedBy i :=
    Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) x.toMul j hj
  have hr := conjugated_rep i _ hi k
  let e := hr.isoOfIsRepresentedBy ht
  obtain ⟨hcomap, himage⟩ := retarget_conj N U i t e k (hr.isoOfIsRepresentedBy_hom_comp ht) hu
  rw [← himage]
  apply unramifiedSubgroupCoset F G H j (N.retarget e.symm) hn hc
  intro σ v hv
  have hmem : rationalPoints.map i v ∈
      (N.retarget e.symm).integralPoints.map (rationalPoints.map i) := ⟨v, hv, rfl⟩
  rw [himage] at hmem
  rw [hcomap, Subgroup.mem_comap]
  rw [rationalPoints.map_apply, ← rationalConjugate_naturality F (L) j σ v]
  exact hs σ _ hmem

end Langlands.Endoscopy.Weighted.RationalLie
