import Langlands.Endoscopy.Weighted.CompletedLieDescent
import Langlands.Endoscopy.Weighted.RestrictedFrobenius
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent

/-! # The integral lattice and fixed level over the completed unramified field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CompletedLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 150000

section Valued
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [ValuativeRel K] [ValuativeExtension F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)

private local instance : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation K) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation K (algebraMap F K x) ≤ ValuativeRel.valuation K (algebraMap F K y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

private local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

variable (K) in
theorem extend_lattice_iff (x : RationalLie.Space G) :
    RationalLie.extend K x ∈ RationalLie.lattice (M.baseChangeValued K) ↔
      x ∈ RationalLie.lattice M :=
  M.baseChangeMap_mem_lieLattice_iff ↥𝒪[K] K
    (fun z => (IntegralModel.integerRange_intersection (L := K) z).mp)
    ((GenericLie.equiv ↥𝒪[F] G).symm x)

variable (σ : K ≃ₐ[F] K) (hi : ∀ z, σ z ∈ Set.range (algebraMap ↥𝒪[K] K) ↔
    z ∈ Set.range (algebraMap ↥𝒪[K] K))

private theorem integer_iff (z : K) : z ∈ Set.range (algebraMap ↥𝒪[K] K) ↔ z ∈ 𝒪[K] := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · exact fun hz => ⟨⟨z, hz⟩, rfl⟩

/-- Restrict a coefficient automorphism preserving the valuation ring. -/
def integerAut : ↥𝒪[K] ≃ₐ[↥𝒪[F]] ↥𝒪[K] where
  toFun x := ⟨σ x, (integer_iff _).mp ((hi _).mpr ⟨x, rfl⟩)⟩
  invFun x := ⟨σ.symm x, (integer_iff _).mp ((hi _).mp ⟨x, (σ.apply_symm_apply x).symm⟩)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  commutes' x := Subtype.ext (σ.commutes x.val)

include hi in
private theorem onSpace_mem {x : RationalLie.Space (baseChanged F K G)}
    (hx : x ∈ RationalLie.lattice (M.baseChangeValued K)) :
    RationalLie.onSpace G σ x ∈ RationalLie.lattice (M.baseChangeValued K) := by
  change x ∈ RationalLie.lattice (M.baseChange ↥𝒪[K] K) at hx
  change RationalLie.onSpace G σ x ∈ RationalLie.lattice (M.baseChange ↥𝒪[K] K)
  obtain ⟨y, hy⟩ := hx
  refine ⟨M.coefficientConjugateLie ↥𝒪[K] K (integerAut σ hi) y, ?_⟩
  rw [M.lieMap_coefficientConjugateLie ↥𝒪[K] K (integerAut σ hi) σ rfl, hy,
    LinearEquiv.apply_symm_apply]
  rfl

include hi in
theorem onSpace_mem_iff (x : RationalLie.Space (baseChanged F K G)) :
    RationalLie.onSpace G σ x ∈ RationalLie.lattice (M.baseChangeValued K) ↔
      x ∈ RationalLie.lattice (M.baseChangeValued K) := by
  refine ⟨fun h => ?_, onSpace_mem M σ hi⟩
  have h' := onSpace_mem M σ.symm (fun z => by
    rw [← hi (σ.symm z), σ.apply_symm_apply]) h
  unfold RationalLie.onSpace at h'
  rw [← Lie.baseChangeGaloisEquiv_mul, show σ.symm * σ = 1 from inv_mul_cancel σ,
    Lie.baseChangeGaloisEquiv_one] at h'
  exact h'

include hi in
omit [IsAffineHom G.X.hom] in
theorem conjugate_integral_iff (g : rationalPoints (baseChanged F K G)) :
    rationalConjugate F K G σ g ∈ (M.baseChangeValued K).integralPoints ↔
      g ∈ (M.baseChangeValued K).integralPoints :=
  M.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[K] K σ hi g
end Valued

private theorem fixed_eq_map {G H : Type u} [Group G] [Group H]
    (S : LangSubgroup H) (U : Subgroup G) (e : G →* H)
    (hi : ∀ a, e a ∈ S.integral ↔ a ∈ U)
    (hf : ∀ x, S.frob x = x ↔ x ∈ e.range) : S.fixed = U.map e := by
  apply Subgroup.ext
  intro g
  change g ∈ S.integral ∧ S.frob g = g ↔ _
  rw [hf]
  constructor
  · rintro ⟨hg, a, rfl⟩
    exact ⟨a, (hi a).mp hg, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hi a).mpr ha, a, rfl⟩

section Completed
open BaseChange.Unitary ValuativeRel
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F G) [Smooth M.group.X.hom]
  [ConnectedSpace (integralSpecialFibre F M.group).X.left] (Fr : Gal(SeparableClosure F/F))
  (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
    Galois.FiniteField.geometricFrobenius 𝓀[F])
local notation "L" => CompletedField F
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))

theorem completed_integral_iff (g : rationalPoints (baseChanged F L G)) :
    (LangSubgroup.completed M Fr hFr).frob g ∈ (LangSubgroup.completed M Fr hFr).integral ↔
      g ∈ (LangSubgroup.completed M Fr hFr).integral :=
  conjugate_integral_iff M τ (completedFieldAut_integer F _) g

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

theorem fixed_level : (LangSubgroup.completed M Fr hFr).fixed =
    M.integralPoints.map (rationalExtend F L G) :=
  fixed_eq_map (LangSubgroup.completed M Fr hFr) M.integralPoints (rationalExtend F L G)
    (M.mem_integralPoints_rationalExtend_iff_valued L) (group_fixed_iff Fr hFr G)

end Completed
end Langlands.Endoscopy.Weighted.CompletedLie
