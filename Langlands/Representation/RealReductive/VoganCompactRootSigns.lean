import Langlands.Representation.RealReductive.VoganTwistedIntertwiner

/-! # The compact roots of a theta-stable parabolic -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped TensorProduct
open private RealReductiveGroup.complexDagger_involutive from
  Langlands.Representation.RealReductive.CartanRootMultiplicity
open private RealReductiveGroup.complexDagger_mem_kAlgebra from
  Langlands.Representation.RealReductive.CompactLieTraceCasimir
open private VoganThetaParabolic.grading_eigenspace from
  Langlands.Representation.RealReductive.VoganThetaLeviInnerType
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {C : VoganCartan R}

namespace RealReductiveSubgroup
variable {S : Subgroup G} (L : RealReductiveSubgroup R S)

theorem daggerLie_inclusion (X : L.group.lieAlgebra) :
    R.daggerLie (L.lieInclusion X) = L.lieInclusion (L.group.daggerLie X) := by
  apply Subtype.ext
  change R.dagger (X : A) = L.group.dagger (X : A)
  rw [L.dagger_eq]

theorem complexDagger_inclusion (X : L.group.complexLieAlgebra) :
    R.complexDagger (L.complexInclusion X) = L.complexInclusion (L.group.complexDagger X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z Y => rw [complexInclusion_tmul,R.complexDagger_tmul,L.group.complexDagger_tmul,
      complexInclusion_tmul,L.daggerLie_inclusion]
  | add _ _ ha hb => simp only [map_add,ha,hb]

theorem complexLieCartan_inclusion (X : L.group.complexLieAlgebra) :
    R.complexLieCartan (L.complexInclusion X) = L.complexInclusion (L.group.complexLieCartan X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
    rw [complexInclusion_tmul,R.complexLieCartan_tmul,L.group.complexLieCartan_tmul,
      complexInclusion_tmul,RealReductiveGroup.lieCartan,RealReductiveGroup.lieCartan,
      LinearMap.neg_apply,LinearMap.neg_apply,L.daggerLie_inclusion,map_neg]
  | add _ _ ha hb => simp only [map_add,ha,hb]

end RealReductiveSubgroup

namespace VoganCompactTransfer
open VoganThetaParabolic
variable (D : VoganCompactTransfer Q C)
local notation "U" => D.ambientCartan
local notation "j" => compactCartanEmbedding (U)

theorem dagger_closed (X : U) : ∃ Y : U, j Y = R.complexDagger (j X) := by
  obtain ⟨Z,rfl⟩ := D.identify.surjective X
  obtain ⟨T,ht,he⟩ := D.levi_isCartan
  let ha := Q.levi.group.compact_nilpotent_abelian T
  have h : Q.levi.group.compactComplexification T ha = D.leviCartan := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.map_injective_of_injective Q.levi.group.kAlgebra.toSubmodule.injective_subtype
    exact (Q.levi.group.compactComplexification_image T ha).symm.trans he
  obtain ⟨W,hw,hw'⟩ := Q.levi.group.compactComplexification_dagger T ha (X := Z) (h.symm ▸ Z.property)
  rw [h] at hw
  refine ⟨D.identify ⟨W,hw⟩,?_⟩
  change ((D.identify _ : R.kAlgebra) : R.complexLieAlgebra) = R.complexDagger
    ((D.identify Z : R.kAlgebra) : R.complexLieAlgebra)
  rw [D.identify_eq,D.identify_eq,Q.levi.complexDagger_inclusion,← hw']

theorem opposite_root {α : Module.Dual ℂ (U)} {Y : R.kAlgebra}
    (hy : Y ∈ cartanWeightSpace (U).toSubmodule α) (hn : Y ≠ 0) :
    ∃ Z ∈ cartanWeightSpace (U).toSubmodule (-α), Z ≠ 0 := by
  have hn' : (Y : R.complexLieAlgebra) ≠ 0 := fun h => hn (Subtype.ext h)
  let Z : R.kAlgebra := ⟨R.complexDagger Y,RealReductiveGroup.complexDagger_mem_kAlgebra R Y.property⟩
  refine ⟨Z,?_,fun h => hn' ((RealReductiveGroup.complexDagger_involutive R).injective
    ((congrArg Subtype.val h).trans (map_zero R.complexDagger).symm))⟩
  intro H
  obtain ⟨W,hw⟩ := D.dagger_closed H
  have he (X : U) : ⁅j X,(Y : R.complexLieAlgebra)⁆ = α X • (Y : R.complexLieAlgebra) :=
    congrArg Subtype.val (hy X)
  have hz : ⁅R.complexDagger Y,j H⁆ = (starRingEnd ℂ) (α W) • R.complexDagger Y := by
    have h := congrArg R.complexDagger (he W)
    rw [hw,R.complexDagger_lie,RealReductiveGroup.complexDagger_involutive,R.complexDagger_smul] at h
    exact h
  have h := R.complexTraceForm_lie_cyclic (Y : R.complexLieAlgebra) (R.complexDagger Y) (j H)
  rw [hz,map_smul,smul_eq_mul,R.complexTraceForm_comm,← R.complexTraceForm_lie_cyclic,
    he,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  rw [← mul_right_cancel₀ (R.complexTraceForm_complexDagger_ne_zero hn') h] at hz
  apply Subtype.ext
  change ⁅j H,R.complexDagger Y⁆ = -α H • R.complexDagger Y
  rw [← lie_skew,hz,neg_smul]

theorem grading_mem : R.compactTmul Complex.I Q.compactGrading.choose ∈ U := by
  let := D.ambient_isCartan
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := U),
    LieSubalgebra.mem_normalizer_iff]
  intro Y hY
  have hm : (Y : R.complexLieAlgebra) ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
    obtain ⟨X,hX⟩ := D.identify.surjective ⟨Y,hY⟩
    exact ⟨_,(D.identify_eq X).symm.trans (congrArg (j) hX)⟩
  rw [Q.grading_zero,LinearMap.mem_ker,LieAlgebra.ad_apply] at hm
  have he : ⁅R.compactTmul Complex.I Q.compactGrading.choose,Y⁆ = 0 := Subtype.ext hm
  rw [he]
  exact (U).zero_mem

/-- The compact grading element as a member of the transfer Cartan. -/
def grading : U := ⟨_,D.grading_mem⟩

theorem mem_nilradical_of_positive {α : Module.Dual ℂ (U)} {Y : R.kAlgebra}
    (hy : Y ∈ cartanWeightSpace (U).toSubmodule α) (hp : 0 < (α D.grading).re) :
    (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical := by
  let F := LieAlgebra.ad ℂ R.complexLieAlgebra Q.gradingElement
  have he : Q.ambientNilradical = ⨆ c : {c : ℝ // 0 < c}, F.eigenspace (c.val : ℂ) := by
    simpa only [ambientNilradical,VoganThetaParabolic.nilradical,F,VoganThetaParabolic.grading_eigenspace] using Q.compactGrading.choose_spec.2.2
  by_cases hn : Y = 0
  · subst Y
    exact Q.ambientNilradical.zero_mem
  have hs : D.grading ∈ selfAdjointCartanPart (U) :=
    (mem_selfAdjointCartanPart _ _).mpr Q.grading_selfAdjoint
  have hb : cartanWeightSpace (U).toSubmodule α ≠ ⊥ := fun h => hn (by
    rwa [h,Submodule.mem_bot] at hy)
  have hv : ((α D.grading).re : ℂ) = α D.grading :=
    Complex.ext rfl (compact_weight_real _ α hb hs).symm
  rw [he]
  apply Submodule.mem_iSup_of_mem (⟨_,hp⟩ : {c : ℝ // 0 < c})
  rw [Module.End.mem_eigenspace_iff]
  exact hv.symm ▸ (show F Y = α D.grading • (Y : R.complexLieAlgebra) from
    congrArg Subtype.val (hy D.grading))

theorem positive_roots (α : Module.Dual ℂ (U)) (ha : 0 < (α D.regular).re)
    (Y : R.kAlgebra) (hy : Y ∈ cartanWeightSpace (U).toSubmodule α) :
    (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical ∨ ∃ Z, Q.compactLieInclusion Z = Y := by
  by_cases hn : Y = 0
  · subst Y
    exact Or.inl Q.ambientNilradical.zero_mem
  rcases lt_trichotomy 0 (α D.grading).re with hp|hz|hm
  · exact Or.inl (D.mem_nilradical_of_positive hy hp)
  · right
    have hs : D.grading ∈ selfAdjointCartanPart (U) :=
      (mem_selfAdjointCartanPart _ _).mpr Q.grading_selfAdjoint
    have hb : cartanWeightSpace (U).toSubmodule α ≠ ⊥ := fun h => hn (by
      rwa [h,Submodule.mem_bot] at hy)
    have hv : α D.grading = 0 := Complex.ext hz.symm (compact_weight_real _ α hb hs)
    have hr : (Y : R.complexLieAlgebra) ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
      rw [Q.grading_zero,LinearMap.mem_ker]
      have he := hy D.grading
      rw [hv,zero_smul] at he
      exact congrArg Subtype.val he
    obtain ⟨X,hX⟩ := hr
    change Q.levi.complexInclusion X = _ at hX
    have hk : X ∈ Q.levi.group.kAlgebra := by
      rw [Q.levi.group.mem_kAlgebra_iff_complexLieCartan]
      apply Q.leviInclusion_injective
      rw [← Q.levi.complexLieCartan_inclusion,hX,R.mem_kAlgebra_iff_complexLieCartan.mp Y.property]
    exact ⟨⟨X,hk⟩,Subtype.ext hX⟩
  · obtain ⟨Z,hz,hnz⟩ := D.opposite_root hy hn
    have hp : 0 < ((-α) D.grading).re := by simpa using hm
    have hα : -α ≠ 0 := fun h => by simp [h] at hp
    have h := D.positiveOnNilradical _ hα _ hz hnz (D.mem_nilradical_of_positive hz hp)
    simp only [LinearMap.neg_apply,Complex.neg_re] at h
    linarith

theorem isTransfer_of_intertwiner
    {μ : VoganCompactType.{u,v,w} Q.levi.group} {τ : VoganCompactType.{u,v,w'} R}
    {f : μ.module.Space →ₗ[ℂ] τ.module.Space} (hf : Q.IsTwistedIntertwiner μ τ f) (hn : f ≠ 0)
    (hu : ∀ Y : R.kAlgebra, (Y : R.complexLieAlgebra) ∈ Q.ambientNilradical →
      ∀ x, τ.module.lieAction Y (f x) = 0) : D.IsTransfer μ τ :=
  D.isTransfer_of_positive_roots D.positive_roots hf hn hu

end VoganCompactTransfer
end Langlands.RealReductive
