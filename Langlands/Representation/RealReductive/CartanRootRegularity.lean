import Langlands.Group.LieKolchin.CommonEigenvector
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanRegularLieAlgebra
import Langlands.Representation.RealReductive.CartanRootRegularityStatement

/-! # Root regularity and the adjoint kernel on a Cartan -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open LieAlgebra

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_cartan_of_lie_eq_zero (h𝔱 : R.IsCartanSubalgebra 𝔱) {Y : R.lieAlgebra}
    (hY : ∀ X : 𝔱, ⁅(X : R.lieAlgebra), Y⁆ = 0) : Y ∈ 𝔱 := by
  rw [← h𝔱.self_normalizing]
  apply (𝔱.mem_normalizer_iff Y).mpr
  intro X hX
  rw [← lie_skew, hY ⟨X, hX⟩, neg_zero]
  exact 𝔱.zero_mem

private theorem isCompl_cartan_traceOrthogonal (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    IsCompl 𝔱.toSubmodule (R.lieAlgebraTraceForm.orthogonal 𝔱.toSubmodule) := by
  let B := R.lieAlgebraTraceForm
  have hsym (X Y : R.lieAlgebra) : B X Y = B Y X := R.lieAlgebraTraceForm_symmetric X Y
  refine B.isCompl_orthogonal_of_restrict_nondegenerate (fun X Y h => (hsym Y X).trans h) ?_
  constructor
  · intro X hX
    exact Subtype.ext (R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 X.property
      fun Y hY => hX ⟨Y, hY⟩)
  · intro Y hY
    exact Subtype.ext (R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 Y.property
      fun X hX => (hsym Y X).trans (hY ⟨X, hX⟩))

/-- A Cartan element on which no root vanishes has adjoint kernel equal to the Cartan. -/
theorem ker_ad_eq_of_isRegularElement (h𝔱 : R.IsCartanSubalgebra 𝔱) {X : 𝔱}
    (hX : R.IsRegularElement 𝔱 X) :
    LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)) = 𝔱.toSubmodule := by
  classical
  let : IsLieAbelian 𝔱 := R.isLieAbelian_of_isCartanSubalgebra h𝔱
  have hcomm (U V : 𝔱) : ⁅(U : R.lieAlgebra), (V : R.lieAlgebra)⁆ = 0 :=
    congrArg (fun Z : 𝔱 => (Z : R.lieAlgebra)) (trivial_lie_zero 𝔱 𝔱 U V)
  let ι (U : 𝔱) : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (U : R.lieAlgebra)
  let L (U : 𝔱) := LieAlgebra.ad ℂ R.complexLieAlgebra (ι U)
  have hcommC (U V : 𝔱) : ⁅ι U, ι V⁆ = 0 := by
    simp [ι, LieAlgebra.ExtendScalars.bracket_tmul, hcomm U V]
  have hL (U V : 𝔱) : Commute (L U) (L V) := by
    apply LinearMap.ext
    intro Z
    change ⁅ι U, ⁅ι V, Z⁆⁆ = ⁅ι V, ⁅ι U, Z⁆⁆
    rw [leibniz_lie, hcommC, zero_lie, zero_add]
  let W : Submodule ℂ R.complexLieAlgebra :=
    LinearMap.ker (L X) ⊓ ⨅ U : 𝔱, LinearMap.ker (R.complexTraceForm (ι U))
  have hstable (V : 𝔱) : ∀ Z ∈ W, L V Z ∈ W := by
    intro Z hZ
    have hZX : Z ∈ LinearMap.ker (L X) := (Submodule.mem_inf.mp hZ).1
    refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
    · have h := LinearMap.congr_fun (hL X V).eq Z
      change L X (L V Z) = L V (L X Z) at h
      rw [h, LinearMap.mem_ker.mp hZX, map_zero]
    · simp only [Submodule.mem_iInf]
      intro U
      apply LinearMap.mem_ker.mpr
      change R.complexTraceForm (ι U) ⁅ι V, Z⁆ = 0
      rw [← neg_eq_zero, ← R.complexTraceForm_lie_left (V : R.lieAlgebra) (ι U) Z]
      change R.complexTraceForm ⁅ι V, ι U⁆ Z = 0
      rw [hcommC, map_zero, LinearMap.zero_apply]
  have hW : W = ⊥ := by
    by_contra hn
    let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
    obtain ⟨Z, hZ, hEig⟩ := Langlands.LieKolchin.exists_common_eigenvector
      (fun U : 𝔱 => (L U).restrict (hstable U)) (fun U V => LinearMap.ext fun Z =>
        Subtype.ext (LinearMap.congr_fun (hL U V).eq (Z : R.complexLieAlgebra)))
    have hZ0 : (Z : R.complexLieAlgebra) ≠ 0 := fun h => hZ (Subtype.ext h)
    choose a ha using hEig
    have ha' (U : 𝔱) : ⁅ι U, (Z : R.complexLieAlgebra)⁆ =
        a U • (Z : R.complexLieAlgebra) := congrArg Subtype.val (ha U)
    let α : 𝔱 →ₗ[ℝ] ℂ :=
      { toFun := a
        map_add' := fun U V => smul_left_injective ℂ hZ0 (by
          change a (U + V) • (Z : R.complexLieAlgebra) = (a U + a V) • (Z : R.complexLieAlgebra)
          rw [← ha', add_smul, ← ha', ← ha']
          change ⁅(1 : ℂ) ⊗ₜ[ℝ] ((U : R.lieAlgebra) + V), (Z : R.complexLieAlgebra)⁆ = _
          rw [TensorProduct.tmul_add, add_lie])
        map_smul' := fun c U => smul_left_injective ℂ hZ0 (by
          change a (c • U) • (Z : R.complexLieAlgebra) = (c • a U) • (Z : R.complexLieAlgebra)
          rw [smul_assoc, ← ha']
          change ⁅(1 : ℂ) ⊗ₜ[ℝ] (c • (U : R.lieAlgebra)), (Z : R.complexLieAlgebra)⁆ = _
          rw [← TensorProduct.smul_tmul c, Complex.real_smul, mul_one,
            TensorProduct.tmul_eq_smul_one_tmul]
          calc
            ⁅(c : ℂ) • ι U, (Z : R.complexLieAlgebra)⁆ =
                (c : ℂ) • ⁅ι U, (Z : R.complexLieAlgebra)⁆ :=
              smul_lie (R := ℂ) (c : ℂ) (ι U) (Z : R.complexLieAlgebra)
            _ = c • (a U • (Z : R.complexLieAlgebra)) := by
              rw [ha']
              exact algebraMap_smul ℂ c _) }
    have hαX : α X = 0 := smul_left_injective ℂ hZ0 (by
      change a X • (Z : R.complexLieAlgebra) = (0 : ℂ) • (Z : R.complexLieAlgebra)
      rw [zero_smul, ← ha']
      exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp Z.property).1)
    have hroot : (Z : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 α :=
      (R.mem_rootSpace 𝔱).mpr ha'
    have hα : α = 0 := by
      by_contra hne
      exact hX α ⟨hne, fun he => hZ0 ((Submodule.mem_bot ℂ).mp (he ▸ hroot))⟩ hαX
    obtain ⟨Y₁, Y₂, hY⟩ := R.exists_eq_one_tmul_add_I_tmul (Z : R.complexLieAlgebra)
    have hbracket (U : 𝔱) : ⁅ι U, (Z : R.complexLieAlgebra)⁆ = 0 := by
      have h := (R.mem_rootSpace 𝔱).mp hroot U
      rw [hα, LinearMap.zero_apply, zero_smul] at h
      exact h
    have hLie (U : 𝔱) :
        (1 : ℂ) ⊗ₜ[ℝ] ⁅(U : R.lieAlgebra), Y₁⁆ +
          Complex.I ⊗ₜ[ℝ] ⁅(U : R.lieAlgebra), Y₂⁆ = 0 := by
      have h := hbracket U
      rw [hY, lie_add (ι U), LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul] at h
      exact h
    have hY₁ : Y₁ ∈ 𝔱 := R.mem_cartan_of_lie_eq_zero h𝔱 fun U => by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) (hLie U)
    have hY₂ : Y₂ ∈ 𝔱 := R.mem_cartan_of_lie_eq_zero h𝔱 fun U => by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) (hLie U)
    have horth (U : 𝔱) : R.lieAlgebraTraceForm U Y₁ • (1 : ℂ) +
        R.lieAlgebraTraceForm U Y₂ • Complex.I = 0 := by
      have hZB : (Z : R.complexLieAlgebra) ∈
          ⨅ T : 𝔱, LinearMap.ker (R.complexTraceForm (ι T)) :=
        (Submodule.mem_inf.mp Z.property).2
      have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hZB U)
      simpa only [hY, ι, map_add, complexTraceForm_tmul, mul_one, one_mul] using h
    have h₁ : Y₁ = 0 := R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 hY₁ fun U hU => by
      rw [R.lieAlgebraTraceForm_symmetric Y₁ U]
      simpa [Complex.real_smul, Complex.mul_re] using congrArg Complex.re (horth ⟨U, hU⟩)
    have h₂ : Y₂ = 0 := R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 hY₂ fun U hU => by
      rw [R.lieAlgebraTraceForm_symmetric Y₂ U]
      simpa [Complex.real_smul, Complex.mul_im] using congrArg Complex.im (horth ⟨U, hU⟩)
    exact hZ0 (by simp [hY, h₁, h₂])
  apply le_antisymm
  · intro Y hY
    let B := R.lieAlgebraTraceForm
    have hy : Y ∈ 𝔱.toSubmodule ⊔ B.orthogonal 𝔱.toSubmodule := by
      rw [(R.isCompl_cartan_traceOrthogonal h𝔱).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hy
    have hv : ⁅(X : R.lieAlgebra), V⁆ = 0 := by
      have h : ⁅(X : R.lieAlgebra), U + V⁆ = 0 := LinearMap.mem_ker.mp hY
      rw [lie_add, show ⁅(X : R.lieAlgebra), U⁆ = 0 from hcomm X ⟨U, hU⟩, zero_add] at h
      exact h
    have hw : (1 : ℂ) ⊗ₜ[ℝ] V ∈ W := by
      refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
      · change ⁅ι X, (1 : ℂ) ⊗ₜ[ℝ] V⁆ = 0
        simp [ι, LieAlgebra.ExtendScalars.bracket_tmul, hv]
      · simp only [Submodule.mem_iInf]
        intro T
        apply LinearMap.mem_ker.mpr
        change R.complexTraceForm (ι T) ((1 : ℂ) ⊗ₜ[ℝ] V) = 0
        simpa [ι] using hV (T : R.lieAlgebra) T.property
    have hz : (1 : ℂ) ⊗ₜ[ℝ] V = 0 := (Submodule.mem_bot ℂ).mp (hW ▸ hw)
    have he : V = 0 := by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hz
    simpa [he] using hU
  · intro Y hY
    exact LinearMap.mem_ker.mpr (hcomm X ⟨Y, hY⟩)

/-- The Cartan and the range of the adjoint of a root-regular element are complementary. -/
theorem isCompl_cartan_range_ad_of_isRegularElement (h𝔱 : R.IsCartanSubalgebra 𝔱) {X : 𝔱}
    (hX : R.IsRegularElement 𝔱 X) :
    IsCompl 𝔱.toSubmodule (LinearMap.range (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra))) := by
  let J := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  have hk : LinearMap.ker J = 𝔱.toSubmodule := R.ker_ad_eq_of_isRegularElement h𝔱 hX
  have hle : LinearMap.range J ≤ R.lieAlgebraTraceForm.orthogonal 𝔱.toSubmodule := by
    rintro _ ⟨Y, rfl⟩ V hV
    have hv : ⁅(X : R.lieAlgebra), V⁆ = 0 := LinearMap.mem_ker.mp (hk.symm ▸ hV)
    change R.lieAlgebraTraceForm V ⁅(X : R.lieAlgebra), Y⁆ = 0
    rw [← neg_eq_zero, ← R.lieAlgebraTraceForm_lie_left]
    simp [hv]
  have hd : Disjoint (LinearMap.range J) (LinearMap.ker J) := by
    rw [hk]
    exact (R.isCompl_cartan_traceOrthogonal h𝔱).disjoint.symm.mono_left hle
  rw [← hk]
  exact ((Submodule.isCompl_iff_disjoint _ _ J.finrank_range_add_finrank_ker.ge).2 hd).symm

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

theorem cartanRootRegularity : CartanRootRegularityStatement R :=
  fun _ h𝔱 _ hX => R.ker_ad_eq_of_isRegularElement h𝔱 hX

end Langlands.RealReductive
