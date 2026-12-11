import Langlands.Representation.RealReductive.RhoCoverProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Topology.Algebra.PontryaginDual

/-! # Characters separate the compact part of a ρ-cover -/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace Langlands.RealReductive

private theorem isSemisimple_of_inner_preserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : Module.End ℂ E)
    (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) : T.IsSemisimple := by
  rw [Module.End.isSemisimple_iff]
  intro S hS
  let r : Module.End ℂ S := T.restrict hS
  have hr : Function.Injective r := by
    intro x y heq
    apply Subtype.ext
    have he : T ((x : E) - (y : E)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val heq
    have h := hT ((x : E) - (y : E)) ((x : E) - (y : E))
    rw [he, inner_zero_left, eq_comm, inner_self_eq_zero] at h
    exact sub_eq_zero.mp h
  have hsurj := LinearMap.injective_iff_surjective.mp hr
  refine ⟨Sᗮ, ?_, S.isCompl_orthogonal⟩
  intro x hx
  apply (S.mem_orthogonal _).mpr
  intro y hy
  obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
  have hzy : T z = y := congrArg Subtype.val hz
  rw [← hzy, hT]
  exact (S.mem_orthogonal _).mp hx z z.property

private theorem continuous_characters_separate_of_faithful_unitary
    {K E : Type*} [CommGroup K] [TopologicalSpace K] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : K →* Module.End ℂ E) (hinj : Function.Injective ρ)
    (hc : ∀ x, Continuous (fun k => ρ k x))
    (hunit : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k : K) (hk : k ≠ 1) : ∃ η : PontryaginDual K, η k ≠ 1 := by
  have hsemi (t : K) : (ρ t).IsSemisimple := isSemisimple_of_inner_preserving _ (hunit t)
  have hcomm : Pairwise fun t s => Commute (ρ t) (ρ s) :=
    fun t s _ => (Commute.all t s).map ρ
  have hspan : ⨆ a : K → ℂ, ⨅ t, (ρ t).eigenspace (a t) = ⊤ := by
    simpa only [(hsemi _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        ρ hcomm (fun t => (hsemi t).iSup_maxGenEigenspace_eq_top_iff.mpr
          (hsemi t).iSup_eigenspace_eq_top)
  by_contra! hall
  have htop : (⊤ : Submodule ℂ E) ≤ (ρ k).eigenspace 1 := by
    rw [← hspan]
    refine iSup_le fun a x hx => Module.End.mem_eigenspace_iff.mpr ?_
    by_cases hz : x = 0
    · simp [hz]
    rw [Submodule.mem_iInf] at hx
    have he (t : K) : ρ t x = a t • x :=
      Module.End.mem_eigenspace_iff.mp (hx t)
    have hnorm (t : K) : ‖a t‖ = 1 := by
      have hIso : ‖ρ t x‖ = ‖x‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hunit, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hz)
      rw [one_mul, ← norm_smul, ← he, hIso]
    have hinner : ⟪x, x⟫_ℂ ≠ 0 := fun h => hz (inner_self_eq_zero.mp h)
    have ha (t : K) : a t = ⟪x, ρ t x⟫_ℂ / ⟪x, x⟫_ℂ := by
      rw [he, inner_smul_right, mul_div_cancel_right₀ _ hinner]
    have hone : a 1 = 1 := by
      apply smul_left_injective ℂ hz
      change a 1 • x = (1 : ℂ) • x
      rw [← he, map_one, Module.End.one_apply, one_smul]
    have hmul (t s : K) : a (t * s) = a t * a s := by
      apply smul_left_injective ℂ hz
      change a (t * s) • x = (a t * a s) • x
      rw [← he, map_mul, Module.End.mul_apply, he s, map_smul, he t, smul_smul, mul_comm]
    have ha_cont : Continuous a := by
      rw [funext ha]
      exact (continuous_const.inner (hc x)).div_const _
    let η : PontryaginDual K := show K →ₜ* Circle from
      { toFun := fun t => ⟨a t, mem_sphere_zero_iff_norm.mpr (hnorm t)⟩
        map_one' := Subtype.ext hone
        map_mul' := fun t s => Subtype.ext (hmul t s)
        continuous_toFun := ha_cont.subtype_mk _ }
    have hak : a k = 1 := congrArg (fun z : Circle => (z : ℂ)) (hall η)
    rw [he, hak]
  refine hk (hinj ?_)
  rw [map_one]
  ext x
  simpa only [one_smul, Module.End.one_apply] using
    Module.End.mem_eigenspace_iff.mp (htop (Submodule.mem_top : x ∈ ⊤))

namespace RealReductiveGroup

open Langlands.Analysis

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private theorem cartanCompactPart_characters_separate
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (t : R.cartanCompactPart 𝔥) (ht : t ≠ 1) :
    ∃ η : PontryaginDual (R.cartanCompactPart 𝔥), η t ≠ 1 := by
  let T := R.cartanCompactPart 𝔥
  let : CommGroup T :=
    { (inferInstance : Group T) with
      mul_comm := fun x y =>
        Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔥 x.2.1 y.2.1).eq }
  let ι := Fin (Module.finrank ℝ 𝔸)
  let E := EuclideanSpace ℂ ι
  let i : T →* G := R.zeroGroup.subtype.comp T.subtype
  let A : T →* Matrix ι ι ℝ := (Units.coeHom _).comp (R.matrixRealization.comp i)
  let B : T →* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix.toMonoidHom.comp A
  let equiv : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ E := Matrix.toLpLinAlgEquiv 2
  let ρ := equiv.toMonoidHom.comp B
  refine continuous_characters_separate_of_faithful_unitary ρ ?_ ?_ ?_ t ht
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply R.isClosedEmbedding_matrixRealization.injective
    apply Units.ext
    have h := equiv.injective hxy
    exact Matrix.ext fun a b => Complex.ofReal_injective (congrFun (congrFun h a) b)
  · intro x
    have hA : Continuous A := Units.continuous_val.comp
      (R.isClosedEmbedding_matrixRealization.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hB : Continuous B := by
      change Continuous (fun t => (A t).map Complex.ofReal)
      refine continuous_pi fun a => ?_
      have hrow : Continuous (fun t : T => A t a) := (continuous_apply a).comp hA
      refine continuous_pi fun b => ?_
      have hentry : Continuous (fun t : T => A t a b) := (continuous_apply b).comp hrow
      exact Complex.continuous_ofReal.comp hentry
    exact ((equiv.toLinearEquiv.toLinearMap.flip x).continuous_of_finiteDimensional).comp hB
  · intro s x y
    have hs : i s ∈ R.maximalCompact := s.2.2
    have hA : star (A s) * A s = 1 := by
      rw [← R.unitarySubgroup_matrixRealization] at hs
      exact Matrix.mem_unitaryGroup_iff'.mp
        ((Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup _ _).mp hs)
    have hstar : star (B s) = Complex.ofRealHom.mapMatrix (star (A s)) := by
      ext a b
      simp [B, Matrix.star_apply]
    have hB : star (B s) * B s = 1 := by
      rw [hstar]
      change Complex.ofRealHom.mapMatrix (star (A s)) * Complex.ofRealHom.mapMatrix (A s) = 1
      rw [← map_mul, hA, map_one]
    have he : (ρ s).adjoint * ρ s = 1 := by
      change (B s).toEuclideanLin.adjoint * equiv (B s) = 1
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change equiv (star (B s)) * equiv (B s) = 1
      rw [← map_mul, hB, map_one]
    calc
      ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, ((ρ s).adjoint * ρ s) y⟫_ℂ :=
        (LinearMap.adjoint_inner_right (ρ s) x (ρ s y)).symm
      _ = ⟪x, y⟫_ℂ := by rw [he, Module.End.one_apply]

/-- Circle-valued continuous characters separate the compact factor of the ρ-cover. -/
theorem rhoCoverCompactPart_characters_separate
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (x : R.rhoCoverCompactPart 𝔥 Φ) (hx : x ≠ 1) :
    ∃ η : PontryaginDual (R.rhoCoverCompactPart 𝔥 Φ), η x ≠ 1 := by
  let T := R.cartanCompactPart 𝔥
  let C := R.rhoCoverCompactPart 𝔥 Φ
  let p : C →ₜ* T :=
    { toFun := fun y => ⟨((y.val.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup), y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := by
        exact (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
  by_cases hp : p x = 1
  · let : CompactSpace C := compactSpace_rhoCoverCompactPart Φ
    let q : C →* ℂˣ :=
      (MonoidHom.snd _ _).comp ((R.rhoCover 𝔥 Φ).subtype.comp C.subtype)
    have hq : Continuous q :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    let η : PontryaginDual C := show C →ₜ* Circle from
      { toFun := fun y => ⟨(q y : ℂ),
          mem_sphere_zero_iff_norm.mpr (norm_char_eq_one_of_compact q hq y)⟩
        map_one' := Subtype.ext (congrArg (fun z : ℂˣ => (z : ℂ)) q.map_one)
        map_mul' := fun y z => Subtype.ext (congrArg (fun a : ℂˣ => (a : ℂ)) (q.map_mul y z))
        continuous_toFun := (Units.continuous_val.comp hq).subtype_mk _ }
    refine ⟨η, fun hη => hx ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun t : T => (t : R.zeroGroup)) hp)
    · exact Units.ext (congrArg (fun z : Circle => (z : ℂ)) hη)
  · obtain ⟨η, hη⟩ := cartanCompactPart_characters_separate hR h𝔥 (p x) hp
    exact ⟨(show T →ₜ* Circle from η).comp p, hη⟩

end RealReductiveGroup

end Langlands.RealReductive
