import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLHarishChandra
import Langlands.Representation.KFiniteDual

/-! # Compact-finite functionals on a Hilbert GL block -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open scoped Matrix.Norms.Operator InnerProductSpace TensorProduct _root_.MonoidAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {F : Type} [RCLike F] {n : ℕ}

local notation "I" => matrixModel F n
local notation "K" => unitaryCompact F n
local notation "U" => Matrix.unitaryGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F

/-- The map from the function model to the Hilbert model, with the compact
and real Lie actions expressed on the underlying Hilbert space. -/
structure BlockEmbedding (π : HilbertRepresentation.{0,w} (GeneralLinear n F)) (b : Block F n) where
  toLinearMap : b.KFinite →ₗ[ℂ] π.Space
  injective : Function.Injective toLinearMap
  mem : ∀ v, toLinearMap v ∈ kFiniteSmoothVectors I π.action K
  mapK : ∀ (k : U) v, toLinearMap (b.gkRep k v) = π.action (Unitary.toUnits k) (toLinearMap v)
  mapLie : ∀ (X : M) v, toLinearMap (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) v) =
    lieDerivative I π.action X (toLinearMap v)

variable {π : HilbertRepresentation.{0,w} (GeneralLinear n F)} {b : Block F n}

theorem nonempty_blockEmbedding
    (he : IsInfinitesimallyEquivalent I π.action K b.space) : Nonempty (BlockEmbedding π b) := by
  obtain ⟨e, heK, heX⟩ := he
  let T := (kFiniteSmoothVectors I π.action K).subtype.comp e.symm.toLinearMap
  refine ⟨⟨T, Subtype.val_injective.comp e.symm.injective, fun v => (e.symm v).property, ?_, ?_⟩⟩
  · intro k v
    let k' : K := ⟨Unitary.toUnits k, k.property⟩
    obtain ⟨hk, h⟩ := heK k' (e.symm v)
    have h' : e ⟨π.action k'.val (e.symm v), hk⟩ = b.gkRep k v := by
      rw [e.apply_symm_apply] at h
      exact Subtype.ext h
    change (e.symm (b.gkRep k v)).val = _
    rw [← h', e.symm_apply_apply]
    rfl
  · intro X v
    obtain ⟨hx, h⟩ := heX X (e.symm v)
    have h' : e ⟨lieDerivative I π.action X (e.symm v), hx⟩ =
        b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) v := by
      rw [e.apply_symm_apply] at h
      exact Subtype.ext (h.trans (kFiniteLie_one_tmul_apply_coe _ b.smooth
        (fun k _ f hf => b.translate k f hf) b.derivative X v).symm)
    change (e.symm (b.gkLie _ v)).val = _
    rw [← h', e.symm_apply_apply]
    rfl

namespace BlockEmbedding

variable (T : BlockEmbedding π b)

/-- Conjugate-linear map induced by the Hilbert pairing. -/
def pairing : b.KFinite →ₗ⋆[ℂ] Module.Dual ℂ b.KFinite :=
  T.toLinearMap.dualMap.comp ((innerₛₗ ℂ).comp T.toLinearMap)

theorem pairing_apply (x y : b.KFinite) :
    T.pairing x y = ⟪T.toLinearMap x, T.toLinearMap y⟫_ℂ := rfl

theorem pairing_equivariant (hu : π.IsUnitary) (k : U) (v : b.KFinite) :
    T.pairing (b.gkRep k v) = b.gkRep.dual k (T.pairing v) := by
  refine LinearMap.ext fun w => ?_
  rw [KFiniteDual.dual_apply_apply, pairing_apply, pairing_apply,
    ← hu (Unitary.toUnits k) (T.toLinearMap v) (T.toLinearMap (b.gkRep k⁻¹ w)),
    ← T.mapK, ← T.mapK, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

theorem pairing_finite (hu : π.IsUnitary) (v : b.KFinite) :
    FiniteVectors.IsFiniteVector b.gkRep.dual (T.pairing v) := by
  have hv : FiniteVectors.IsFiniteVector b.gkRep v :=
    kFiniteRep_isFiniteVector b.space (fun k _ f hf => b.translate k f hf) v
  have : Module.Finite ℂ ((FiniteVectors.orbitSpan b.gkRep v).map T.pairing) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hv).map T.pairing)
  refine Submodule.finiteDimensional_of_le
    (show FiniteVectors.orbitSpan b.gkRep.dual (T.pairing v) ≤
      (FiniteVectors.orbitSpan b.gkRep v).map T.pairing from Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, T.pairing_equivariant hu k v⟩

/-- Every compact-finite functional on the admissible block is represented
by the inner product with a vector of that same block. -/
theorem exists_inner (hu : π.IsUnitary) (hb : IsAdmissibleGKModule b.gkRep)
    {ℓ : Module.Dual ℂ b.KFinite} (hℓ : FiniteVectors.IsFiniteVector b.gkRep.dual ℓ) :
    ∃ x : b.KFinite, ∀ v : b.KFinite, ⟪T.toLinearMap x, T.toLinearMap v⟫_ℂ = ℓ v := by
  have hf : ∀ v, FiniteVectors.IsFiniteVector b.gkRep v :=
    kFiniteRep_isFiniteVector b.space (fun k _ f hv => b.translate k f hv)
  have hc : ∀ (v : b.KFinite) (l : Module.Dual ℂ b.KFinite), Continuous fun k => l (b.gkRep k v) :=
    kFiniteRep_continuous b.space b.smooth (fun k _ f hv => b.translate k f hv)
  have : IsSemisimpleModule ℂ[U] b.gkRep.asModule := KFiniteDual.isSemisimpleModule hf hc
  have hblock := KFiniteDual.finiteDimensional_block hf hc hb
  let S : Subrepresentation b.gkRep.dual :=
    { toSubmodule := LinearMap.range T.pairing
      apply_mem_toSubmodule := by
        rintro k _ ⟨v, rfl⟩
        exact ⟨_, T.pairing_equivariant hu k v⟩ }
  have hfin : ∀ w ∈ S, FiniteVectors.IsFiniteVector b.gkRep.dual w := by
    rintro _ ⟨v, rfl⟩
    exact T.pairing_finite hu v
  have hsep : ∀ v, (∀ w ∈ S, w v = 0) → v = 0 := by
    intro v hv
    have h := hv _ ⟨v, rfl⟩
    rw [pairing_apply, inner_self_eq_zero] at h
    exact T.injective (h.trans (map_zero _).symm)
  obtain ⟨x, hx⟩ := KFiniteDual.mem_of_separating hblock S hfin hsep hℓ
  exact ⟨x, LinearMap.congr_fun hx⟩

/-- A finite functional on a compact module which vanishes on the kernel
of a quotient onto the block is represented on that quotient. -/
theorem exists_inner_of_quotient (hu : π.IsUnitary) (hb : IsAdmissibleGKModule b.gkRep)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ U V)
    (p : V →ₗ[ℂ] b.KFinite) (hp : ∀ k v, p (ρ k v) = b.gkRep k (p v))
    (hs : Function.Surjective p) {l : Module.Dual ℂ V}
    (hf : FiniteVectors.IsFiniteVector ρ.dual l) (hk : ∀ v ∈ LinearMap.ker p, l v = 0) :
    ∃ x : b.KFinite, ∀ v, ⟪T.toLinearMap x, T.toLinearMap (p v)⟫_ℂ = l v := by
  obtain ⟨σ, hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let ℓ := l.comp σ
  have he (v : V) : ℓ (p v) = l v := by
    have h := hk (σ (p v) - v) (by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hσ (p v))
    exact sub_eq_zero.mp ((map_sub l _ _).symm.trans h)
  let pull : b.gkRep.dual.IntertwiningMap ρ.dual :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ p.dualMap fun k μ => by
      refine LinearMap.ext fun v => ?_
      rw [KFiniteDual.dual_apply_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
        KFiniteDual.dual_apply_apply, hp]
  have hinj : Function.Injective pull := by
    intro μ ν e
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hs w
    exact LinearMap.congr_fun e v
  have hℓ : FiniteVectors.IsFiniteVector b.gkRep.dual ℓ := by
    apply (FiniteVectors.isFiniteVector_map_iff pull hinj ℓ).mp
    rwa [show pull ℓ = l from LinearMap.ext he]
  obtain ⟨x, hx⟩ := T.exists_inner hu hb hℓ
  exact ⟨x, fun v => (hx (p v)).trans (he v)⟩

end BlockEmbedding

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
