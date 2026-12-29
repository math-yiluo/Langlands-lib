import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLTransport
import Langlands.Representation.Archimedean.RealStandardComplexTwist
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard

/-! # Imaginary determinant twists of real Hilbert GL parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean
open RealComplexTwist RealLinkedJacquetStages
open scoped Matrix.Norms.Operator Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ} {π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ)} {ds es : List RealBlock}

local notation "I" => matrixModel ℝ n
local notation "K" => unitaryCompact ℝ n
local notation "U" => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- Transport a real Hilbert parameter along a change whose action on the
standard modules is given by an explicit compact-finite equivalence. -/
theorem IsRealHilbertParameter.change (h : IsRealHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (D : BlockChange ℝ n)
    (hr : realRank es = n) (ho : Langlands.Archimedean.IsRealLanglandsOrdered es)
    (hp : ∀ d, RealBlock.induced d ∈ es → 0 < d.weight)
    (e : kFiniteFunctions (realStandardModule n ds) K ≃ₗ[ℂ]
      kFiniteFunctions (realStandardModule n es) K)
    (hK : ∀ (k : U) v, realStandardRep n es k (e v) =
      e (realStandardRep n ds (D.onK k) v))
    (hX : ∀ (X : M) v, realStandardLie n es ((1 : ℂ) ⊗ₜ[ℝ] X) (e v) =
      e (realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I D.α 1 X)) v) +
        Archimedean.rightDerivative I X D.χ 1 • e v) :
    IsRealHilbertParameter (D.change π) es := by
  obtain ⟨b, _, hb, _, _, _, A, hA, ha⟩ := h
  obtain ⟨b', hb', he'⟩ := exists_irreducibleAdmissibleBlock (glReal n)
    (glReal_maximalCompact n) rfl (D.change π) (D.unitary π hu) (D.irreducible π hi)
  obtain ⟨m, hm, hmK, hmX⟩ := D.exists_map π (b := b) (b' := b') hb he'
  let B := m.comp (A.comp e.symm.toLinearMap)
  have hB (v) : B (e v) = m (A v) := by simp [B]
  refine ⟨b', hb', he', hr, ho, hp, B, ?_, ?_, ?_⟩
  · intro h0
    apply hA
    apply LinearMap.ext
    intro v
    apply hm
    rw [← hB, h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · intro k f
    obtain ⟨hf, eq⟩ := (isRealStandardIntertwiner_id n es).1 k f
    refine ⟨hf, ?_⟩
    rw [show (⟨_, hf⟩ : kFiniteFunctions (realStandardModule n es) K) = _ from eq]
    obtain ⟨v, rfl⟩ := e.surjective f
    rw [LinearMap.id_apply, hK, hB, hB, ha.map_realStandardRep, hmK]
  · intro X f
    obtain ⟨hf, eq⟩ := (isRealStandardIntertwiner_id n es).2 X f
    refine ⟨hf, ?_⟩
    rw [show (⟨_, hf⟩ : kFiniteFunctions (realStandardModule n es) K) = _ from eq]
    obtain ⟨v, rfl⟩ := e.surjective f
    rw [LinearMap.id_apply, hX, map_add, map_smul, hB, hB, ha.map_realStandardLie, hmX]

/-- The imaginary determinant character on the real group, with identity substitution. -/
def realTwist (n : ℕ) (s : ℂ) (hs : s.re = 0) : BlockChange ℝ n where
  α := MonoidHom.id _
  surj := Function.surjective_id
  smooth := contMDiff_id
  compact := fun h => h
  χ := ⟨⟨detPow n s, detPow_of_mem_unitaryCompact s (unitaryCompact ℝ n).one_mem⟩, detPow_mul s⟩
  smoothχ := contMDiff_detPow s
  norm := by
    intro g
    change ‖detPow n s g‖ = 1
    rw [detPow, Complex.norm_cpow_eq_rpow_re_of_pos (abs_det_pos g), hs, Real.rpow_zero]
  trivial := fun hk => detPow_of_mem_unitaryCompact s hk

theorem IsBoundedReal.twist (h : IsBoundedReal ds) (s : ℂ) (hs : s.re = 0) :
    IsBoundedReal (ds.map (realBlockComplexTwist s)) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  rw [LeviTensor.realBlockExponent_complexTwist, h e he, hs, zero_add]

/-- Multiplying the action by `|det|^s` adds `s` to every exponent without
changing parity or discrete-series weight. -/
theorem IsRealHilbertParameter.twist (h : IsRealHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (s : ℂ) (hs : s.re = 0) :
    IsRealHilbertParameter ((realTwist n s hs).change π) (ds.map (realBlockComplexTwist s)) := by
  obtain ⟨_, _, _, hr, ho, hp, _⟩ := id h
  refine h.change hu hi _ ((realRank_map_realBlockComplexTwist s ds).trans hr) ?_ ?_
    (RealComplexTwist.twistEquiv s ds hr) ?_ ?_
  · rw [Langlands.Archimedean.IsRealLanglandsOrdered, List.pairwise_map]
    exact ho.imp fun {x y} hxy => by simpa only [LeviTensor.realBlockExponent_complexTwist, hs, add_zero] using hxy
  · intro d hd
    obtain ⟨x, hx, hxd⟩ := List.mem_map.mp hd
    cases x with
    | character => contradiction
    | induced x =>
      cases RealBlock.induced.inj hxd
      exact (characterOfParams_weight x.weight (x.exponent + s)).symm ▸ hp x hx
  · intro k v
    apply Subtype.ext
    funext g
    change detPow n s (g * Unitary.toUnits k) *
        (v : GeneralLinear n ℝ → ℂ) (g * Unitary.toUnits k) =
      detPow n s g * (v : GeneralLinear n ℝ → ℂ) (g * Unitary.toUnits k)
    rw [detPow_mul, detPow_of_mem_unitaryCompact s (k := Unitary.toUnits k) k.property, mul_one]
  · intro X v
    have hd : mfderiv I I (realTwist n s hs).α 1 X = X := by
      change mfderiv I I (@id (GeneralLinear n ℝ)) 1 X = X
      rw [mfderiv_id]
      rfl
    rw [hd]
    exact twistEquiv_lie s ds hr X v

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
