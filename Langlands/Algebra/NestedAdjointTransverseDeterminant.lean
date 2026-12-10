import Langlands.Algebra.AdjointCentralizerTransverseAction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection

/-! # Transverse determinants for nested centralizers -/

open Function LieAlgebra Module Submodule

noncomputable section

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {s : L}

local notation "P" => LinearMap.range (ad K L s)
local notation "Z" => adjointCentralizer (K := K) s

variable (t : adjointCentralizer (K := K) s)

local notation "Q" => LinearMap.range (ad K Z t)
local notation "At" => LinearMap.range (ad K L (t : L))
local notation "Zt" => adjointCentralizer (K := K) t

/-- The centralizer of `t` inside the centralizer of `s` maps into the
centralizer of `t` inside the ambient Lie algebra. -/
def nestedAdjointCentralizerInclusion : Zt →ₗ[K] adjointCentralizer (K := K) (t : L) :=
  ((Z).toSubmodule.subtype.comp (Zt).toSubmodule.subtype).codRestrict
    (adjointCentralizer (K := K) (t : L)).toSubmodule
    (fun x ↦ congrArg ((↑) : Z → L) (mem_adjointCentralizer_iff t (x : Z) |>.mp x.2))

omit [FiniteDimensional K L] in
@[simp]
theorem coe_nestedAdjointCentralizerInclusion (x : Zt) :
    (nestedAdjointCentralizerInclusion t x : L) = ((x : Z) : L) :=
  rfl

/-- If the adjoint action of `t` is onto the transverse range of `s`,
its ambient range is the direct sum of that range and its range in the
centralizer of `s`. -/
def nestedAdjointRangeEquiv (hs : (ad K L s).IsSemisimple)
    (ht : Surjective (adjointCentralizerTransverseAction s t)) : (P × Q) ≃ₗ[K] At := by
  let e := prodEquivOfIsCompl P (Z).toSubmodule (isCompl_adjointCentralizer_range hs).symm
  let k := LinearMap.prodMap (LinearMap.id : P →ₗ[K] P) (Q).subtype
  let f := e.toLinearMap.comp k
  have hf (w : P × Q) : f w ∈ At := by
    obtain ⟨p, hp⟩ := ht w.1
    obtain ⟨q, hq⟩ := w.2.2
    refine ⟨(p : L) + (q : L), ?_⟩
    change ad K L (t : L) ((p : L) + (q : L)) = (w.1 : L) + ((w.2 : Z) : L)
    rw [map_add]
    exact congrArg₂ (· + ·) (congrArg ((↑) : P → L) hp) (congrArg ((↑) : Z → L) hq)
  refine LinearEquiv.ofBijective (f.codRestrict At hf) ⟨?_, ?_⟩
  · intro w z h
    have he := e.injective (congrArg ((↑) : At → L) h)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (Subtype.ext h₂)
  · rintro ⟨_, ⟨v, rfl⟩⟩
    obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
    refine ⟨(adjointCentralizerTransverseAction s t p, (ad K Z t).rangeRestrict q), ?_⟩
    apply Subtype.ext
    change ad K L (t : L) (p : L) + ad K L (t : L) (q : L) =
      ad K L (t : L) ((p : L) + (q : L))
    rw [map_add]

@[simp]
theorem coe_nestedAdjointRangeEquiv_apply (hs : (ad K L s).IsSemisimple)
    (ht : Surjective (adjointCentralizerTransverseAction s t)) (w : P × Q) :
    (nestedAdjointRangeEquiv t hs ht w : L) = (w.1 : L) + ((w.2 : Z) : L) :=
  rfl

/-- On the nested centralizer, the ambient transverse determinant at `t`
is the product of the transverse determinants at `s` and at `t` inside its
centralizer. -/
theorem det_adjointCentralizerTransverseAction_nested (hs : (ad K L s).IsSemisimple)
    (ht : Surjective (adjointCentralizerTransverseAction s t)) (x : Zt) :
    LinearMap.det (adjointCentralizerTransverseAction (t : L) (nestedAdjointCentralizerInclusion t x)) =
      LinearMap.det (adjointCentralizerTransverseAction s (x : Z)) *
        LinearMap.det (adjointCentralizerTransverseAction t x) := by
  let e := nestedAdjointRangeEquiv t hs ht
  let F := adjointCentralizerTransverseAction (t : L) (nestedAdjointCentralizerInclusion t x)
  let G := LinearMap.prodMap (adjointCentralizerTransverseAction s (x : Z))
    (adjointCentralizerTransverseAction t x)
  have h (w : P × Q) : F (e w) = e (G w) := by
    apply Subtype.ext
    change ⁅((x : Z) : L), (e w : L)⁆ = (e (G w) : L)
    rw [coe_nestedAdjointRangeEquiv_apply, coe_nestedAdjointRangeEquiv_apply, lie_add]
    rfl
  have h' : F = e.toLinearMap ∘ₗ G ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro w
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using h (e.symm w)
  change LinearMap.det F = _
  rw [h', LinearMap.det_conj]
  exact LinearMap.det_prodMap _ _

end Langlands.Algebra
