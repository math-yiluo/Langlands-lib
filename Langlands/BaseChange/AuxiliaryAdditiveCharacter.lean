import Langlands.BushnellKutzko.CorestrictionLatticeDual
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LocalField.Basic

/-!
# An additive character of conductor `ϖ O`

Every nonarchimedean local field `K` has an additive character `ψ : K → Circle` that is trivial
on the maximal ideal `ϖ O` of its ring of integers and nontrivial on `O`: compose a nontrivial
character of the finite residue field with the residue map on `O`, and extend to `K` by
divisibility of the circle group (`Plancherel.exists_circle_character_extension`).
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u

/-- A complex additive character of a finite additive group takes values of norm one, so it
defines a character with values in the circle. -/
def addCharToCircle {α : Type*} [AddCommGroup α] [Fintype α] (ψ : AddChar α ℂ) :
    AddChar α Circle where
  toFun x := ⟨ψ x, by simp [Submonoid.unitSphere]⟩
  map_zero_eq_one' := Subtype.ext (by simp)
  map_add_eq_mul' x y := Subtype.ext (by
    change ψ (x + y) = ψ x * ψ y
    exact AddChar.map_add_eq_mul ψ x y)

theorem coe_addCharToCircle {α : Type*} [AddCommGroup α] [Fintype α] (ψ : AddChar α ℂ) (x : α) :
    ((addCharToCircle ψ x : Circle) : ℂ) = ψ x :=
  rfl

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Existence of an additive character of conductor `ϖ O`.** -/
theorem exists_addChar_trivial_maximalIdeal :
    ∃ ψ : AddChar K Circle, (∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) ∧
      ∃ c : 𝒪[K], ψ c ≠ 1 := by
  classical
  have : Fintype 𝓀[K] := Fintype.ofFinite _
  obtain ⟨ψ₀, hψ₀⟩ := (AddChar.exists_apply_ne_zero (α := 𝓀[K]) (a := 1)).2 one_ne_zero
  set ψk := addCharToCircle ψ₀
  set θ : AddChar 𝒪[K] Circle :=
    ψk.compAddMonoidHom (IsLocalRing.residue 𝒪[K]).toAddMonoidHom
  let f : Multiplicative 𝒪[K] →* Multiplicative K :=
    (𝒪[K].subtype : 𝒪[K] →+* K).toAddMonoidHom.toMultiplicative
  have hf : Function.Injective f := fun x y h => Subtype.val_injective h
  obtain ⟨ψm, hψm⟩ := Plancherel.exists_circle_character_extension f hf θ.toMonoidHom
  set ψ : AddChar K Circle := AddChar.toMonoidHomEquiv.symm ψm
  have hψO : ∀ c : 𝒪[K], ψ c = θ c := by
    intro c
    have := DFunLike.congr_fun hψm (Multiplicative.ofAdd c)
    exact this
  refine ⟨ψ, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    change ψ (m : K) = 1
    rw [hψO]
    change ψk (IsLocalRing.residue 𝒪[K] m) = 1
    rw [(IsLocalRing.residue_eq_zero_iff m).2 hm, AddChar.map_zero_eq_one]
  · obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (1 : 𝓀[K])
    refine ⟨c, fun h => hψ₀ ?_⟩
    rw [hψO] at h
    change ψk (IsLocalRing.residue 𝒪[K] c) = 1 at h
    rw [hc] at h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simpa [ψk, coe_addCharToCircle] using this

end Langlands.BaseChange.ResidueRigidity
