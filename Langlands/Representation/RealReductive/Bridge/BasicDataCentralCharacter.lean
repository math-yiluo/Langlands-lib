import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # Central characters of basic inducing data

The representation `δ` of basic data `(P, δ, ν)` is irreducible and unitary
(`ParabolicPair.IsBasicData.isIrreducible`, `ParabolicPair.IsBasicData.isUnitary`). By Schur's
lemma for unitary representations the centre of `M = ⁰M_P` acts on `δ` by a character. -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable {P : ParabolicPair R}

/-- **Central character of basic data.** The centre of `M` acts on the representation `δ` of
basic data `(P, δ, ν)` by a character, by Schur's lemma for irreducible unitary
representations. -/
theorem IsBasicData.exists_centralCharacter {δ : HilbertRepresentation P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (h : P.IsBasicData δ ν) :
    ∃ ωδ : Subgroup.center P.zeroLeviSubgroup →* ℂˣ,
      ∀ (m : Subgroup.center P.zeroLeviSubgroup) (x : δ.Space),
        δ.action m.val x = (ωδ m : ℂ) • x := by
  have hirr := h.isIrreducible
  have hunit := h.isUnitary
  have : Nontrivial δ.Space := hirr.1
  have hscalar : ∀ m : Subgroup.center P.zeroLeviSubgroup,
      ∃ c : ℂ, δ.action m.val = c • ContinuousLinearMap.id ℂ δ.Space := fun m =>
    exists_eq_scalar_of_unitary_commute δ.action hunit hirr _ fun g => by
      show δ.action m.val * δ.action g = δ.action g * δ.action m.val
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp m.property g]
  choose c hc using hscalar
  have huniq : ∀ a b : ℂ, a • ContinuousLinearMap.id ℂ δ.Space =
      b • ContinuousLinearMap.id ℂ δ.Space → a = b := by
    intro a b hab
    obtain ⟨x, hx⟩ := exists_ne (0 : δ.Space)
    have hx' := congrArg (fun T : δ.Space →L[ℂ] δ.Space => T x) hab
    simp only [smul_apply, ContinuousLinearMap.id_apply] at hx'
    exact smul_left_injective ℂ hx hx'
  let f : Subgroup.center P.zeroLeviSubgroup →* ℂ :=
    { toFun := c
      map_one' := huniq _ _ <| (hc 1).symm.trans <| by
        ext x
        simp
      map_mul' := fun m m' => huniq _ _ <| (hc (m * m')).symm.trans <| by
        ext x
        rw [Subgroup.coe_mul, map_mul, hc m, hc m']
        simp [smul_smul, mul_comm] }
  refine ⟨f.toHomUnits, fun m x => ?_⟩
  rw [MonoidHom.coe_toHomUnits, hc m]
  rfl

end ParabolicPair

end Langlands.RealReductive
