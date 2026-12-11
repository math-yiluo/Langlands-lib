import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.CartanLeviRoots

/-! # The compact factor of the imaginary Cartan cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

open Classical

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))

local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)

/-- The compact factor of the imaginary-root cover is the ρ-cover of the compact Levi Cartan.
The lift preserves both the ambient group element and the second coordinate. -/
theorem exists_zeroLeviCartanRhoCover_equiv :
    ∃ e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI,
      ∀ x : P.zeroLevi.rhoCover 𝔟 Ψ,
        let xM : P.zeroLevi.cartanSubgroup 𝔟 × ℂˣ := x
        let xG : R.cartanSubgroup 𝔥 × ℂˣ := (e x : R.rhoCover 𝔥 ΦI)
        (((xM.1 : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((xG.1 : R.zeroGroup) : G) ∧
          xM.2 = xG.2 := by
  obtain ⟨e, he⟩ := P.exists_zeroLeviCartanGroup_equiv hLie h𝔥 hSplit
  let T := R.cartanCompactPart 𝔥
  let H := P.zeroLevi.cartanSubgroup 𝔟
  let L := P.zeroLevi.rhoCover 𝔟 Ψ
  let C := R.rhoCoverCompactPart 𝔥 ΦI
  let j : T →* R.cartanSubgroup 𝔥 := Subgroup.inclusion inf_le_left
  have hψ (b : H) :
      P.zeroLevi.rhoSquareCharacter 𝔟 Ψ b = R.rhoSquareCharacter 𝔥 ΦI (j (e b)) :=
    P.zeroLeviRhoSquareCharacter_eq hLie h𝔥 hSplit Φ b (j (e b)) (he b)
  let f : L →* C :=
    { toFun := fun x => ⟨⟨(j (e x.val.1), x.val.2), x.property.trans (hψ x.val.1)⟩,
        (e x.val.1).property⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change j (e 1) = 1
          rw [map_one, map_one]
        · rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change j (e (x.val.1 * y.val.1)) = j (e x.val.1) * j (e y.val.1)
          rw [map_mul, map_mul]
        · rfl }
  have hsurj : Function.Surjective f := by
    intro x
    let t : T := ⟨(x.val.val.1 : R.zeroGroup), x.property⟩
    let b := e.symm t
    have hb : e b = t := e.apply_symm_apply t
    let z := x.val.val.2
    have hx : (b, z) ∈ L := by
      change z ^ 2 = P.zeroLevi.rhoSquareCharacter 𝔟 Ψ b
      rw [hψ, hb]
      exact x.val.property
    exact ⟨⟨(b, z), hx⟩, Subtype.ext (Subtype.ext (Prod.ext (congrArg j hb) rfl))⟩
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  have hpair : Topology.IsEmbedding (fun x : H × ℂˣ => (j (e x.1), x.2)) :=
    (hj.comp e.toHomeomorph.isEmbedding).prodMap Topology.IsEmbedding.id
  have hC : Topology.IsEmbedding (fun x : C => x.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hf : Topology.IsEmbedding f := hC.of_comp_iff.mp (hpair.comp Topology.IsEmbedding.subtypeVal)
  refine ⟨ContinuousMulEquiv.mk' (hf.toHomeomorphOfSurjective hsurj) f.map_mul, ?_⟩
  intro x
  exact ⟨he x.val.1, rfl⟩

/-- On matching lifts of the compact Cartan, the zero Levi's Weyl denominator
is the imaginary Weyl denominator of the ambient Cartan. -/
theorem zeroLeviWeylDenominator_eq (x : P.zeroLevi.rhoCover 𝔟 Ψ) (y : R.rhoCover 𝔥 ΦI)
    (hBase : (((x.val.1 : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = (y.val.1 : G))
    (hLift : x.val.2 = y.val.2) :
    P.zeroLevi.weylDenominator 𝔟 Ψ x = R.weylDenominator 𝔥 ΦI y := by
  simp only [RealReductiveGroup.weylDenominator, hLift]
  exact congrArg ((y.val.2 : ℂ) * ·)
    (P.zeroLeviCartanRootCharacter_prod_eq hLie h𝔥 hSplit
      (fun z : ℂˣ => 1 - (z⁻¹ : ℂˣ).val) Φ x.val.1 y.val.1 hBase)

/-- A nonzero numerator coefficient on the compact Levi cover gives the
compact coefficient property on the original Cartan. -/
theorem hasCompactCartanCoefficient_of_coefficient (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    {Θ : P.zeroLevi.zeroGroup → ℂ} {η : R.rhoCover 𝔥 ΦI →* ℂˣ} {c : ℂ}
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI)
    (he : ∀ x : P.zeroLevi.rhoCover 𝔟 Ψ,
      let xM : P.zeroLevi.cartanSubgroup 𝔟 × ℂˣ := x
      let xG : R.cartanSubgroup 𝔥 × ℂˣ := (e x : R.rhoCover 𝔥 ΦI)
      (((xM.1 : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((xG.1 : R.zeroGroup) : G) ∧
        xM.2 = xG.2)
    (hc : c ≠ 0) (hcoeff : P.zeroLevi.IsRhoCoverCoefficient 𝔟 Ψ Θ
      (η.comp ((R.rhoCoverCompactPart 𝔥 ΦI).subtype.comp e.toMulEquiv.toMonoidHom)) c) :
    P.HasCompactCartanCoefficient 𝔥 ΦI Θ η := by
  refine ⟨𝔟, Ψ, e, c, (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit).isEllipticCartan,
    P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ, ?_, ?_, he, hc, hcoeff⟩
  · intro X
    exact ⟨P.zeroLeviCartanInclusion hLie h𝔥 hSplit X, by simp⟩
  · exact P.mem_zeroLeviPositiveSystem_iff_restrict hLie h𝔥 hSplit Φ

end Langlands.RealReductive.ParabolicPair
