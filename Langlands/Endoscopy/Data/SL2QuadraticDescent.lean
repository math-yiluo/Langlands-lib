import Langlands.Endoscopy.Data.SL2TopologicalDual

/-! # Quadratic SL₂ data and a common Galois splitting field -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality Parameter Weil.Local.SepClosed
open scoped _root_.CategoryTheory.MonObj Classical

universe u v w

variable {F E K : Type u} {L : Type v} [Field F] [Field E] [Field L] [Field K]
  [Algebra F E] [Algebra F L] [Algebra F K] {W : Type w} [Group W] [TopologicalSpace W]
  (τ : E →ₐ[F] L) (i : L →ₐ[F] K) (q : W →ₜ* (L ≃ₐ[F] L)) (ρ : W →ₜ* (K ≃ₐ[F] K))
  (hi : ∀ (w : W) (x : L), i (q w x) = ρ w (i x))

include hi in
/-- An equivariant field inclusion preserves the fixing subgroup in the Weil group. -/
theorem weilStabilizer_comp : weilStabilizer τ q = weilStabilizer (i.comp τ) ρ := by
  ext w
  rw [mem_weilStabilizer, mem_weilStabilizer]
  constructor
  · intro hw
    refine AlgHom.ext fun x => ?_
    change ρ w (i (τ x)) = i (τ x)
    rw [← hi]
    exact congrArg i (DFunLike.congr_fun hw x)
  · intro hw
    refine AlgHom.ext fun x => i.injective ?_
    change i (q w (τ x)) = i (τ x)
    rw [hi]
    exact DFunLike.congr_fun hw x

variable (h₂ : Module.finrank F E = 2) (υ : E →ₐ[F] K)

include hi h₂ in
/-- Membership can be tested at any embedding of the quadratic extension upstairs. -/
theorem mem_weilStabilizer_tower (w : W) :
    w ∈ weilStabilizer τ q ↔ (ρ w).toAlgHom.comp υ = υ := by
  rw [weilStabilizer_comp τ i q ρ hi, weilStabilizer_independent (i.comp τ) ρ h₂ υ,
    mem_weilStabilizer]

variable [FiniteDimensional F E] [IsGalois F L] [IsTopologicalGroup W] (hq : DenseRange q)

include hi in
/-- The two endoscopic data over the same Weil group agree, including the subgroup in
`GL₃(ℂ) × W`. This applies both to finite enlargements and to a separable closure. -/
theorem quadraticDatum_tower [IsGalois F K] (hρ : DenseRange ρ) :
    quadraticDatum τ q hq h₂ = quadraticDatum υ ρ hρ h₂ := by
  unfold quadraticDatum
  congr 1
  exact (weilStabilizer_comp τ i q ρ hi).trans (weilStabilizer_independent _ ρ h₂ υ)

attribute [local instance] evaluationTopology dualWeilTopology

variable [CharZero F] [IsSepClosure F K]

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "Xdual" => (Multiplicative Y →* ℂˣ)
local notation "act" => latticeDualAction (torusAction F K T) (ContinuousMonoidHom.toMonoidHom ρ)
local notation "WE" => weilStabilizer τ q
local notation "idx" => Eq.trans (weilStabilizer_index τ q hq) h₂
local notation "fix" => mem_weilStabilizer_tower τ i q ρ hi h₂ υ

include hi in
omit [IsTopologicalGroup W] in
/-- The relative Weyl action on the absolute dual torus can be read off downstairs. -/
theorem dualEmbedding_action_tower (w : W) (z : Xdual) :
    dualEmbedding F E K h₂ υ (act w z) =
      weylHom WE idx w * dualEmbedding F E K h₂ υ z * (weylHom WE idx w)⁻¹ :=
  dualEmbedding_action F E K h₂ υ WE idx ρ.toMonoidHom (fix) w z

/-- Kaletha's exchange representative, with the absolute cocharacter lattice in the
source and the quadratic datum computed over the smaller field in the target. -/
def quadraticTowerLHomeo : Xdual ⋊[act] W ≃ₜ* (quadraticDatum τ q hq h₂).group :=
  kalethaLHomeo F E K h₂ υ WE idx ρ.toMonoidHom (fix) (weilStabilizer_isOpen τ q)

theorem quadraticTowerLHomeo_apply (x : Xdual ⋊[act] W) :
    (quadraticTowerLHomeo τ i q ρ hi h₂ υ hq x).val =
      (dualEmbedding F E K h₂ υ x.left * (if x.right ∈ WE then 1 else kalethaSwap), x.right) :=
  kalethaLEquiv_apply F E K h₂ υ WE idx ρ.toMonoidHom (fix) (weilStabilizer_isOpen τ q) x

theorem quadraticTowerLHomeo_quadraticKappa :
    (quadraticTowerLHomeo τ i q ρ hi h₂ υ hq
      (SemidirectProduct.inl (quadraticKappa F E K h₂ υ).val)).val =
        ((quadraticDatum τ q hq h₂).s, (1 : W)) :=
  kalethaLEquiv_quadraticKappa F E K h₂ υ WE idx ρ.toMonoidHom (fix) (weilStabilizer_isOpen τ q)

end Langlands.Endoscopy.Data.SL2EllipticTorus
