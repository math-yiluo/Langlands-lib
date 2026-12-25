import Langlands.Endoscopy.Tempered.SignedLeviWhittakerStatement
import Langlands.Endoscopy.Tempered.SignedWhittakerProof
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Endoscopy.Tempered.OuterPairingProof
import Langlands.Representation.Tensor.FiniteProperties

/-! # Whittaker normalization of the shifted signed Levi operator

The degree balance of a signed presentation gives the two strict degree
bounds. Residual ECR2 and the product identity give the scalar of the
extension. The signed permutation fixes the GL slices of an inducing
Whittaker functional, and the residual shift fixes its residual slices.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Whittaker
open scoped TensorProduct

universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K}

/-- A presentation with at least one self-dual block has a strictly smaller
residual group, and every block dimension is strictly below the degree. -/
private theorem signedDegrees (p : B.Presentation x) (ht : 0 < p.t) :
    p.residual.G.Smaller x.G ∧ ∀ j, B.C.dim (p.gl j) < x.G.degree := by
  let l := List.ofFn (fun j => B.C.dim (p.gl j))
  have hpos : 0 < l.sum := by
    apply List.sum_pos
    · intro n hn
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
      exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    · intro h
      exact ht.ne' (by simpa [l] using congrArg List.length h)
  have h := p.balance
  change x.G.degree = p.residual.G.degree + 2 * l.sum at h
  constructor
  · unfold Index.Smaller
    omega
  intro j
  have hj : B.C.dim (p.gl j) ≤ l.sum := List.le_sum_of_mem (List.mem_ofFn.mpr ⟨j,rfl⟩)
  omega

/-- In both branches of `SignedResidualGeneric`, the residual shift multiplied
by the pairing fixes every residual Whittaker functional. -/
private theorem signedResidualFix (t : x.G.Tempered x.ψ) (ha : (B.P x).sArthur = 0)
    (he : D.ECR2 x) {s : Packet.A (B.P x).I} {ε : (B.group x).X}
    {H : Subgroup (B.group x).X} {ξ : H →* ℂˣ} (hg : SignedResidualGeneric B x D s ε H ξ)
    (k : (B.packet x).Occ) (ℓ : functionals H ξ (packetRep B x k)) :
    ℓ.val.comp (B.sign x k s • packetRep B x k ε) = ℓ.val := by
  rcases hg with ⟨rfl, hs, hg⟩ | ⟨ho,hp,hs,hε,h2,hd,hg⟩
  · by_cases h : ℓ = 0
    · rw [h]
      exact LinearMap.zero_comp _
    rw [hg k ⟨ℓ,0,h⟩ s hs, one_smul, map_one]
    rfl
  exact outerPairing B x D s ε H ξ ho t hp ha hs hε h2 he hd hg k ℓ

set_option maxHeartbeats 2400000 in
/-- The shifted extension fixes every inducing Whittaker functional, with the
two strict degree bounds and the scalar `B.sign p.residual k z.s₀`. -/
theorem signedLeviWhittaker : SignedLeviWhittakerStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p U F ht t ha ecr lifts inv z ε prod N ψ H ξ hg L hdim hfix
    A χ hN hH k c hc
  obtain ⟨smaller, small⟩ := signedDegrees p ht
  have he := ecr p.residual rfl smaller t
  have hz := F.scalarAt_sign lifts inv he prod (c := c) (k := k) rfl hc
  refine ⟨smaller, small, hz, ?_⟩
  intro Ω
  let V := (B.group p.residual).model c.val
  let ρ := ((B.group p.residual).model c.val).representation
  let q := B.sign p.residual k z.s₀
  let left (y : V) := Ω.val.comp (TensorProduct.mk ℂ (R.linear.tensor p) V |>.flip y)
  have hleft (y : V) : (left y).comp (U.signed z.toWeyl).toLinearMap = left y := by
    apply signedWhittaker p.gl U.T L (fun j => hdim j (small j)) (fun j => hfix j (small j))
    intro a j n v
    obtain ⟨m, hm, hm'⟩ := hN j n
    let b := PiTensorProduct.tprod ℂ (Function.update a j v)
    have eq := Ω.property m (b ⊗ₜ[ℂ] y)
    rw [hm, hm'] at eq
    unfold GeneralLinear.inducing at eq
    rw [Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply,
      FiniteTensor.external_mulSingle, FiniteTensor.map_slot_tprod_update] at eq
    exact eq
  let right (b : R.linear.tensor p) := Ω.val.comp (TensorProduct.mk ℂ (R.linear.tensor p) V b)
  have hright (b : R.linear.tensor p) : right b ∈ functionals H ξ ρ := by
    intro n y
    obtain ⟨m, hm, hm'⟩ := hH n
    have eq := Ω.property m (b ⊗ₜ[ℂ] y)
    rw [hm, hm'] at eq
    unfold GeneralLinear.inducing at eq
    rw [Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply] at eq
    exact eq
  apply TensorProduct.ext'
  intro b y
  have eq : Ω.val ((U.signed z.toWeyl b) ⊗ₜ[ℂ] (ρ ε y)) = Ω.val (b ⊗ₜ[ℂ] (ρ ε y)) :=
    LinearMap.congr_fun (hleft (ρ ε y)) b
  have hr : Ω.val (b ⊗ₜ[ℂ] (q • ρ ε y)) = Ω.val (b ⊗ₜ[ℂ] y) :=
    LinearMap.congr_fun (signedResidualFix t ha he hg k ⟨right b, hright b⟩) y
  rw [TensorProduct.tmul_smul, map_smul] at hr
  unfold Transfers.Operators.shifted
  rw [show (R.extension p _ _ c).toLinearMap = _ from hz]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, GeneralLinear.inducing,
    GeneralLinear.Twists.levi, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply, LinearEquiv.refl_apply]
  change q • Ω.val (U.signed z.toWeyl b ⊗ₜ[ℂ] ρ ε y) = Ω.val (b ⊗ₜ[ℂ] y)
  rw [eq, hr]

end Langlands.Endoscopy.Tempered
