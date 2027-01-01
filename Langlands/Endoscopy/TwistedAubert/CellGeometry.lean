import Langlands.Endoscopy.TwistedGL.PinnedJacquetProof
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairOpenCellChart
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Langlands.Representation.Exponents.GeometricExcessBranchFromUpper

/-! # The signed reversal on the symmetric open cell -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CellMap
open GeneralLinear GenericIntertwining GenericIntertwining.BlockModels
open NormalizedIntertwining Geometric
universe u w

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
local notation "P" => B.parabolic F.Carrier
local notation "w₀" => long F B

/-- In the symmetric case a section translated by inverse signed reversal
has support on the product of the two opposite groups. -/
theorem open_product (hB : B.reverse = B) (g : GeneralLinear n F.Carrier)
    (hg : Induction.quotientMap P (g * w₀⁻¹) ∈ cosetOrbit P P (B.reverseMatrix F.Carrier)) :
    ∃ x ∈ P, ∃ u ∈ B.oppositeUnipotentSubgroup F.Carrier, g = x * u := by
  have h := Unnormalized.cosetOrbit_reverse_eq_rightTranslate F B F.canonicalTopologicalData
  have e : (inverseReversalMinimal B).val = B.reversePermutation := by
    have he := GeometricExcessBranch.reverse_reversePermutation B
    rw [hB] at he
    exact he.symm
  rw [e, hB, Unnormalized.targetRadical_revPerm] at h
  rw [BlockShape.reverseMatrix, h] at hg
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hg
  change Induction.quotientMap P ((1⁻¹ * (u : GeneralLinear n F.Carrier)) * w₀⁻¹) =
    Induction.quotientMap P (g * w₀⁻¹) at hu
  rw [inv_one, one_mul, Induction.quotientMap_eq_iff, mul_inv_rev, inv_inv, ← mul_assoc,
    inv_mul_cancel_right] at hu
  exact ⟨g * (u.val)⁻¹, hu, u, u.property, (inv_mul_cancel_right g u.val).symm⟩

theorem long_lower (x : GeneralLinear n F.Carrier) :
    x ∈ B.oppositeUnipotentSubgroup F.Carrier ↔
      w₀ * x * w₀⁻¹ ∈ B.reverse.unipotentSubgroup F.Carrier := by
  rw [mem_reverse]
  simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]

theorem long_levi (m : B.Levi F.Carrier) :
    w₀ * B.leviEmbedding F.Carrier m * w₀⁻¹ =
      B.reverse.leviEmbedding F.Carrier (fun i => m i.rev) :=
  weylRepresentative_conj_leviEmbedding (F := F) B Fin.revPerm m

variable {K : Type w} [Field K] [Algebra K F.Carrier]
  (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)

theorem fixed_long (hB : B.reverse = B) : glTwist c n hc w₀ = w₀ := by
  have e := TwistedGL.JacquetTransport.twist_long F c hc B
  rw [hB] at e
  exact e

private theorem stable {G : Type*} [Group G] (θ : G ≃* G) (H : Subgroup G)
    (h : H.map θ.toMonoidHom = H) (x : G) : x ∈ H ↔ θ x ∈ H := by
  constructor
  · intro hx
    exact h ▸ (show θ x ∈ H.map θ.toMonoidHom from ⟨x,hx,rfl⟩)
  · intro hx
    obtain ⟨y,hy,he⟩ := (show θ x ∈ H.map θ.toMonoidHom by rw [h]; exact hx)
    exact θ.injective he ▸ hy

theorem stable_upper (hB : B.reverse = B) (x : GeneralLinear n F.Carrier) :
    x ∈ P ↔ glTwist c n hc x ∈ P := by
  apply stable
  rw [TwistedGL.glTwist_map_parabolic, hB]

theorem stable_lower (hB : B.reverse = B) (x : GeneralLinear n F.Carrier) :
    x ∈ B.oppositeUnipotentSubgroup F.Carrier ↔ glTwist c n hc x ∈ B.oppositeUnipotentSubgroup F.Carrier := by
  rw [long_lower F B x, long_lower F B (glTwist c n hc x)]
  have h := TwistedGL.glTwist_map_unipotentSubgroup c hc B
  rw [hB] at h
  have hi := stable _ _ h (w₀ * x * w₀⁻¹)
  rw [map_mul, map_mul, map_inv, fixed_long F B c hc hB] at hi
  simpa only [hB] using hi

end Langlands.Endoscopy.TwistedAubert.CellMap
