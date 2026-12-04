import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Representation.Geometric.FlattenedLevi

/-! # Determinant-power presentations in nested block coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open Geometric (BlockRefinement flattenedLeviProductEquiv flattenedLeviEquiv
  flattenedLeviEquiv_embedding)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hexp : ∀ a : A, a ^ e = 1)

/-- In the ambient power presentation the two coordinates are the product
of the input coefficients times the comparison cochain, and the block
diagonal embedding of the input matrices. -/
theorem localAmbientPowerPresentation_val
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
    (σ : CentralTwoCocycle (GeneralLinear r F) A)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id A) (B.leviEmbedding F))
    (hB : 0 < B.length) (x : ∀ i, powerFactorPreimage B e κ H c i) :
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection x).val =
      ⟨(∏ i, (x i).val.left) * m.cochain (fun i => (x i).val.right),
        B.leviEmbedding F (fun i => (x i).val.right)⟩ := rfl

variable (S : BlockRefinement B)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (η : ∀ i (j : Fin (S i).length),
    CentralTwoCocycle (GeneralLinear ((S i).size j) F) A)
  (η₀ : ∀ j : Fin (B.flatten S).length,
    CentralTwoCocycle (GeneralLinear ((B.flatten S).size j) F) A)
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (η i) H c)
    (twistedBlockCocycle B κ H c i) (MonoidHom.id A) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle (B.flatten S) η₀ H c) σ
    (MonoidHom.id A) ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hFlat : 0 < (B.flatten S).length)

/-- The element in a coarse power factor assembled from the power factors
of its refinement. -/
def refinedPowerFactor (x : ∀ i j, powerFactorPreimage (S i) e (η i) H c j)
    (i : Fin B.length) : powerFactorPreimage B e κ H c i := by
  let q := (localAmbientPowerPresentation (S i) e (η i) H c
    (twistedBlockCocycle B κ H c i) (mᵢ i) hexp (hS i)).projection (x i)
  exact ⟨q.val, powerLeviPreimage_le_determinantPowerPreimage (S i) e _ q.property⟩

set_option maxHeartbeats 600000 in
/-- With the cochains equal to one, nested assembly and flat assembly agree
under reindexing of the coefficients and linear block coordinates. -/
theorem localAmbientPowerPresentation_refine
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (x : ∀ i j, powerFactorPreimage (S i) e (η i) H c j)
    (y : ∀ j, powerFactorPreimage (B.flatten S) e η₀ H c j)
    (hleft : ∀ q : (i : Fin B.length) × Fin (S i).length,
      (y (B.flattenBlockEquiv S q)).val.left = (x q.1 q.2).val.left)
    (hright : flattenedLeviProductEquiv F B S (fun j => (y j).val.right) =
      fun i j => (x i j).val.right) :
    ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
      (refinedPowerFactor B e H c hexp S κ η mᵢ hS x)).val =
      ((localAmbientPowerPresentation (B.flatten S) e η₀ H c σ m₀ hexp hFlat).projection y).val := by
  rw [localAmbientPowerPresentation_val, localAmbientPowerPresentation_val, hm, hm₀,
    mul_one, mul_one]
  have hcoord (i : Fin B.length) :
      (refinedPowerFactor B e H c hexp S κ η mᵢ hS x i).val =
        ⟨∏ j, (x i j).val.left, (S i).leviEmbedding F (fun j => (x i j).val.right)⟩ := by
    change ((localAmbientPowerPresentation (S i) e (η i) H c
      (twistedBlockCocycle B κ H c i) (mᵢ i) hexp (hS i)).projection (x i)).val = _
    rw [localAmbientPowerPresentation_val, hmᵢ, mul_one]
  apply NormalizedTwoCocycle.Extension.ext
  · simp only [hcoord]
    rw [← (B.flattenBlockEquiv S).prod_comp (fun j => (y j).val.left), Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => (hleft ⟨i, j⟩).symm
  · simp only [hcoord]
    rw [← flattenedLeviEquiv_embedding F B S (fun j => (y j).val.right)]
    change B.leviEmbedding F (fun i => (S i).leviEmbedding F (fun j => (x i j).val.right)) =
      B.leviEmbedding F (fun i => (S i).leviEmbedding F
        (flattenedLeviProductEquiv F B S (fun j => (y j).val.right) i))
    rw [hright]

end Langlands.KazhdanPatterson
