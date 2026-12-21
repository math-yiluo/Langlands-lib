import Langlands.Endoscopy.CoTempered.RetainedLevi
import Langlands.Endoscopy.CoTempered.TableSpectrum
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # Restoring the marked factor over a transposed tempered derivative -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.TableOcc
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
open scoped Classical
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K} (τ : TableOcc B)

/-- Keep the derivative's group, interchanging the two special linear factors. -/
def transpose : Key K :=
  ⟨τ.key.G, τ.key.field_eq, swapClass τ.key.ψ.val, by
    obtain ⟨ρ,e,h⟩ := τ.key.ψ.property
    exact ⟨swapRep ρ, congrArg swapClass e, τ.key.G.fits_swap ρ h⟩⟩

theorem transpose_co : τ.transpose.G.CoTempered τ.transpose.ψ :=
  ⟨τ.key.ψ, τ.tempered, rfl⟩

/-- The one-block construction with its split-plane alternative. The ambient
rank change and standard parameter are retained even at the exceptional endpoint. -/
structure Retained (p : B.Presentation x) (j : Fin p.t) (y : Key K) : Prop where
  restore : Restores B τ.transpose y (p.gl j)
  rank : RankChange x.G y.G
  choice : (τ.key.G = Index.splitEven 0 ∧ y.G = Index.splitEven 1 ∧
      B.C.lDim (p.gl j) = 1 ∧ B.C.arthurDim (p.gl j) = 1) ∨
    ∃ q : B.Presentation y, q.residual = τ.transpose ∧ q.t = 1 ∧ ∀ k, q.gl k = p.gl j

variable (p : B.Presentation x) (one : p.t = 1) (j : Fin p.t)
    (rnk : RankChange p.residual.G τ.key.G)

include one rnk in
theorem retained (H : Restores B τ.transpose y (p.gl j))
    (sign : ∀ b, B.C.goodType (B.P y).group b ↔ B.C.goodType (B.P τ.transpose).group b) :
    τ.Retained p j y := by
  refine ⟨H, H.change p one j rfl rnk, ?_⟩
  by_cases h : τ.key.G = Index.splitEven 0 ∧ B.C.dim (p.gl j) = 1
  · have e : y.G = Index.splitEven 1 := by
      rw [H.index, show τ.transpose.G = Index.splitEven 0 from h.1, h.2]
      rfl
    refine .inl ⟨h.1,e,?_⟩
    simpa [ECR.Catalog.dim] using h.2
  · exact .inr (H.presentation (p.selfDual j) sign (fun e d => h ⟨e,d⟩))

include one rnk in
/-- Construct the smaller presentation from the standard multiset range. -/
theorem retained_of_range (R : StandardRange B)
    (det : K = none → B.C.det (B.P τ.transpose).blocks = B.C.det (B.P p.residual).blocks) :
    ∃ y, τ.Retained p j y := by
  obtain ⟨y,H⟩ := Restores.of_range (z := τ.transpose) R p one j rnk det
  exact ⟨y,τ.retained p one j rnk H (R.sign _ _ H.residual)⟩

include one rnk in
/-- Adjoining a conjugate self-dual pair directly only needs the comparison
of good types at ranks of equal parity. -/
theorem retained_of_pair (C : CatalogConditions B)
    (pair : ∀ (z : Key K) (b : B.C.Block), B.C.dualConj b = b →
      ∃ y : Key K, y.G = enlarge z.G (B.C.dim b) ∧
        (B.P y).blocks = (B.P z).blocks + {b} + {b}) :
    ∃ y, τ.Retained p j y := by
  obtain ⟨y,e,m⟩ := pair τ.transpose (p.gl j) (p.selfDual j)
  have H : Restores B τ.transpose y (p.gl j) := ⟨e,m⟩
  obtain ⟨d,hd⟩ := H.residual.degree
  exact ⟨y,τ.retained p one j rnk H (C.good _ _ H.residual.same (by omega))⟩

end Langlands.Endoscopy.CoTempered.TableOcc
