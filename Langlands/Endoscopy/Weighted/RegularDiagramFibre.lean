import Langlands.Endoscopy.Weighted.DiagramSupport
import Langlands.Endoscopy.Weighted.DiagramExistence

/-! # A single test of regularity in the reference tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme

universe o m e a b d

section Transport
variable {G : Type*} [Group G] {S : Type*} [Group S] [IsMulCommutative S]

private theorem commute_of_range {K : Subgroup G} {f : S →* G} (h : K ≤ f.range) :
    IsMulCommutative K := by
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  intro x hx y hy
  obtain ⟨s, rfl⟩ := h hx
  obtain ⟨t, rfl⟩ := h hy
  change f t * f s = f s * f t
  rw [← map_mul, ← map_mul, mul_comm' t s]

private theorem transport_comm {K L : Subgroup G} (φ : G ≃* G)
    (h : ∀ g ∈ L, φ g ∈ K) (hc : IsMulCommutative K) : IsMulCommutative L := by
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  intro x hx y hy
  apply φ.injective
  rw [map_mul, map_mul]
  exact Subgroup.le_centralizer_iff_isMulCommutative.mpr hc (h x hx) _ (h y hy)

private theorem transport_twisted {X : Type*} {B : TwistedSpace G X} {δ δ' : X}
    (he : B.IsConjugate ⊤ δ δ') (hc : IsMulCommutative (B.centralizer δ)) :
    IsMulCommutative (B.centralizer δ') := by
  obtain ⟨g, -, rfl⟩ := he
  refine transport_comm (MulAut.conj g) ?_ hc
  intro x hx
  change B.conj x (B.conj g δ) = B.conj g δ at hx
  change B.conj (g * x * g⁻¹) δ = δ
  rw [B.conj_mul, B.conj_mul, hx, ← B.conj_mul, mul_inv_cancel]
  exact (B.centralizer δ).one_mem

private theorem transport_ordinary (h : G ≃* G) (x : G)
    (hc : IsMulCommutative (Subgroup.centralizer ({x} : Set G))) :
    IsMulCommutative (Subgroup.centralizer ({h x} : Set G)) := by
  refine transport_comm h.symm ?_ hc
  intro g hg
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply h.injective
  rw [map_mul, map_mul, h.apply_symm_apply]
  exact Subgroup.mem_centralizer_singleton_iff.mp hg

end Transport

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Full centralizers at one lift of the target in the reference tori.
The lift need not be rational. -/
structure RegularDiagramFibre (O : DiagramOrigin Z B) (gamma : D.H.affinePoints 𝔸) where
  a : affinePoints D.T.toGrp 𝔸
  h : D.H.affinePoints 𝔸
  target : gamma = MulAut.conj h (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ a))
  left : B.centralizer (B.left (affinePointsTarget D.T.toGrp D.t 𝔸 a) O.δ) ≤
    (affinePointsTarget D.T.toGrp D.t 𝔸).range
  right : Subgroup.centralizer
      ({affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ a)} : Set _) ≤
    (affinePointsTarget D.U.toGrp D.u 𝔸).range

namespace RegularDiagramFibre
variable {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  (T : RegularDiagramFibre O gamma)

include T in
theorem endoscopic : IsMulCommutative (Subgroup.centralizer ({gamma} : Set _)) := by
  rw [T.target]
  exact transport_ordinary _ _ (commute_of_range T.right)

include T in
theorem twisted (hg : DiagramGeometricClassStatement.{0,o}) {δ : X}
    (h : O.GeometricPair gamma δ) : IsMulCommutative (B.centralizer δ) := by
  let x := B.left (affinePointsTarget D.T.toGrp D.t 𝔸 T.a) O.δ
  have hx : O.GeometricPair gamma x := ⟨T.a, 1, T.h, (show B.conj 1 x = x from
    (B.centralizer x).one_mem).symm, T.target⟩
  exact transport_twisted (((hg O gamma T.endoscopic).1 x hx δ).mp h)
    (commute_of_range T.left)

include T in
theorem joins (he : DiagramExistenceStatement.{o}) (hg : DiagramGeometricClassStatement.{0,o})
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α) (hγ : Z.RationalH gamma)
    {δ : X} (hδ : Z.Rational ((B.chart O.δ).symm δ)) (h : O.GeometricPair gamma δ) :
    δ ∈ O.diagramLocus gamma :=
  ((he hp hd O gamma hγ T.endoscopic).1 δ hδ (T.twisted hg h)).mp h

end RegularDiagramFibre

variable {J : Type m} [Group J] [TopologicalSpace J]
  {P : InducedRegular.{a,b,d,0,e,0} F} {R : CompactOrigin P.R J}

/-- Recover frames on the designated pairs from geometric matching. Only
targets occurring in these pairs require a torus test. -/
def GeometricLevi.diagram (C : GeometricLevi (D := D) (Z := Z) (B := B) P R O)
    (he : DiagramExistenceStatement.{o}) (hg : DiagramGeometricClassStatement.{0,o})
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (test : ∀ y, (∃ k x, P.L.U.diagram k y x) → Nonempty (RegularDiagramFibre O (C.target y))) :
    DiagramLevi (D := D) (Z := Z) (B := B) P R O where
  coordinates := C.coordinates
  target := C.target
  source_rational := C.source_rational
  target_rational := C.target_rational
  frame k x y h := (test y ⟨k, x, h⟩).elim fun T =>
    T.joins he hg hp hd (C.target_rational y) (C.source_rational x) (C.pair k x y h)

end Langlands.Endoscopy.Weighted.Unramified
