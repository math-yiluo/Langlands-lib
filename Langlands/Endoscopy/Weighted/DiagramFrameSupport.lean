import Langlands.Endoscopy.Weighted.DiagramFrameFactor
import Langlands.Endoscopy.Weighted.DiagramMatchingRowProof
import Langlands.Endoscopy.Weighted.HyperspecialClassSupportProof

/-! # Hyperspecial support at a compact match in any rational frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open LeviRealization HyperspecialClassSupport
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] diagramTopology DiagramFrame.Logarithm.affineG

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {Q : DiagramFrame D}

namespace DiagramFrame.Logarithm
variable (L : Q.Logarithm I) (M : DiagramLeviModel C) (x : P.L.X)

/-- The torsion point in the original rational Levi. -/
def leviResidual : P.L.X := P.L.P.left (M.f L.factor)⁻¹ x

theorem geometric_leviResidual :
    C.coordinates.geometric (L.leviResidual M x) =
      L.residual B (C.coordinates.geometric x) := by
  rw [leviResidual, C.coordinates.left, map_inv, M.geometric]
  rfl

variable (hb : WaldspurgerGroupBound F D.G) (pos : AmbientUnitPosition P R.i R.x)
  (h : Q.Joins O gamma (C.coordinates.geometric x))

include hb pos h in
/-- The torus factorization realizes the ambient twisted Jordan decomposition. -/
theorem ambient_jordan :
    IsTwistedJordan (residueChar F) P.R.space R.x (P.L.incl x)
      (P.L.incl (L.leviResidual M x)) (M.f L.factor).val := by
  constructor
  · rw [← C.coordinates.incl, leviResidual, ← P.L.P.mul_left, mul_inv_cancel, P.L.P.one_left]
  · rw [← incl_right C, ← C.coordinates.incl]
    apply congrArg P.L.incl
    apply geometric_injective M
    rw [C.coordinates.right, C.coordinates.left, L.geometric_leviResidual, M.geometric,
      B.right_eq_left_ad, (B.mem_centralizer_iff_ad_eq _ _).mp (L.commute h)]
  · apply ambient_torsion hb M ⟨pos⟩
    rw [L.geometric_leviResidual]
    obtain ⟨n, hn, -, he⟩ := L.torsion h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩
  · have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
    have ht := ((localExponential F D.G D.redG hb).1 _ L.exponential_factor.1).2 _
      L.exponential_factor.2
    exact DiagramMatchingRow.isTopUnipotent_map (P.M.subtype.comp M.f.toMonoidHom)
      (continuous_subtype_val.comp M.continuous) ht

variable [IsTopologicalGroup H] [T2Space H]

include hb pos h in
/-- The support implication of §5.4 (1) in the rational matching frame. -/
theorem support (hit : ∃ g, P.R.space.conj g (P.L.incl x) ∈ P.R.coset) :
    ∃ a : P.M, P.L.incl (P.L.P.conj a (L.leviResidual M x)) ∈ P.R.coset := by
  have hη : P.L.incl (L.leviResidual M x) ∈ twistedCoset P.R.space P.M P.R.point := by
    obtain ⟨u, hu⟩ := exists_left_origin M (L.leviResidual M x)
    refine ⟨(M.f u).val, (M.f u).property, ?_⟩
    rw [← M.ambient]
    exact (C.coordinates.incl (M.f u) M.origin).symm.trans (congrArg P.L.incl hu)
  have hJ := L.ambient_jordan M x hb pos h
  have power := power_of_exists P.R pos.realization pos.power
  obtain ⟨m, hm, k, hk, he⟩ := leviUnitClassStatement_holds P.R.space P.R.measure.K pos.U P.M
    P.R.point (right_point_subset P.R) pos.stableU pos.stableM pos.normalizes pos.iwasawa
    pos.projection _ _ hη
    (conj_mem_coset_of_jordan P.R (residueChar_prime F) pos.realization power hJ) hit
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [P.L.conj]
  exact ⟨k, hk.1, he⟩

include hb pos h in
/-- Different frames of the same match give the same prime-to-`p`
point and the same rational logarithm in the Levi. -/
theorem independent {Q' : DiagramFrame D} (L' : Q'.Logarithm I)
    (h' : Q'.Joins O gamma (C.coordinates.geometric x)) :
    L.leviResidual M x = L'.leviResidual M x ∧ L.vector = L'.vector := by
  have hJ := L.ambient_jordan M x hb pos h
  have hJ' := L'.ambient_jordan M x hb pos h'
  obtain ⟨he, hu⟩ := ((twistedJordan _ (residueChar_prime F) P.R.space R.i R.x pos.realization).2
    _ _ _ hJ).1 _ _ hJ'
  have hu' : L.factor = L'.factor := M.f.injective (Subtype.ext hu)
  have hE := localExponential F D.G D.redG hb
  have hx := L.exponential_factor
  rw [hu'] at hx
  have ht := (hE.1 _ hx.1).2 _ hx.2
  exact ⟨P.L.injective he, (hE.2 _ ht).unique hx L'.exponential_factor⟩

end DiagramFrame.Logarithm
end Langlands.Endoscopy.Weighted
