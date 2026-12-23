import Langlands.Endoscopy.Weighted.DiagramAmbientComparisons
import Langlands.Endoscopy.Weighted.DiagramParabolicLift
import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Dynamic.ConnectedProof

/-! # Matching with the original parabolic of the centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F]

namespace DiagramParabolicMatching

theorem same_face {K : Type} [Field K] [Algebra F K] (p : DiagramPinned F K)
    (y z : p.datum.Y) {k : ℕ} (hk : 0 < k)
    (he : ∀ j, p.datum.datum.root' j z = k • p.datum.datum.root' j y) :
    let i := p.pin.toSplitPinning.inclusion
    Dynamic.parabolic (CommGroupScheme.groupHom z ≫ i) =
        Dynamic.parabolic (CommGroupScheme.groupHom y ≫ i) ∧
      Dynamic.centralizer (CommGroupScheme.groupHom z ≫ i) =
        Dynamic.centralizer (CommGroupScheme.groupHom y ≫ i) := by
  let i := p.pin.toSplitPinning.inclusion
  let T := p.pin.toSplitPinning.torus
  have hG := p.pin.toSplitPinning.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have hT := p.pin.toSplitPinning.isSplitTorus
  have hpos : (0 : ℤ) < k := by exact_mod_cast hk
  have pair (χ) (hχ : χ ∈ relativeRoots i) :
      latticePairing T χ z = k * latticePairing T χ y := by
    rw [relativeRoots_eq_roots, ← p.pin.toSplitPinning.isRootDatum.2.1] at hχ
    obtain ⟨j, rfl⟩ := hχ
    unfold T
    rw [← p.pin.toSplitPinning.isRootDatum.1]
    exact (he j).trans (nsmul_eq_mul _ _)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · apply (RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hT i z y).2
    intro χ hχ
    rw [pair χ hχ, mul_nonneg_iff_of_pos_left hpos]
    exact id
  · apply (RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hT i y z).2
    intro χ hχ
    rw [pair χ hχ]
    exact mul_nonneg hpos.le
  · apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected hT i z y
    intro χ hχ
    rw [pair χ hχ]
    exact fun h => (mul_eq_zero.mp h).resolve_left hpos.ne'
  · apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected hT i y z
    intro χ hχ hy
    rw [pair χ hχ, hy, mul_zero]

end DiagramParabolicMatching

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {s c h b₀ g w : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData s c h b₀ g}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)

variable {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {Q : DiagramUnramified O ε}
  {U : DiagramReferenceCoordinates D L.D s.datum}

/-- The original direction on the fixed torus, the geometric comparison
there, and the ambient cover with its inherited positive roots. -/
structure DiagramParabolicMatching (Q : DiagramUnramified O ε)
    (L : DiagramLieData s c h b₀ g) (U : DiagramReferenceCoordinates D L.D s.datum)
    (w : DiagramPinned F Ω) where
  lift : DiagramParabolicLift L w
  y : g.datum.Y
  dominant : ∀ i ∈ L.D.simple, 0 ≤ L.D.datum.root' i (L.C.g y)
  central : L.T.π (L.C.g y) ∈ CentralProjection.centralLattice s.datum
  rational : ∀ σ : Ω ≃ₐ[F] Ω, (LocalDuality.pinningStar s.pin σ).val.coweightEquiv.symm
    (L.T.π (L.C.g y)) = L.T.π (L.C.g y)
  ambient : DiagramAmbientComparisons Q L U y

namespace DiagramParabolicMatching

theorem position (A : DiagramParabolicMatching Q L U w) :
    ∃ E : DiagramLeviPosition L w,
      E.π = A.lift.π ∧ E.e = A.lift.e ∧ E.index = A.lift.index ∧
      let i := g.pin.toSplitPinning.inclusion
      let z := L.C.e (E.e.symm E.ν)
      Dynamic.parabolic (CommGroupScheme.groupHom z ≫ i) =
        Dynamic.parabolic (CommGroupScheme.groupHom A.y ≫ i) ∧
      Dynamic.centralizer (CommGroupScheme.groupHom z ≫ i) =
        Dynamic.centralizer (CommGroupScheme.groupHom A.y ≫ i) ∧
      Nonempty (DiagramAmbientComparisons Q L U z) := by
  obtain ⟨d, y, k, hπ, he, hi, hy, hk, h⟩ := A.lift.direction (L.C.g A.y) A.dominant
    (DiagramCentersProof.g_fixed L.C _) A.central A.rational
  obtain rfl := L.C.inj_g hy
  obtain ⟨hp, hc⟩ := same_face g _ _ hk h
  refine ⟨d.position, hπ, he, hi, hp, hc, ⟨{ A.ambient with centralizer := ?_ }⟩⟩
  exact hc.symm ▸ A.ambient.centralizer

set_option maxHeartbeats 800000 in
/-- Specialize the compact construction at the projected direction. The
geometric lower Levi represents the centralizer of the original direction. -/
theorem matching [IsTopologicalGroup H] [T2Space H]
    (construction : DiagramMatchingConstructionStatement.{a,b,d,e,m,v})
    {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
    {M : DiagramLeviModel C} {j : P.L.rows.regular}
    (hw : WaldspurgerGroupBound F D.G) (hu : Nonempty (AmbientUnitPosition P R.i R.x))
    (hm : DiagramRowModel C M j) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    {J : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J)
    {Q : DiagramUnramified O V.J.ε} (A : DiagramParabolicMatching Q L U w)
    (hw' : w.RationalChamber) (hg : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U.θ = L.T.θ) (hπ : U.projection = L.T.π)
    (hr : DiagramReferenceRegular L U Q.coordinate.ν (C.target (P.L.q j.val))) :
    ∃ (E : DiagramLeviPosition L w) (W : DiagramMatchingConstruction C M j V.J Q U E),
      E.π = A.lift.π ∧ E.e = A.lift.e ∧ E.index = A.lift.index ∧
      let i := g.pin.toSplitPinning.inclusion
      Dynamic.parabolic (CommGroupScheme.groupHom (L.C.e (E.e.symm E.ν)) ≫ i) =
        Dynamic.parabolic (CommGroupScheme.groupHom A.y ≫ i) ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom A.y ≫ i)).IsRepresentedBy
        ((𝔹).map W.lower.incl) := by
  obtain ⟨E, eπ, ee, ei, hp', hc, ⟨a'⟩⟩ := A.position
  obtain ⟨W⟩ := construction C M j hw hu hm hp hd T V Q U E hw' hg hs hb ht hπ
    a'.comparisons hr
  refine ⟨E, W, eπ, ee, ei, hp', ?_⟩
  exact hc ▸ DiagramAmbientComparisons.geometric W.lower

end DiagramParabolicMatching
end Langlands.Endoscopy.Weighted
