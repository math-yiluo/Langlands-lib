import Langlands.Endoscopy.Weighted.PinnedMatching
import Langlands.Endoscopy.Weighted.CommonRegular

/-! # Standard charts on the pinned matching family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace Target
variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (R : Target J C) {j : P.L.rows.regular}
  {s c h b₀ g v₀ : DiagramPinned F (SeparableClosure F)}
  {L₁ : DiagramLieData s c h b₀ g} {U₁ : DiagramReferenceCoordinates D L₁.D s.datum}

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

/-- Keep the rational base, the original lower face and the integral
position together with the comparison on the covering Levis. -/
structure Positioned {J₀ : DiagramJordan D (R.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    (Q : DiagramUnramified C.O I.J.ε) (U₁ : DiagramReferenceCoordinates D L₁.D s.datum)
    (q : DiagramParabolicLift L₁ v₀) extends R.Covered (j := j) I Q U₁ q where
  base : Base J Q
  centralizer : base.direction.CentralizerData L₁ U₁
  face : centralizer.OriginalFace matching.lower
  integral : IntegralPosition matching.alignment

/-- Realign integrally at the Levi position supplied by the original
parabolic before choosing the covering comparisons. -/
theorem exists_positioned
    (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (construction : DiagramMatchingConstructionStatement.{a,b,d,e,0,0})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{0})
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hg : DiagramGeometricClassStatement.{0,0})
    (hk : DiagramCommonClassesStatement.{0})
    (hw : WaldspurgerGroupBound F D.G) (hm : DiagramRowModel R.diagram R.model j)
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (fibre : RegularDiagramFibre C.O (R.point (P.L.q j.val)))
    {J₀ : DiagramJordan D (R.point (P.L.q j.val))} (I : IntegralRepresentative C.O J₀)
    {Q : DiagramUnramified C.O I.J.ε}
    (data : ∀ z : Base J Q, Nonempty (z.direction.CentralizerData L₁ U₁))
    (H₁ : DiagramOriginalBorel T U₁) (q : DiagramParabolicLift L₁ v₀)
    (hw' : v₀.RationalChamber) (hg' : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U₁.θ = L₁.T.θ) (hπ : U₁.projection = L₁.T.π)
    (hr : DiagramReferenceRegular L₁ U₁ Q.coordinate.ν (R.point (P.L.q j.val))) :
    Nonempty (R.Positioned (j := j) I Q U₁ q) := by
  have h := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := h.topological
  have := h.separated
  obtain ⟨z⟩ := R.exists_base Q realize hw
  obtain ⟨A₂⟩ := data z
  obtain ⟨d, ⟨N⟩, hπ', he, hi, faces⟩ := A₂.matching construction coordinates hw
    (J.position L).1 hm hp hd fibre I H₁ q hw' hg' hs hb ht hπ hr
  obtain ⟨N', ⟨pos⟩⟩ := exists_positioned_matching hc hg hk hw
    (J.position L).1 hm hp hd fibre I hb N
  obtain ⟨F₁⟩ := faces N'.n N'.lower
  obtain ⟨covers⟩ := CommonTwists.exists_covers N' (R.ambient N'.matching.realization)
    pos z.base A₂ H₁ F₁
  obtain ⟨refined⟩ := N'.twists.exists_refined hb
  exact ⟨⟨d, N', hπ', he, hi, covers, refined⟩, z, A₂, F₁, pos⟩

namespace Positioned
variable {R} {J₀ : DiagramJordan D (R.point (P.L.q j.val))} {I : IntegralRepresentative C.O J₀}
  {Q : DiagramUnramified C.O I.J.ε} {q : DiagramParabolicLift L₁ v₀}
  (B₁ : R.Positioned (j := j) I Q U₁ q) (H₁ : DiagramOriginalBorel T U₁)

include H₁ in
theorem aligned (i : B₁.matching.twists.Twists) :
    LeviPreimage.Aligned Ω B₁.matching.lower.incl (B₁.covers.attached i).large := by
  have hal : LeviPreimage.Aligned Ω B₁.matching.lower.incl
      (B₁.matching.alignment.right.hom ≫ B₁.base.direction.i) :=
    (B₁.centralizer.restriction H₁).aligned B₁.matching B₁.face.iso B₁.face.square
  obtain ⟨e₁, he₁⟩ := hal
  obtain ⟨e₂, he₂⟩ := (B₁.covers.attached i).aligned_large B₁.base.direction B₁.base.base
  exact ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, ← Category.assoc, he₁, he₂]⟩

/-- The whole family uses the same refinement and the given twist
coefficients. Only the ambient centralizer varies with the twist. -/
def chart (ω : P.R.G →* ℂˣ) (κ : B₁.matching.twists.Twists → ℂˣ)
    (i : B₁.matching.twists.Twists) (x : B₁.matching.twists.Classes) :=
  CommonTwists.standardChart B₁.matching (B₁.covers.attached i) (B₁.aligned H₁ i)
    B₁.refined (B₁.covers.cover i) ω κ x

end Positioned
end Target
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
