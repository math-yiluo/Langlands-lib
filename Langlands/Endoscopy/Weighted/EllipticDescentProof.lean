import Langlands.Endoscopy.Weighted.EllipticDescent
import Langlands.Endoscopy.Weighted.EllipticParametersProof
import Langlands.Endoscopy.Weighted.CommonDescentProof
import Langlands.Endoscopy.Weighted.FixedCenterIndicesProof
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof
import Langlands.Endoscopy.Weighted.NonstandardCentralizersProof
import Langlands.Endoscopy.Weighted.EllipticCenterGeometryProof
import Langlands.Endoscopy.Weighted.DiagramLeviTransferProof
import Langlands.Endoscopy.Weighted.PlacedDescentCoefficientProof

/-! # The common elliptic parameters and the coefficients through (20): proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w

/-! ### Subgroups cut out by characters -/

section TorusKernels

variable {D B : BasedDatum.{0,0,0}}

/-- The inverse image of an annihilator under restriction of characters. -/
theorem comap_dualProjection_latticeAnnihilator (f : B.Y →+ D.Y) (A : AddSubgroup B.Y) :
    (latticeAnnihilator A).comap (dualProjection (D := D) (E := B) f) =
      latticeAnnihilator (A.map f) := by
  ext t
  constructor
  · intro ht y hy
    obtain ⟨a, ha, he⟩ := AddSubgroup.mem_map.mp (show Multiplicative.toAdd y ∈ A.map f from hy)
    have h := ht (Multiplicative.ofAdd a) ha
    have hy' : y = Multiplicative.ofAdd (f a) := by
      rw [he]
      rfl
    rw [hy']
    exact h
  · intro ht y hy
    exact ht (Multiplicative.ofAdd (f (Multiplicative.toAdd y))) ⟨_, hy, rfl⟩

theorem IsTorusKernel.inf {S R : Subgroup (DualTorus D)} (hS : IsTorusKernel D S)
    (hR : IsTorusKernel D R) : IsTorusKernel D (S ⊓ R) := by
  obtain ⟨A, rfl⟩ := hS
  obtain ⟨C, rfl⟩ := hR
  exact ⟨A ⊔ C, (latticeAnnihilator_sup A C).symm⟩

theorem IsTorusKernel.comap {S : Subgroup (DualTorus B)} (hS : IsTorusKernel B S)
    (f : B.Y →+ D.Y) : IsTorusKernel D (S.comap (dualProjection (D := D) (E := B) f)) := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.map f, comap_dualProjection_latticeAnnihilator f A⟩

end TorusKernels

/-! ### The fibre index of the barred projection -/

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}

namespace EllipticCenterGeometry

variable (C : EllipticCenterGeometry D K B Γ X)

/-- The directions of the barred fixed ambient centre are the image of the barred Levi space. -/
theorem directions_barred_fixedG (L : Λ) :
    torusDirections B (X.barred L).fixedG = (X.aL L).map C.a := by
  rw [← C.targetL L, ← (C.projection L).restrictL, ← C.barredSpace L, C.second L,
    ← Submodule.map_comp, ← Submodule.map_comp]
  rfl

end EllipticCenterGeometry

/-- The lifts over a contributing barred parameter form finitely many translates:
a real direction of the inverse image of the barred fixed centre in the fixed
Levi centre lies in the barred Levi space and in `aM`, hence in `aG`. -/
theorem fiberIndex_ne_zero_of (C : EllipticCenterGeometry D K B Γ X)
    (N : NonstandardCentralizers C) (hm : X.aM ≤ X.aR) (L : Λ)
    (hG : X.aM ⊓ X.aL L = X.aG) : (X.proj L).fiberIndex ≠ 0 := by
  have hR := realDualTorus D D
  obtain ⟨kfM, kfG, -, -⟩ := leviCenterProduct D _ _ C.twistedLevis.original
  obtain ⟨-, kbG, -, -⟩ := leviCenterProduct B _ _ (C.barredLevis L).original
  have hdirM := ((ellipticLiftCenters D Γ).2 X.twisted C.twisted C.twistedLevis).1
    C.twistedData |>.1
  have hτ := C.proj_τ L
  have kS : IsTorusKernel D
      ((X.barred L).fixedG.comap (X.proj L).τ ⊓ X.twisted.fixedM) := by
    rw [hτ]
    exact (kbG.comap C.f).inf kfM
  unfold LiftProjection.fiberIndex
  refine ((hR.2.2.2 _ kS).2 _ kfG).mpr ?_
  intro v hv
  have hvM : v ∈ torusDirections D X.twisted.fixedM := torusDirections_mono inf_le_right hv
  rw [hdirM, ← C.levi] at hvM
  obtain ⟨x, hx, rfl⟩ := hvM
  have hvL : C.a x ∈ torusDirections B (X.barred L).fixedG := by
    intro y hy
    refine hv (C.f y) fun t ht => ?_
    have h1 : (X.proj L).τ t ∈ (X.barred L).fixedG := ht.1
    rw [hτ] at h1
    exact hy _ h1
  rw [C.directions_barred_fixedG L] at hvL
  obtain ⟨x', hx', he⟩ := hvL
  have hxL : x ∈ X.aL L := by
    rw [N.barSpace L] at hx' ⊢
    exact ⟨hm hx, fun y hy => by rw [← he]; exact hx'.2 y hy⟩
  rw [← C.ambient, ← hG]
  exact ⟨x, ⟨hx, hxL⟩, rfl⟩

/-! ### The coefficients at one common parameter -/

section Coefficients

variable [Finite Γ] [FiniteDimensional ℝ E] {C : EllipticCenterGeometry D K B Γ X}
  {N : NonstandardCentralizers C} {x : X.Common}

namespace SelectedLeviDiagram

variable (Q : SelectedLeviDiagram N x)

/-- The coroot data of (20) on the selected diagram, for a standard Levi transfer.
The pullback identity is the projection identity of the diagram isogeny. -/
def corootData (W : DiagramLeviTransfer Q.data) : Q.CorootData W where
  u := Q.u
  v := Q.v
  e₁ := Q.T.e₁
  e₂ := Q.T.e₂
  common y := by rw [Q.common, Q.quotient]
  barred := Q.barred
  inj₁ := Q.T.inj₁
  inj₂ := Q.T.inj₂
  actionL := Q.actionL
  actionH γ y := by
    have h := Q.actionH γ y
    rwa [Q.quotient, Q.projection] at h
  action₁ γ y := by
    rw [W.firstAction]
    exact Q.action₁ γ y
  levi := by
    rw [W.firstLevi]
    exact Q.levi₁
  coroots₁ := Q.cover₁
  coroots₂ := Q.cover₂
  pullback y := by
    have h := W.compatible.project y
    rwa [Q.quotient, Q.projection] at h
  standard := W.standard

/-- The coefficient conclusions through (20) at one common parameter, from the
realized fixed centre diagram, its nonzero fibre index and the two inputs on
the selected diagram. -/
theorem coefficients_of {P : FixedCenterDiagram (DualTorus D) (DualTorus B)}
    (hP : C.Realizes x P) (hfib : P.fiberIndex ≠ 0)
    (hjac : X.dI x.val.2 = X.dJ x.val.1 (X.forward x.val.1 x.val.2))
    (hcard : Nat.card {y : X.Common // X.eI y = X.eI x} = (X.proj x.val.2).fiberIndex)
    (hT : DiagramLeviTransferStatement D C.Mε.datum B Q.A Q.F Γ)
    (hD : ∀ (W : DiagramLeviTransfer Q.data) (c : Q.CorootData W),
      PlacedDescentCoefficientStatement c) :
    Q.Coefficients P := by
  have hbar := hP.centers.barredIndex_ne_zero
  have hd : X.dI x.val.2 ≠ 0 := x.property.2.2.1
  obtain ⟨hGs, -, -, -, -, hcoef⟩ :=
    fixedCenterIndices _ _ P hP.finiteV hP.finiteU hbar hfib
  obtain ⟨hcI, hcJ, -, hratio⟩ := hcoef _ hd
  obtain ⟨-, ⟨W⟩⟩ := (hT Q.T).2 _ Q.data
  refine ⟨hjac, ?_, ?_, hGs, hcI, hcJ, hratio, W, Q.corootData W, rfl, rfl, rfl, rfl, ?_⟩
  · rw [hP.centers.cI_eq, hcard]
  · rw [hjac, hP.centers.cJ_eq]
  · exact hD W (Q.corootData W) P hP.epsilon hP.centers.epsilonLevi
      (hP.centers.barredInduced.trans ((C.barred x.val.2).fixGs _)) hP.projection hP.T₀ hP.U
      hP.finiteV hbar hfib _ hd

end SelectedLeviDiagram

end Coefficients

/-- The statement follows from the realization of the Levi operations by the diagram
root systems, the common fixed centre diagram, the standard Levi transfer and the
placed descent coefficient comparison. -/
theorem ellipticDescent_of (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hN : NonstandardCentralizersStatement.{u,v,w} D K B Γ E Λ)
    (hC : EllipticCenterGeometryStatement.{u,v,w} D K B Γ E Λ)
    (hT : ∀ E' A F : BasedDatum.{0,0,0}, DiagramLeviTransferStatement D E' B A F Γ)
    (hD : ∀ {E' L H A F : BasedDatum.{0,0,0}} {ψ : Isogeny A F} {ρ : CommonAction ψ Γ}
      {iE : DualTorusPlacement D E'} {iL : DualTorusPlacement D L} {iH : DualPlacement B H}
      {sE : Γ →* basedAutomorphisms E'.datum E'.base}
      {sL : Γ →* basedAutomorphisms L.datum L.base}
      {sH : Γ →* basedAutomorphisms H.datum H.base} {f : B.Y →+ D.Y} {M : LeviPair ρ}
      (c : DescentCorootData iE iL iH sE sL sH f M), PlacedDescentCoefficientStatement c) :
    EllipticDescentStatement.{u,v,w} D K B Γ E Λ := by
  intro X C N Q
  obtain ⟨S, -⟩ := hN.2 X C N
  obtain ⟨hc, hp, hsurj, P, hPr⟩ := hC X C S
  obtain ⟨hJ, hI, hfib, -, hsI, hsJ, hcomp, hjac⟩ :=
    ellipticParameters.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ X hc hp
  have hfin : ∀ L, X.dI L ≠ 0 → (X.proj L).fiberIndex ≠ 0 := fun L hd =>
    fiberIndex_ne_zero_of C N hc.m_le L (hcomp L hd).2
  refine ⟨hJ, hI, fun p => ⟨hfib p, hfin p.1 p.2.2⟩, hsI, hsJ, hsurj, hjac, P,
    fun x => ⟨hPr x, ?_⟩⟩
  refine (Q x).coefficients_of (hPr x) ?_ (hjac x) (hfib (X.eI x)) (hT _ _ _)
    (fun W c => hD c)
  rw [(hPr x).centers.fiberIndex_eq]
  exact hfin _ x.property.2.2.1

/-- The elliptic change of parameters and the coefficient inputs through (20) of
§6.3 hold for every choice of the data. -/
theorem ellipticDescent (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    EllipticDescentStatement.{u,v,w} D K B Γ E Λ :=
  ellipticDescent_of D K B Γ E Λ (nonstandardCentralizers.{u,v,w} D K B Γ E Λ)
    (ellipticCenterGeometry.{u,v,w} D K B Γ E Λ)
    (fun E' A F => diagramLeviTransfer D E' B A F Γ)
    (fun c => placedDescentCoefficient c)

end Langlands.Endoscopy.Weighted
