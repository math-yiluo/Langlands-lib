import Langlands.Endoscopy.Weighted.IntegralTwistFamily
import Langlands.Endoscopy.Weighted.JordanCentralizers

/-! # Matching classes after integral positioning of the Jordan factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- A parameter at the positioned argument, realized and enumerated in the
original coefficient row. The argument may have changed within the stable class. -/
structure IntegralMatching (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    (M : DiagramLeviModel C) (j : P.L.rows.regular)
    (A : DiagramUnramifiedAlignment Y S) (r : Differential W)
    (gamma u₀ : D.H.affinePoints 𝔸) where
  parameter : DiagramMatchingParameter A r gamma u₀
  levi : RationalLevi P Q.point.twist
  realization : DiagramRowRealization C M j levi parameter.E parameter.Z₀
  enumeration : DiagramClassEnumeration j levi parameter.E parameter.Z₀

namespace IntegralMatching

/-- Apply the matching theorem at the conjugate without changing the
rational matching locus or the ambient unit position. -/
theorem exists_at [IsTopologicalGroup H] [T2Space H]
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,m,v}) (hg : DiagramGeometricClassStatement.{0,v})
    (hw : WaldspurgerGroupBound F D.G) (hu : Nonempty (AmbientUnitPosition P R.i R.x))
    (hm : DiagramRowModel C M j) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    {J : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J)
    {Q : DiagramUnramified O V.J.ε} {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
    (A : DiagramUnramifiedAlignment Y S) (r : Differential W)
    (hb : IsQuasiSplit b₀.group) (hr : DiagramUnramifiedAlignment.Regular L r
      (MulAut.conj V.y (C.target (P.L.q j.val)))) :
    Nonempty (IntegralMatching C M j A r (MulAut.conj V.y (C.target (P.L.q j.val))) V.J.unipotent) := by
  have T' := T.conjugate V.y
  obtain ⟨J', ℓ, hw', he⟩ := hc C M j hw hu hm _ V.rational V.locus V.J A r hp hd T'.toral hb hr
    (fun _ hδ => T'.twisted hg hδ)
  exact ⟨J', ℓ, hw', he⟩

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- Choose the fibres of the diagram enumeration. The average uses the
original factor and integral of each label with no remaining component divisor. -/
theorem average (B₀ : IntegralMatching C M j A r gamma u₀) :
    ∃ (k : ℕ) (J : Fin k → Type) (hf : ∀ i, Fintype (J i)) (D₀ : SurvivingClasses P j J),
      letI := hf
      Nonempty (IntegralTwistFamily R B₀.levi B₀.parameter.E B₀.parameter.Z₀ D₀) ∧
      (P.sums j).transferred = (k : ℂ)⁻¹ * ∑ i, ∑ q : J i,
        (P.sums j).factor (D₀.label ⟨i,q⟩) * (P.sums j).integral (D₀.label ⟨i,q⟩) := by
  obtain ⟨k, J, hfin, D₀, hf⟩ := IntegralTwistFamily.exists_of_enumeration B₀.realization
    B₀.parameter.domain B₀.parameter.neutral B₀.enumeration
  let _ : ∀ i, Fintype (J i) := fun _ => Fintype.ofFinite _
  exact ⟨k, J, inferInstance, D₀, hf, D₀.transferred_eq_average⟩

end IntegralMatching
end Langlands.Endoscopy.Weighted.Unramified
