import Langlands.Stabilization.Geometric.Descent.StableOrbitTransport
import Langlands.Stabilization.Geometric.Descent.StableSliceData
import Langlands.Stabilization.Geometric.Descent.InductionExtension
import Langlands.Stabilization.Geometric.UnipotentAuxiliaryParts

/-! # Lifting stable Jordan coordinates and their normalized sums -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {H H' : GlobalKGroup F} {M : CoefficientSystem.{0,0,0,0} F} {b : ∀ t, M.Lower t}

namespace EllipticTransport

variable {Z : GlobalCentralTorus H} {Z' : GlobalCentralTorus H'}
    {ζ : Z.Character} {ξ : Z'.Character} {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U} (X : EllipticTransport M D E)

/-- A root in a Levi system for a central extension between the two groups.
This form permits central tori given by descendant embeddings. -/
def HasLeviExpansion (l : GlobalCentralExtension H' H) (b : ∀ t, M.Lower t) : Prop :=
  ∃ (t : Z'.Z.toGrp ⟶ Z.Z.toGrp)
    (hp : ∀ i, IsPullback (Z'.embed i) t (l.map i) (Z.embed (l.index i)))
    (hc : ξ = ζ.comap (Z := Z') t)
    (hh : ∀ x : Z'.Domain S, l.pointsAt S x.1 x.2.val ∈ Z.domain S (l.indicesAt S x.1))
    (ht : ∀ (f : T.space) (x : Z'.Domain S), (X.basis.test f).val x =
      f.val ⟨l.indicesAt S x.1, l.pointsAt S x.1 x.2.val, hh x⟩)
    (J : T.space →ₗ[ℂ] ℂ) (J' : U.space →ₗ[ℂ] ℂ) (L : LeviTraceSystem F S) (i : L.Index),
    L.pair i = ⟨H, H', l, Z, Z', t, hp, ζ, ξ, hc, T, U, D, E, X.basis, hh, ht,
      X.left b, X.right b, J, J'⟩ ∧ L.Expansions ∧ L.KernelIdentity ∧ L.WeightedIdentity ∧
      ∀ j, (L.pair j).Extraction

theorem stable_unip {l : GlobalCentralExtension H' H} (hL : X.HasLeviExpansion l b)
    (ht : InvariantLeviTransportStatement) (hb : M.IsSolution b)
    (hq : H.toMultipleGroup.IsQuasiSplit) (a : ↥D.Δunip) :
    (X.left b).bEll hq a.val = (X.right b).bEll (X.quasi.mp hq) (X.basis.endoscopic a.val) := by
  obtain ⟨_, _, _, _, _, _, _, L, i, hi, hex, hk, hw, he⟩ := hL
  have hI := ((ht L hex hk hw he).2 i).1
  rw [hi] at hI
  exact X.stable hb hI hq a.val
    (D.admissibleΔE_of_identity _ ((D.mem_ΔEunipSupport_iff_part _).mp a.property.1))

end EllipticTransport

variable {G G' Q Q' : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {q' : GlobalCentralExtension G' Q'} {χ : q.globalKernel.Character}
    {χ' : q'.globalKernel.Character} {T : GeometricTests χ S} {T' : GeometricTests χ' S}
    {A : DistributionBasis χ S T} {A' : DistributionBasis χ' S T'} {e : A.ΔE}
    {i : G.Index} {s : (G.component i).points} {k : H.Index} {E : GlobalDescendant q s H k}
    {i' : G'.Index} {s' : (G'.component i').points} {k' : H'.Index}
    {E' : GlobalDescendant q' s' H' k'}

/-- A lift of a stable slice with matched regular germs. The choice of
unipotent coordinate upstairs will be made by transport. -/
structure StableSliceLift (b : ∀ t, M.Lower t) (P : BasisTransport A A')
    (Y : StableSliceData.{0,0,0,0} A e E)
    (Y' : StableSliceData.{0,0,0,0} A' (P.endoscopic e) E') where
  extension : GlobalCentralExtension H' H
  transport : EllipticTransport M Y.D Y'.D
  left : Y.C = transport.left b
  right : Y'.C = transport.right b
  levi : transport.HasLeviExpansion extension b
  orbits : StableOrbitTransport transport.basis (E.localDescendant S) (E'.localDescendant S)
    (q.quotientAt_eq S i s) (q'.quotientAt_eq S i' s')
  germs : ∀ f v, Y.J.ambientGerm A .stable f = Y.J.descendantGerm Y.D .stable v →
    Y'.J.ambientGerm A' .stable (P.test f) =
      Y'.J.descendantGerm Y'.D .stable (transport.basis.test v)

namespace StableSliceLift

variable {P : BasisTransport A A'} {Y : StableSliceData.{0,0,0,0} A e E}
    {Y' : StableSliceData.{0,0,0,0} A' (P.endoscopic e) E'} (L : StableSliceLift b P Y Y')

/-- The starting label for the global orbit upstairs. -/
def lift : ↥Y.D.Δunip ↪ ↥Y'.D.Δunip := L.transport.basis.onUnipotents L.orbits.identity

theorem stable (a : ↥Y.D.Δunip) (f : T.space) :
    Y'.R.stable (L.lift a) (P.test f) = Y.R.stable a f := by
  obtain ⟨v, hv⟩ := Y.R.exists_test f
  have hl : Y.R.stable a f = Y.D.stableUnip a v :=
    Y.R.transport_eval (E := Y.D.endoscopic a.val)
      (show Y.D.endoscopic a.val ∈ Set.range Y.D.stableUnip from ⟨a, rfl⟩) hv
  have hr : Y'.R.stable (L.lift a) (P.test f) =
      Y'.D.stableUnip (L.lift a) (L.transport.basis.test v) :=
    Y'.R.transport_eval (E := Y'.D.endoscopic (L.lift a).val)
      (show Y'.D.endoscopic (L.lift a).val ∈ Set.range Y'.D.stableUnip from ⟨L.lift a, rfl⟩)
      (L.germs f v hv)
  exact hr.trans ((L.transport.basis.onUnipotents_apply L.orbits.identity a v).trans hl.symm)

theorem jordan (a : ↥Y.D.Δunip) (ha : a ∈ Y.orbit.val) : L.lift a ∈ Y'.orbit.val := by
  apply (Y'.jordan_iff _).mp
  apply LinearMap.ext
  intro f'
  obtain ⟨f, rfl⟩ := P.test.surjective f'
  rw [L.stable, ← (Y.jordan_iff _).mpr ha]
  exact P.extended e.1 e.2 f

theorem valueAt (ht : InvariantLeviTransportStatement) (hb : M.IsSolution b) (a : ↥Y.D.Δunip) :
    Y.valueAt a = Y'.valueAt (L.lift a) := by
  apply L.orbits.normalized Y.compatible Y'.compatible Y.surjective Y'.surjective
  intro z
  rw [L.left, L.right]
  exact L.transport.stable_unip L.levi ht hb ⟨k, Y.descendant⟩ z

end StableSliceLift
end Langlands.Stabilization.Geometric.Descent
