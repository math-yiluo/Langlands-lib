import Langlands.Endoscopy.Weighted.ShiftedExponentialRow
import Langlands.Endoscopy.Weighted.ShiftedSingleFactor
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

/-! # From a matched torus and an exponential row to single-twist transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart.Matching
open Nonstandard CentralProjection RationalLie GroupScheme GaloisPointComparison TwistedConjugacy
open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open GeometricLie StableOrbit LeviCoverIndexProof SimultaneousTransfer ExponentialRow
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie

universe a b d e l s

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  {L : B.PinnedChart T₀} {G C H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : B.n.group ⟶ G} {P : B.TorusPlacement i}
  {δ : H ⟶ G} {q : C ⟶ H} {h : IsSimplyConnectedDerivedCover δ q}
  (m : L.Matching P h) (r : L.RootConditions)
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,e,l} F}
  {k : Q.L.rows.regular} {S : SurvivingClasses Q k J} {y : Fin n} (D : B.ExponentialRow S y i)

local notation "Ω" => SeparableClosure F

abbrev ambientForm := P.ambientPairing m.c m.phase h (regA := continuousDual) (identityMap _)

abbrev stabilizerForm := P.stabilizerPairing m.a.A m.c m.phase continuousDual

abbrev subgroupAb (P : B.TorusPlacement i) (h : IsSimplyConnectedDerivedCover δ q) :=
  (ambient Ω (P.choice h)).along D.equiv.symm.toMonoidHom

/-- The parameters of the character on the ambient Levi and of the source
    extension, evaluated using the actual torus of the matching. -/
structure RowParameters where
  omega : (ambient Ω (P.choice h)).HasParameter (Q.L.ω.comp D.equiv.toMonoidHom) m.ambientForm
    (m.e.α, 1)
  z : (m.W → Dual (Lattice F Ω P.T)) × Dual (Lattice F Ω (P.choice h).scTorus)
  source : (ambient Ω (P.choice h)).HasParameter (Q.L.U.source.char.comp D.equiv.toMonoidHom)
    m.ambientForm z

namespace RowParameters
variable {m D} (A : m.RowParameters D)

include A in
theorem omega_eq : Q.L.ω = (m.e.omega m.c m.phase).comp D.equiv.symm.toMonoidHom := by
  have he := (hasParameter_iff Ω (P.choice h) m.ambientForm m.e.hy _).mp A.omega
  apply MonoidHom.ext
  intro t
  exact (congrArg Q.L.ω (D.equiv.apply_symm_apply t).symm).trans
    (DFunLike.congr_fun he (D.equiv.symm t))

theorem source_parameter : (subgroupAb D P h).HasParameter Q.L.U.source.char m.ambientForm A.z := by
  have he : (Q.L.U.source.char.comp D.equiv.toMonoidHom).comp D.equiv.symm.toMonoidHom =
      Q.L.U.source.char := by
    apply MonoidHom.ext
    intro t
    exact congrArg Q.L.U.source.char (D.equiv.apply_symm_apply t)
  exact he ▸ A.source.along D.equiv.symm.toMonoidHom

/-- The inclusion of the lower group in the character diagram is the same
    rational homomorphism as in the refinement. -/
def characters (r : L.RootConditions) : OrbitExpansion.CharacterDiagram
    (m.pinning r).i (subgroupAb D P h) (B.abelianLift L.target.orbit) D.intoLevi
    (m.pinning r).Q m.ambientForm m.stabilizerForm (m.pinning r).Z Q.L.ω :=
  (m.characters r).along D.equiv.symm.toMonoidHom D.intoLevi
    (fun t => D.equiv.symm_apply_apply (rationalPoints.map i t)) Q.L.ω A.omega_eq

include A in
theorem weight_eq : L.weight = Q.L.ω.comp D.intoLevi := by
  have he := m.a.weight_eq m.f m.square m.e m.param m.c m.phase m.U m.hs m.onto m.inflation
  rw [he, A.omega_eq]
  apply MonoidHom.ext
  intro t
  exact congrArg (m.e.omega m.c m.phase) (D.equiv.symm_apply_apply (rationalPoints.map i t)).symm

end RowParameters

omit [IsAffineHom G.X.hom] in
theorem covering (g : GeometricLie.Points Ω M.group) :
    TorusAbelianization.projection Ω (P.choice h) ((m.pinning r).i.incl g) =
      fromCover (B := B) i g := by
  change (g ≫ m.f.hom.hom) ≫ (q ≫ δ).hom.hom = g ≫ (B.D.f ≫ i).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, m.square]

/-- The geometric exponential decomposition realizes the orbit expansion
    on the original representatives of the twist. -/
def expansion : OrbitExpansion (m.pinning r).i (ambient Ω (P.choice h))
    (fun t => (extend Ω M.group (D.projection.pr (D.x t))).val) D.u D.initialPoint.val where
  b := D.split.b
  fixed := D.split.fixed
  shift := D.split.shift
  base := (D.initialPoint.property.trans D.split.base).trans
    (congrArg (· * D.split.shift) (m.covering r D.split.b.val).symm)
  point t := by
    obtain ⟨g, hg, he⟩ := D.point t
    exact ⟨g, hg, he.trans (congrArg (· * D.split.shift)
      (m.covering r (g.val * D.split.b.val * g.val⁻¹)).symm)⟩

/-- The adjoint projection at the torsion part, the pinning at the initial
    exponential, and the pinned formula for the original group factor. -/
structure Reading where
  parameters : m.RowParameters D
  ad : GeometricLie.Points Ω G →* m.J
  proj : ∀ g, ad (TorusAbelianization.projection Ω (P.choice h) g) = m.ρ g
  p : Q.L.X → m.Y
  left : ∀ a z, p (Q.L.P.left a z) = m.D.left (ad (pointExtend F Ω G (D.equiv.symm a))) (p z)
  torsion : ∀ g, ad (fromCover (B := B) i g) ∈ m.D.centralizer (p D.η₀)
  base : p (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀) = m.D.left (m.U.ad m.U.ν) m.U.e
  o : Q.L.X
  o' : Q.L.X'
  ho : Q.L.U.source.lift o = 1
  ho' : Q.L.U.target.lift o' = 1
  pin : let E := m.pinning r
        let R := L.matchedRoots r
        ClassDescent.ReadsPinned (P := Q) (j := k) E.orbit E.t E.i E.Q E.Z E.ct R.q.factor
          (R.R.value (R.m.ε * R.m.g)) (R.q.regular R.m.regular) p

namespace Reading
variable {m r D} (V : m.Reading r D)

/-- The central residual exponential does not disturb the torsion centralizer. -/
theorem central (g : GeometricLie.Points Ω M.group) :
    m.ρ ((m.pinning r).i.incl g) ∈ m.D.centralizer (m.D.left (V.ad D.split.shift) (V.p D.η₀)) := by
  have hc := (D.split.commute g).map V.ad
  have he := (V.proj ((m.pinning r).i.incl g)).symm.trans (congrArg V.ad (m.covering r g))
  rw [he, DiagramRegularWeylProof.mem_centralizer_left,
    (m.D.mem_centralizer_iff_ad_eq _ _).mp (V.torsion g), mul_assoc, hc.eq, inv_mul_cancel_left]

/-- Assemble the pinned comparison in the coordinates of the integral. -/
def matched : CoveringLevi.MatchedExpansion S y D.refinement D.levi where
  R := L.matchedRoots r
  E := m.pinning r
  Uₐ := GeometricLie.Points Ω (P.choice h).scTorus.toGrp
  Vₐ := GeometricLie.Points Ω P.T.toGrp
  Gbar := GeometricLie.Points Ω G
  Kₐ := ambientComplex Ω (P.choice h)
  πₐ := TorusAbelianization.projection Ω (P.choice h)
  Ab := subgroupAb D P h
  l := B.decomposition.lifts
  Vᵣ := B.lower L.target.orbit
  Rbar := GeometricLie.Points Ω B.n.group
  ar := GaloisPoint.coefficientAction F Ω B.n.group
  Kᵣ := B.stabilizerComplex L.target.orbit
  N := B.abelianLift L.target.orbit
  Bₐ := Dual (Lattice F Ω P.T)
  Nₐ := Dual (Lattice F Ω (P.choice h).scTorus)
  Bᵣ := Dual (Lattice F Ω P.S)
  Nᵣ := Dual (Lattice F Ω T₀)
  Dₐ := (lattices m.π (P.choice h).scToTorus).dual continuousDual
  Dᵣ := (lattices m.π (P.differential m.a.A)).dual continuousDual
  Pₐ := m.ambientForm
  Q := m.stabilizerForm
  characters := V.parameters.characters r
  o := V.o
  o' := V.o'
  ho := V.ho
  ho' := V.ho'
  regular := IsLocallyConstant.const 1
  z₀ := V.parameters.z
  param := V.parameters.source_parameter
  f v := (extend Ω M.group v).val
  action := D.projection.extend_act B.decomposition
  η₀ := D.η₀
  e := D.equiv ∘ D.u
  e₀ := D.equiv D.initialPoint.val
  lift := D.lift
  m := (m.expansion r D).alongEquiv D.equiv
  ad := V.ad
  proj := V.proj
  p := V.p
  left := V.left
  central := V.central
  base := V.base
  pin := V.pin

/-- Both Lie factors use the chart's splitting and the same toral element. -/
def single : L.SingleFactor S y D.refinement D.levi (fun z => z) where
  matched := V.matched
  transport := m.transport r
  character := m.characterTransport r
  compatible _ := rfl

/-- The ratio of Lie bases cancels, leaving just the multiplier at the
    initial rational point of this twist. -/
theorem scalar : V.single.κ = (m.pinning r).multiplier (Q.L.U.target.extension V.o')
    (Q.L.U.source.extension V.o) (Q.L.q k.val) (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀) := by
  have he : V.matched.E.orbit.base = L.target.orbit.base := rfl
  change V.matched.scalar L.target = _
  rw [CoveringLevi.MatchedExpansion.scalar, he, mul_div_cancel_right]
  rfl

end Reading
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart.Matching
