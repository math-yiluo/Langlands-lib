import Langlands.Endoscopy.Weighted.ShiftedRowSource
import Langlands.Endoscopy.Weighted.LeviSourceFactor
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

/-! # Transported pinnings on a shifted row in a proper Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
open Nonstandard CentralProjection RationalLie GroupScheme GaloisPointComparison TwistedConjugacy
open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open GeometricLie StableOrbit LeviCoverIndexProof SimultaneousTransfer CoveringLevi
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie

universe a b d e l s
set_option maxRecDepth 4096
set_option maxHeartbeats 2700000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : B.n.group ⟶ G} {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,e,l} F}
  {k : Q.L.rows.regular} {S : SurvivingClasses Q k J} {y : Fin n} (D : B.ExponentialRow S y i)
  (m : G ⟶ G₀)

local notation "Ω" => SeparableClosure F

theorem source_eq (x : J y) : Q.L.P.left (D.equiv (D.u x)) D.η₀ = S.source ⟨y,x⟩ :=
  Q.L.injective ((D.lift x).trans (S.incl_source _).symm)

/-- Match the covering group in the full derived cover and read the
adjoint action in the Levi. The torus parameter on the Levi is separate. -/
structure LeviReading (r : L.RootConditions) where
  H : GroupScheme (Spec (CommRingCat.of F))
  C : GroupScheme (Spec (CommRingCat.of F))
  δ : H ⟶ G₀
  π : C ⟶ H
  cover : IsSimplyConnectedDerivedCover δ π
  closed : IsClosedSubgroup m
  f : M.group ⟶ C
  square : f ≫ π ≫ δ = B.D.f ≫ i ≫ m
  P : B.TorusPlacement (i ≫ m)
  t : P.T.toGrp ⟶ G
  ht : t ≫ m = P.t
  data : L.LeviMatching P cover ht
  agree : Q.L.ω.comp D.equiv.toMonoidHom =
    (data.e.omega data.c data.phase).comp (rationalPoints.map m)
  placement : B.TorusPlacement i
  source : D.SourceParameter placement
  p : Q.L.X → data.Y
  left : ∀ a z, p (Q.L.P.left a z) = data.D.left (data.ad (pointExtend F Ω G (D.equiv.symm a))) (p z)
  torsion : ∀ g, data.ad (fromCover (B := B) i g) ∈ data.D.centralizer (p D.η₀)
  base : p (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀) = data.D.left (data.U.ad data.U.ν) data.U.e
  o : Q.L.X
  o' : Q.L.X'
  ho : Q.L.U.source.lift o = 1
  ho' : Q.L.U.target.lift o' = 1
  pin : let E := data.pinning f square (j := i) rfl closed r
        let R := L.matchedRoots r
        ClassDescent.ReadsPinned (P := Q) (j := k) E.orbit E.t E.i E.Q E.Z E.ct R.q.factor
          (R.R.value (R.m.ε * R.m.g)) (R.q.regular R.m.regular) p

namespace LeviReading
variable {D L m} {r : L.RootConditions} (V : LeviReading L D m r)

abbrev pinning := V.data.pinning V.f V.square (j := i) rfl V.closed r

theorem restriction : V.pinning.i.j.character V.pinning.Q V.pinning.Z.cycle = L.target.orbit.χ :=
  V.data.restriction V.f V.square (j := i) rfl V.closed r

include V in
theorem weight : L.weight = Q.L.ω.comp D.intoLevi := by
  rw [V.data.weight V.f V.square]
  apply MonoidHom.ext
  intro z
  have h := DFunLike.congr_fun V.agree (rationalPoints.map i z)
  simp only [intoLevi, MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc] at h ⊢
  exact h.symm

/-- Commutativity of the residual exponential with the covering image
preserves the centralizer condition after the central shift. -/
theorem central (g : Points Ω M.group) : V.data.ad (fromCover (B := B) i g) ∈
    V.data.D.centralizer (V.data.D.left (V.data.ad D.split.shift) (V.p D.η₀)) := by
  have hc := (D.split.commute g).map V.data.ad
  rw [DiagramRegularWeylProof.mem_centralizer_left,
    (V.data.D.mem_centralizer_iff_ad_eq _ _).mp (V.torsion g), mul_assoc, hc.eq, inv_mul_cancel_left]

/-- The pinning is transported by the very element carrying the initial
covering vector to the projection of the given class representative. -/
theorem pinning_point (x : J y) :
    ∃ g : Transporter (Points Ω M.group) (extend Ω M.group X),
      (extend Ω M.group (D.projection.pr (D.x x))).val = g.val • (extend Ω M.group X).val ∧
      V.p (S.source ⟨y,x⟩) = V.pinning.B.left
        ((V.pinning.i.pinAt V.pinning.ct g).ad (V.pinning.i.pinAt V.pinning.ct g).ν)
        (V.pinning.i.pinAt V.pinning.ct g).e := by
  obtain ⟨g, hz, hg⟩ := D.point x
  refine ⟨g, hz, ?_⟩
  have hp : V.pinning.π (V.pinning.i.incl g.val) = V.data.ad (fromCover (B := B) i g.val) :=
    V.data.projection V.f V.square (j := i) rfl V.closed r g.val
  let z := V.data.D.left (V.data.ad D.split.shift) (V.p D.η₀)
  have ho : V.data.D.ad z (V.data.ad (fromCover (B := B) i g.val)) =
      V.data.ad (fromCover (B := B) i g.val) :=
    (V.data.D.mem_centralizer_iff_ad_eq _ _).mp (V.central _)
  rw [← D.source_eq, V.pinning.i.pinAt_point V.pinning.ct g, hp]
  change V.p _ = V.data.D.conj _ (V.data.D.left (V.data.U.ad V.data.U.ν) V.data.U.e)
  rw [← V.base, V.left, V.left, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    hg, D.initialPoint.property, D.split.base, map_mul V.data.ad, map_mul V.data.ad,
    V.data.D.mul_left, V.data.D.mul_left]
  change V.data.D.left _ z = V.data.D.conj (V.data.ad (fromCover (B := B) i g.val))⁻¹
    (V.data.D.left _ z)
  unfold TwistedSpace.conj
  rw [V.data.D.commute, V.data.D.commute, V.data.D.right_eq_left_ad,
    map_inv, ho, inv_inv]
  simp only [map_mul, map_inv, V.data.D.mul_left]

end LeviReading
end Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
