import Langlands.Endoscopy.Weighted.PinnedOrdinaryWeight
import Langlands.Endoscopy.Weighted.OrdinaryIndex
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof

/-! # Matching a Lie orbit factor with ordinary labels by coroot lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Representation Multiplicative
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LieOrbitFactor
open GroupScheme GroupScheme.TorusPointsTensorGalois GeometricLie RationalLie Nonstandard
open StableOrbit TwistedConjugacy LocalDuality
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {X : Fixed (SeparableClosure F) M}
  (D : LieOrbitFactor (Points (SeparableClosure F) M) X
    (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))
  (B : LieClassPoints (Points (SeparableClosure F) M) X)
  (d : TorusH1 F (SeparableClosure F) T ≃* TorusClasses F (SeparableClosure F) T)

local notation "Ω" => SeparableClosure F
local notation "G₀" => Points Ω M
local notation "ρ₀" => torusAction F Ω T
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The positive cocharacter class in the coordinates of the orbit factor. -/
def torusIndex (c : RationalClasses G₀ X) : Coinvariants ρ₀ :=
  (d (D.classOf (B.repr c))).toAdd.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transporterWeight_lift (κ : fixedDual ρ₀) (c : RationalClasses G₀ X)
    (y : cocharacterLattice (baseChanged F Ω T))
    (hy : Coinvariants.mk ρ₀ y = D.torusIndex B d c) :
    transporterWeight D.h D.e D.he d κ (B.repr c) = (κ.val (ofAdd y) : ℂ) := by
  change (onCoinvariants ρ₀ κ (ofAdd (D.torusIndex B d c)) : ℂ) = _
  rw [← hy]
  rfl

/-- A geometric realization of the stabilizer at the chosen rational
origin and of its coroots in the common lattice. -/
structure GeometricLattice where
  J : BasedDatum.{0,0,0}
  S : Set J.I
  e : J.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F Ω T)
  x : Space M
  hx : X = extend Ω M x
  j : T.toGrp ⟶ M
  hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j
  hm : IsMaximalTorus j
  he : HEq D.e (centralizerEquiv Ω M x j hj)
  qs : IsQuasiSplit M
  I : Type
  P : RootDatum I (characterLattice (baseChanged F Ω T)) (cocharacterLattice (baseChanged F Ω T))
  datum : IsGeometricDatum F Ω T M qs.isConnectedReductive j P
  coroot : e '' (J.datum.coroot '' S) = Set.range P.coroot

namespace GeometricLattice
variable {D} (A : D.GeometricLattice)

abbrev lattice := Submodule.span ℤ (A.J.datum.coroot '' A.S)

def projection := (Coinvariants.mk ρ₀).comp A.e.toLinearMap

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

theorem kernel (ht : IsTorus T.toGrp) (hd : IsTorusClassMap F Ω T d) :
    IsOrdinaryIndex A.lattice A.projection (D.torusIndex B d) := by
  obtain ⟨J, S, e, x, hx, j, hj, hm, he, qs, I, P, datum, coroot⟩ := A
  subst X
  obtain ⟨h, f, hf, χ, b⟩ := D
  change HEq f (centralizerEquiv Ω M x j hj) at he
  have he' := eq_of_heq he
  subst f
  exact isOrdinaryIndex ordinaryKernel M qs x T ht j hj hm P datum d hd B S e coroot

/-- The ordinary labels and their evaluations on the common coroot
lattice. The two centralizer tori may have different realizations. -/
structure Labels {C : Type*} (χ : C → ℂ) (κ : fixedDual ρ₀) where
  U : CommGroupScheme (Spec (CommRingCat.of F))
  e : A.J.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F Ω U)
  action : Set.range (cocharacterAction ρ₀ A.e) =
    Set.range (cocharacterAction (torusAction F Ω U) e)
  index : C → Coinvariants (torusAction F Ω U)
  kernel : IsOrdinaryIndex A.lattice ((Coinvariants.mk (torusAction F Ω U)).comp e.toLinearMap) index
  evaluation : ∀ c y, y ∈ A.lattice → Coinvariants.mk (torusAction F Ω U) (e y) = index c →
    χ c = ((κ⁻¹).val (ofAdd (A.e y)) : ℂ)

namespace Labels
variable {A} {C : Type*} {χ : C → ℂ} {κ : fixedDual (torusAction F (SeparableClosure F) T)}
  (L : A.Labels χ κ) (ht : IsTorus T.toGrp) (hd : IsTorusClassMap F (SeparableClosure F) T d)

include L ht hd in
theorem match_classes : ∃ e : RationalClasses G₀ X ≃ C, ∀ c y,
    A.projection y = D.torusIndex B d c ↔
      Coinvariants.mk (torusAction F Ω L.U) (L.e y) = L.index (e c) :=
  (A.kernel B d ht hd).equiv L.kernel (coinvariants_eq_iff_of_range _ _ _ _ L.action)

def classes := (L.match_classes B d ht hd).choose

theorem weight (c : RationalClasses G₀ X) :
    χ (L.classes B d ht hd c) = transporterWeight D.h D.e D.he d κ⁻¹ (B.repr c) := by
  obtain ⟨y, hy, he⟩ := (A.kernel B d ht hd).exists_lift c
  exact (L.evaluation _ y hy (((L.match_classes B d ht hd).choose_spec c y).mp he)).trans
    (D.transporterWeight_lift B d κ⁻¹ c (A.e y) he).symm

end Labels
end GeometricLattice
end Langlands.Endoscopy.Weighted.LieOrbitFactor
