import Langlands.Endoscopy.Weighted.OrdinaryCompactLevels
import Langlands.Endoscopy.Weighted.RationalOrbitMass

/-! # Twisted mass with ordinary local orbit labels -/

noncomputable section
universe u v w a b c r
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.OrdinaryPlace
open LangSubgroup LangSubgroup.IndexedOrbits GroupoidCardinality Ngo.Nonstandard BaseChange.Unitary

section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (P : OrdinaryPlace F)

private local instance : Smooth P.C.B.group.X.hom := P.C.smooth
private local instance : ConnectedSpace (integralSpecialFibre F P.C.B.group).X.left :=
  P.C.special.connectedSpace

theorem ambient_bijective : Function.Bijective P.subgroup.frob :=
  (rationalConjugate F (CompletedField F) P.C.G
    (completedFieldAut F (P.Fr.restrictNormal (inertiaFixedField F)))).bijective

theorem ambient_reflects (g : P.ambient) : P.subgroup.frob g ∈ P.subgroup.integral →
    g ∈ P.subgroup.integral :=
  (CompletedLie.completed_integral_iff P.C.B P.Fr P.geometric g).mp

end Local

variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i)) (n : V → ℕ)

/-- The completed Frobenius with cyclic shift acts bijectively on the
geometric integral coset space. -/
theorem coset_bijective : Function.Bijective
    (restricted (fun i => (P i).subgroup.cycle (n i))).frobCoset :=
  restricted_frobCoset_bijective _
    (fun i => (P i).subgroup.cycle_bijective (n i) (P i).ambient_bijective)
    (fun i => (P i).subgroup.cycle_reflects (n i) (P i).ambient_reflects)

variable (A : FrobeniusCentralizer (family (cyclic P n)).center)
  (hA : A.boundary.ker = fixed P n)

/-- Rational adelic coordinates on the fixed points of the cyclic centralizer. -/
def presentation : A.FixedPresentation (adeles P) where
  incl := extension P n
  injective := extension_injective P n
  image := (extension_range P n).trans hA.symm

local notation "E₀" => presentation P n A hA

variable (hs : ∀ i, (P i).U.Standard) {Λ : Type r} (D : (family (cyclic P n)).DegreeCut A Λ)
  (j : (family (cyclic P n)).center) (hp : Function.Bijective A.principalFrob)
  (hj : j ∈ A.zeroDegree) [hker : Finite A.coinvariantMap.ker]
  [hI : Finite ((family (cyclic P n)).Index A j)] [hD : Finite (D.truncation j).Index]

/-- Once the finite set contains the exceptional places, the mass is given
by the same rational class factor and ordinary local labels for every enlargement. -/
theorem mass (h : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level)
    (hk : compactAdeles P ≤ (E₀).degreeZero)
    (hc : ((E₀).principal ⊔ compactAdeles P).relIndex (E₀).degreeZero ≠ 0)
    (hu : Nat.card ↥((E₀).principal ⊓ compactAdeles P) ≠ 0) :
    ∃ Z : Finset V, ∀ Z' : Finset V, Z ⊆ Z' →
      Finite (D.LabelledHits j Z' (fun i => (P i).labels (hs i))) ∧
      ∃ hf : IsFinite (Endofunctor.IsoAlgebra (D.twist j hp (coset_bijective P n) hj).functor),
        stableCard hf = ((E₀).rationalQuotient (compactAdeles P) hk hc hu).factor *
          Nat.card (D.LabelledHits j Z' (fun i => (P i).labels (hs i))) :=
  (@levels V F _ _ _ _ P n hs h A j hI).imp fun _ hZ Z' hZ' =>
    @OrbitFamily.DegreeCut.rational_mass V _ _ _ _ _ _ _ A Λ D j (cycleLevel P n) Z'
      (hZ Z' hZ') (fun i => (P i).labels (hs i)) (label P n hs) hker hD hp
      (coset_bijective P n) hj (adeles P) _ E₀ (compactAdeles P) hk hc hu (compact_image P n)

end Langlands.Endoscopy.Weighted.OrdinaryPlace
