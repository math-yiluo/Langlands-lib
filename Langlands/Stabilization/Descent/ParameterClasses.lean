import Langlands.Stabilization.Descent.ParameterPairs
import Langlands.Stabilization.Descent.StableCorrespondence

/-! # Ordinary prenorms and the injection of semisimple stable orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters StableCorrespondence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

/-- The same group and twisting automorphism in the orbit convention. -/
def space (hG : IsConnectedReductive G) (θ : G ≅ G) : Space F := ⟨G, hG, θ⟩

/-- The class of a rational semisimple point, represented as its stable orbit. -/
def orbitClass {S : Space F} (a : S.Point) : ↥S.Class :=
  ⟨S.orbit a, Set.mem_range_self a⟩

/-- The stable-class injection with both of its representative formulas.
The last two fields require the two hypotheses of VII.1.3. -/
structure ClassComparison (hG : IsConnectedReductive G) (C : Comparison M) where
  point : MW.Semisimple θ ≃ (space hG θ).Point
  point_val : ∀ r, (point r).val = r.val
  classes : MW.StableClasses hG θ ≃ ↥(space hG θ).Class
  classes_mk : ∀ r, classes (MW.cls hG r) = orbitClass (point r)
  chiDesc : ↥(space hG θ).Class ↪ Stab M.coords
  ordinary : ∀ c, C.phi (chiOrd hG A D c) = chiDesc (classes c)
  associated : ∀ (r : MW.Semisimple θ) (X : LPair D), X.IsPrenorm r.val →
    ∀ p : MW.Parameter A D, MW.Associated X p →
      chiDesc (orbitClass (point r)) = (C.pair p.val).classOf
  compute : ∀ (r : MW.Semisimple θ) x (p : MW.Parameter A D), Readout r x p →
    chiDesc (orbitClass (point r)) = (C.pair p.val).classOf
  choices : ∀ (r s : MW.Semisimple θ) x y (p q : MW.Parameter A D),
    Readout r x p → Readout s y q →
      (StablyConjugate hG θ r.val s.val ↔ Related (C.pair p.val) (C.pair q.val))
  image : ∀ z, z ∈ Set.range chiDesc ↔ C.phi.symm z ∈ Set.range (chiOrd hG A D)
  realizes : IsQuasiSplit G → MW.InnerTwist θ → ∀ p : MW.Parameter A D,
    ∃ r : MW.Semisimple θ, MW.Realizes p r ∧
      chiDesc (orbitClass (point r)) = (C.pair p.val).classOf
  bijective : IsQuasiSplit G → MW.InnerTwist θ → Function.Bijective chiDesc

/-- Comparison of the two stable-class maps for every model of the common chart. -/
def ParameterClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {θ : G ≅ G} {A : MW.Frame L} {D : TwistedInnerForm θ L}
    {M : Model A D} (C : Comparison M), Nonempty (ClassComparison hG C)

end Langlands.Stabilization.Descent.PrenormParameters
