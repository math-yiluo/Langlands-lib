import Langlands.Ngo.Hitchin.DiscFrameOrbit
import Langlands.Ngo.Hitchin.GerbeFrames

/-! # The disc product for a regular gerbe on the complement -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

open FamilyDisc

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

/-- The local vanishing condition on the actual groups on punctured discs. -/
def PunctureSections (J : CommGroupScheme C.left) : Prop :=
  ∀ i : s, ∀ L : FppfTorsor.Fiber (centralizer X J a).toGrp (punctureAt X R s δ i),
    Nonempty (𝟙_ (Over (punctureAt X R s δ i).left) ⟶ L.X)

local notation "j₀" => restrictTorsor X R s δ hs a J
local notation "L₀" => openTorsors X R s δ hs a J
local notation "D₀" => discTorsors X R s δ a J

/-- Glue an open torsor to the trivial disc torsors using sections on the
punctures. This gives essential surjectivity on the open groupoid. -/
theorem restrictTorsor_essSurj (ht : PunctureSections X R s δ a J) : (j₀).EssSurj where
  mem_essImage A := by
    let d := torsors X R s δ hs a J
    let M := d.functor.obj (unit X R a J)
    have e (i : s) : Nonempty (((L₀) i).obj A ⟶ ((D₀) i).obj (M.right i)) := by
      let H := (baseChange (punctureAt X R s δ i).hom).obj (centralizer X J a).toGrp
      have : Flat H.X.hom :=
        inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (punctureAt X R s δ i).hom))
      have : LocallyOfFinitePresentation H.X.hom :=
        inferInstanceAs (LocallyOfFinitePresentation
          (pullback.snd (pullback.snd J.X.hom a.left) (punctureAt X R s δ i).hom))
      let U : FppfTorsor H := ((L₀) i).obj A
      let V : FppfTorsor H := ((D₀) i).obj (M.right i)
      exact ⟨(U.ofSection (ht i U).some).symm ≫ V.ofSection (ht i V).some⟩
    let N : DiscFrames.Patches L₀ D₀ := ⟨A, M.right, fun i => (e i).some⟩
    exact ⟨d.inverse.obj N, ⟨(DiscFrames.away L₀ D₀).mapIso (d.counitIso.app N)⟩⟩

attribute [local instance] TwistBaseChange.action

variable {U : V.left.Opens} {rs : C.left.Opens} (he : E.IsGerbePresentation U)
  (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)

/-- Orbit for the actual gluing and twisting map from the gerbe on the
regular fields and the regular semisimplicity of the open parameter. -/
def gerbePairOrbit : PairOrbit X R s δ hs a χ h P E :=
  regularPairOrbit X R s δ hs a χ h P E (P.regularOver_of_band he.band hu hi)
    (FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _)

/-- The orbit covers every open pair. -/
theorem gerbePairOrbit_essSurj :
    (gerbePairOrbit X R s δ hs a χ h P E he hu hi).orbit.EssSurj :=
  regularPairOrbit_essSurj X R s δ hs a χ h P E (P.regularOver_of_band he.band hu hi)
    (FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _)

include he hu hi in
/-- Local vanishing on the punctures suffices for essential surjectivity
of the product map before taking the diagonal quotient. -/
theorem productMap_essSurj_of_punctures (ht : PunctureSections X R s δ a J) :
    (productMap X R s δ hs a χ h P E).EssSurj := by
  have := restrictTorsor_essSurj X R s δ hs a ht
  have := gerbePairOrbit_essSurj X R s δ hs a χ h P E he hu hi
  exact productMap_essSurj X R s δ hs a χ h P E (gerbePairOrbit X R s δ hs a χ h P E he hu hi)

end Langlands.Ngo.Hitchin.DiscProduct
