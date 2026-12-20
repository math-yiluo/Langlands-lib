import Langlands.Ngo.Local.AuxiliaryComponentMap
import Langlands.Ngo.Local.TameCentreImageProof
import Langlands.GroupScheme.Loop.NeutralComponentsProof

/-! # Compatibility of the geometric auxiliary map with cameral classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t r

/-- The class of a point after restriction on characters is induced by the
cocharacter embedding, for compatible tame coordinates. -/
theorem auxiliaryCameralClass {K : Type v} {L : Type r} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    (hc : ∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g))
    {a : Multiplicative D.X →* Lˣ} {a₁ : Multiplicative (auxiliary D).X →* Lˣ}
    {m : Multiplicative (cocharacterRep D π).Coinvariants}
    {m₁ : Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants}
    (he : a₁ = a.comp (Endoscopy.ConnectedCentreDatum.restrict D).toAddMonoidHom.toMultiplicative)
    (h : HasCameralClass D θ π a m)
    (h₁ : HasCameralClass (auxiliary D) θ (auxiliaryWeyl D π) a₁ m₁) :
    m₁ = ofAdd (coinvariantMap D π m.toAdd) := by
  subst a₁
  obtain ⟨c, ζ, g, hζ, hg⟩ := hc
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D π) m.toAdd
  obtain ⟨hv, ha⟩ := (h c ζ g hζ hg y).mp (congrArg ofAdd hy.symm)
  rw [← hy, coinvariantMap_mk]
  apply (h₁ c ζ g hζ hg (embed D y)).mpr
  constructor
  · intro b
    change (tameOrder c (a (ofAdd (restrict D b)))).toAdd =
      D.datum.toLinearMap (restrict D (cyclicSum (weylEquiv D (π g)).val.weightMap
        (Module.finrank (LaurentSeries K) L) b)) y
    erw [restrict_cyclicSum]
    exact hv (restrict D b)
  · intro b hb
    change tameLeading c (a (ofAdd (restrict D b))) =
      ζ ^ D.datum.toLinearMap (restrict D (cyclicWeight (weylEquiv D (π g)).val.weightMap
        (Module.finrank (LaurentSeries K) L) b)) y
    erw [restrict_cyclicWeight]
    apply ha (restrict D b)
    erw [← restrict_cyclicSum]
    exact (congrArg (restrict D) hb).trans (map_zero _)

set_option maxHeartbeats 800000 in
theorem auxiliaryComponentMap : AuxiliaryComponentMapStatement.{u,v,t,r} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π hc ht N G _ _ _ _ _ _ i P Q' A Z Y
    _ _ p hp hpApp b b₁ e e₁ he h h₁
  let : TopologicalSpace Z := P.geometricTopology
  let : TopologicalSpace Y := Q'.geometricTopology
  have hm : ∀ z, e₁ (componentMap p hp z) =
      ofAdd (coinvariantMap D π (e z).toAdd) := by
    intro z
    obtain ⟨w, rfl⟩ := (componentGroup_spec.{_,0} Z).1 z
    obtain ⟨x, rfl⟩ := picardLoop_surjective N ht w
    change e₁ (componentProjection Y (p (picardLoop ht N A x))) = _
    rw [hpApp]
    have hi : (mapGroupOfTwists ht i).app A (picardLoop ht N A x) =
        picardLoop ht G A (targetLoop i x) := extendClass_ofLoop ht i (A := A) x
    rw [hi]
    exact auxiliaryCameralClass D θ π hc (he x) (h x) (h₁ (targetLoop i x))
  refine ⟨hm, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(e z).toAdd, congrArg toAdd (hm z).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := e.surjective (ofAdd x)
    refine ⟨z, e₁.injective ?_⟩
    rw [hm, hz]
    exact congrArg ofAdd hx

end Langlands.Ngo.Local
