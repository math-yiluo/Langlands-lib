import Langlands.Ngo.Hitchin.NeutralTorusChart

/-! # Transport of regular torus charts to the relative identity component -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Hitchin

/-- A residue fibre over the given open is a field pullback of the restriction. -/
private lemma connectedFiber_of_mem {Y S : Scheme.{u}} (f : Y ⟶ S) (U : S.Opens)
    [GeometricallyConnected (f ∣_ U)] (s : S) (hs : s ∈ U) :
    ConnectedSpace (f.fiber s) := by
  have hr : Set.range (S.fromSpecResidueField s) ⊆ Set.range U.ι := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hs
  let b := IsOpenImmersion.lift U.ι (S.fromSpecResidueField s) hr
  have hb : b ≫ U.ι = S.fromSpecResidueField s := IsOpenImmersion.lift_fac _ _ _
  have hp : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (b ≫ U.ι) := by
    rw [hb]
    exact IsPullback.of_hasPullback _ _
  exact GeometricallyConnected.geometrically_connectedSpace (f := f ∣_ U) b _ _
    (hp.of_right' (isPullback_morphismRestrict f U).flip)

/-- The fibre criterion for membership is automatic on any test over the open. -/
private lemma bijective_neutral_sections {S : Scheme.{u}} {G G' : GroupScheme S}
    {i : G' ⟶ G} (hi : IsRelativeIdentityComponent G i) (U : S.Opens)
    [GeometricallyConnected (G.X.hom ∣_ U)] (V : Over S) (hV : Set.range V.hom ⊆ U) :
    Function.Bijective (fun g : V ⟶ G'.X => g ≫ i.hom.hom) := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  refine ⟨fun _ _ h => (cancel_mono i.hom.hom).mp h, fun g => (hi.factors_iff V g).mpr ?_⟩
  intro s y hy
  obtain ⟨z, -⟩ := hy
  have hs : s ∈ U := hV ⟨_, (V.hom.fiberHomeo s z).property⟩
  let : ConnectedSpace (RelativeIdentityComponent.residueFiber G s).X.left :=
    connectedFiber_of_mem G.X.hom U s hs
  change y ∈ connectedComponent _
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

/-- Over the regular open the inclusion is bijective on sections, and
precomposing the chart with this bijection gives the unique compatible chart. -/
theorem neutralTorusChart : NeutralTorusChartStatement.{u,v} := by
  intro B X C rs J J' _ hconn i hi
  have h := bijective_neutral_sections hi rs
  refine ⟨h, ?_⟩
  intro T π P M _ H
  let e (V : Over C.left) (hV : Set.range V.hom ⊆ rs) : (V ⟶ J'.X) ≃* (V ⟶ J.X) :=
    MulEquiv.ofBijective ((yonedaGrp.map (CommGroupScheme.groupHom i)).app (op V)).hom (h V hV)
  refine ⟨{ ev := fun {V} E => (e V E.regular).trans (H.ev E)
            natural := ?_ }, fun _ _ => rfl, ?_⟩
  · intro V W E f g χ
    change H.ev (E.restrict f) ((f ≫ g) ≫ (CommGroupScheme.groupHom i).hom.hom) _ = _
    rw [Category.assoc]
    exact H.natural E f (g ≫ (CommGroupScheme.groupHom i).hom.hom) χ
  · rintro ⟨ev, nat⟩ hcompat
    congr 1
    funext V E
    exact MulEquiv.ext fun g => (hcompat E g).symm

end Langlands.Ngo.Hitchin
