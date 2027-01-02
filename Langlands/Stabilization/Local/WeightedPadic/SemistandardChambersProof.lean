import Langlands.Stabilization.Local.WeightedPadic.SemistandardChambers
import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceChartsProof
import Langlands.Stabilization.Local.WeightedPadic.NestedApartmentProof
import Langlands.Stabilization.Local.WeightedPadic.RationalChambersProof
import Langlands.Stabilization.Local.WeightedPadic.DescentGeometryReductionProof

/-! # A common chamber system and its semistandard refinements -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private DescentGeometryReduction.mem_inner from
  Langlands.Stabilization.Local.WeightedPadic.DescentGeometryReductionProof

universe v w
namespace SemistandardChambers
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P : SourceLevi X N} {R R' : Finset B} {a b : Submodule ℝ B}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
  {t : T.toGrp ⟶ M.G} {f g : B →ₗ[ℝ] V T}

/-- On the old flat the two coordinate maps give the same root evaluations. -/
private theorem signs (hR : ApartmentRootImage i f R) (hR' : ApartmentRootImage i g R')
    (he : R' = R) (hfg : ∀ x ∈ b, f x = g x) (S : ↥(parabolics R b))
    {ζ : cocharacterLattice T} (hs : RealizesRootSet i f S.val ζ) :
    RealizesRootSet i g S.val ζ := by
  subst R'
  obtain ⟨x, hx, hx'⟩ := mem_parabolics_iff.mp S.property
  intro χ hχ
  rw [hs χ hχ, hx', mem_posSet, mem_posSet, and_iff_right ((hR _).mpr ⟨χ, hχ, rfl⟩),
    and_iff_right ((hR' _).mpr ⟨χ, hχ, rfl⟩), inner_apartmentRoot, inner_apartmentRoot, hfg x hx.1]

private theorem intersection (hr : RadicalProduct P L Q) :
    Q.L.chart.U.map L.L.chart.i.toMonoidHom =
      P.L.chart.U ⊓ (rationalPoints.map (L.L.levi ≫ L.L.incl)).range := by
  have he : L.L.chart.i.toMonoidHom = rationalPoints.map (L.L.levi ≫ L.L.incl) :=
    MonoidHom.ext L.L.points
  rw [← he]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(DescentGeometryReduction.mem_inner hr v).mpr hv, v, rfl⟩
  · rintro ⟨hx, v, rfl⟩
    exact ⟨v, (DescentGeometryReduction.mem_inner hr v).mp hx, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem assemble (hi : IsMaximalSplitTorus i) (ht : t ≫ L.L.levi ≫ L.L.incl = i)
    (htm : IsMaximalSplitTorus t) (hR : ApartmentRootImage i f R') (he : R' = R)
    (C : RationalChambers L e R b) (A : RationalChambers P d R' a)
    (hc : SameComposite P L Q) (hr : RadicalProduct P L Q) (hle : b ≤ a)
    (hh : ∀ m, C.realize (e ((Weighted.twistedHeight M.α).height (Q.L.chart.i m))).val =
      b.orthogonalProjectionOnto (A.realize (d ((Weighted.twistedHeight N.α).height m)).val).val)
    (hk : (A.chart A.A.base).L.chart.K = (C.chart C.A.base).L.chart.K)
    (ζ : ↥(parabolics R b) → cocharacterLattice T) (ξ : ↥(parabolics R' a) → cocharacterLattice T)
    (hs : ∀ S, RealizesRootSet i f S.val (ζ S)) (hp : ∀ V, RealizesRootSet i f V.val (ξ V))
    (hL : (Dynamic.centralizer (CommGroupScheme.groupHom (ζ C.A.base) ≫ i)).IsRepresentedBy
      (L.L.levi ≫ L.L.incl))
    (hC : ∀ S, (C.chart S).L.chart.U = (Dynamic.unipotent (CommGroupScheme.groupHom (ζ S) ≫ i)).rationalPoints)
    (hA : ∀ V, (A.chart V).L.chart.U = (Dynamic.unipotent (CommGroupScheme.groupHom (ξ V) ≫ i)).rationalPoints)
    (hface : ∀ S ∈ faces R' a, Nonempty (RationalFaceCharts A (apartmentRootGroups i f) S)) :
    Nonempty (RationalRefinement C Q d) := by
  subst R'
  have hco := (show (C.chart C.A.base).L.chart.U = L.L.chart.U from C.baseRadical).symm.trans (hC _)
  have hfi := (show (A.chart A.A.base).L.chart.U = P.L.chart.U from A.baseRadical).symm.trans (hA _)
  have hu : L.L.chart.U ≤ P.L.chart.U := by
    intro x hx
    exact (hr x).mpr ⟨x, hx, 1, Q.L.chart.U.one_mem, by rw [map_one, mul_one]⟩
  rw [hco, hfi] at hu
  refine ⟨{
    a := a
    le := hle
    P := P
    composite := hc
    A := A
    height := fun m => congrArg Subtype.val (hh m)
    compact := hk
    extendsBase := ?_
    V := apartmentRootGroups i f
    coarse := fun S => (hC S).trans (apartmentRadicals X.D.reductive hi hR (hs S)).1
    fine := fun V => (hA V).trans (apartmentRadicals X.D.reductive hi hR (hp V)).1
    inducing := ?_
    charts := hface }⟩
  · intro r hr'
    have hrR : r ∈ R := by
      obtain ⟨x, _, hx⟩ := mem_parabolics_iff.mp C.A.base.property
      rw [hx] at hr'
      exact (mem_posSet.mp hr').1
    obtain ⟨χ, hχ, rfl⟩ := (hR r).mp hrR
    rw [← (hs _).mem_radicalRootSet X.D.reductive hi hχ] at hr'
    rw [← (hp _).mem_radicalRootSet X.D.reductive hi hχ]
    exact ⟨hχ, hr'.2.trans hu⟩
  · rw [intersection hr, hfi]
    exact ((apartmentRadicals X.D.reductive hi hR (hp A.A.base)).2
      (hs C.A.base) M.D.reductive htm ht hL).2

end SemistandardChambers

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Fix the ambient metric, torus coordinates and compact once. For each
inducing Levi align its fixed apartment and construct the refinement. -/
theorem semistandardChambers : SemistandardChambersStatement.{v,w} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e hΛ _ H
  obtain ⟨A⟩ := (apartmentAlignment M.α M.D.reductive H.i H.maximal).1
  obtain ⟨hi, ⟨A', ha, _⟩, _⟩ := leviApartmentExtension L.L H.i H.maximal A
  let i := H.i ≫ L.L.levi ≫ L.L.incl
  obtain ⟨n, ⟨D⟩⟩ := rationalApartmentMetric X.α X.D.reductive X.D.finiteOrder i hi
  obtain ⟨k, hU⟩ := rationalFixedApartment D A'
  rw [ha] at hU
  obtain ⟨U⟩ := hU
  obtain ⟨C⟩ := apartmentChamberGeometry L H.i H.maximal rfl A D U
  obtain ⟨K, hK, hLevi⟩ := semistandardCompact X.D.reductive i hi
  let G := C.geometry.system hK hLevi
  refine ⟨k, U.R, apartmentCenter H.i U.f, G.toRationalChambers e hΛ, ?_⟩
  rintro N Q ⟨s, hs⟩ D' _ _ Γ d hΓ
  have hm : IsMaximalSplitTorus s := IsMaximalSplitTorus.of_comp Q.L.leviClosed
    (by rw [hs]; exact H.maximal)
  obtain ⟨P, hc, hr, _⟩ := compositeSourceLevi L Q K hK.maximal.1 hK.maximal.2.1 hK.factor
  have hsi : s ≫ P.L.levi ≫ P.L.incl = i := by rw [hc.1, ← Category.assoc, hs]
  obtain ⟨B⟩ := (apartmentAlignment N.α N.D.reductive s hm).1
  obtain ⟨W, hR, hfg, hle, hproj⟩ := nestedApartment L Q A B U C hm hs
  obtain ⟨J⟩ := apartmentChamberGeometry P s hm hsi B D W
  let G' := J.geometry.system hK hLevi
  let C' := G'.toRationalChambers d hΓ
  have hK' : (C'.chart C'.A.base).L.chart.K = K := G'.toRationalChambers_K d hΓ _
  have hsign := fun S => SemistandardChambers.signs C.projected.image J.projected.image hR hfg
    S (C.geometry.signs S)
  refine SemistandardChambers.assemble hi C.projected.ambient H.maximal J.projected.image hR
    (G.toRationalChambers e hΛ) C' hc hr hle ?_ ?_ C.geometry.ξ J.geometry.ξ hsign J.geometry.signs
    (C.centralizer _) ?_ ?_ (apartmentFaceCharts J hK hLevi C' hK' (G'.toRationalChambers_height d hΓ))
  · intro m
    exact (G.toRationalChambers_height e hΛ _).trans ((hproj J m).trans
      (congrArg (fun x => (apartmentCenter H.i U.f).orthogonalProjectionOnto x.val)
        (G'.toRationalChambers_height d hΓ m).symm))
  · exact hK'.trans (G.toRationalChambers_K e hΛ _).symm
  · exact fun S => (G.toRationalChambers_U e hΛ S).trans (C.dynamic S).points
  · exact fun V => (G'.toRationalChambers_U d hΓ V).trans (J.dynamic V).points

end Langlands.Stabilization.Local.WeightedPadic
