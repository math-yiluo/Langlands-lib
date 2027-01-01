import Langlands.Endoscopy.MW.PinnedWeyl
import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.Geometry.Building.KPApartmentCoefficientChart
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # From lifts of reflections to fixed normalizer representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.Geometry.Building.ChevalleyWeylAlignment

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

set_option backward.isDefEq.respectTransparency false

namespace PinnedWeyl
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {p : SplitPinning G}

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced
private local instance : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
  SplitExistence.ChevalleyData.isTorsionFree_weight p.rootDatum
private local instance : Fintype p.rootIndex := Fintype.ofFinite _

private theorem fixedRep (P : SplitPinning G) (a : P.Iso P) (v : P.rootDatum.weylGroup)
    (h : Commute a.indexEquiv v.val.indexEquiv) : ∃ n : normalizerPoints P.inclusion,
      rationalPoints.map a.groupIso.hom n.val = n.val ∧
      weylAction P.inclusion n = v.val.weightEquiv := by
  let w : weylPerms P.base := ⟨v.val.indexEquiv, P.indexEquiv_mem_weylPerms v.property⟩
  let n := pinnedWeylRepresentative P w
  refine ⟨n, a.pinnedWeylRepresentative_map w ?_, ?_⟩
  · change a.indexEquiv * v.val.indexEquiv * a.indexEquiv⁻¹ = v.val.indexEquiv
    rw [h.eq, mul_inv_cancel_right]
  have hv : v.val.weightEquiv ∈ (weylAction P.inclusion).range := by
    change v.val.weightEquiv ∈ weylImage P.inclusion
    rw [(weylGroup k G P.isConnectedReductive P.torus P.isSplitTorus P.inclusion P.isMaximalTorus
      P.rootIndex P.rootDatum P.isRootDatum).1]
    exact ⟨v.val, v.property, rfl⟩
  obtain ⟨m, hm⟩ := MonoidHom.mem_range.mp hv
  have hp : P.normalizerRootIndexPerm m = P.normalizerRootIndexPerm n := by
    rw [SplitPinning.normalizerRootIndexPerm_pinnedWeylRepresentative]
    ext j
    apply P.rootDatum.root.injective
    rw [SplitPinning.root_normalizerRootIndexPerm, hm]
    exact v.val.root_weightMap_apply P.rootDatum P.rootDatum j
  have hmn := weylAction_eq_one_of_mem_centralizerPoints P.inclusion (n := m⁻¹ * n)
    (SplitPinning.inv_mul_mem_centralizerPoints hp)
  rw [map_mul, map_inv, hm, inv_mul_eq_one] at hmn
  exact hmn.symm

private theorem lift (P : SplitPinning G) (Q : SplitPinning H) (a : P.Iso P)
    (f : characterLattice Q.torus →+ characterLattice P.torus)
    (h : LiftsReflections P Q a f) : LiftsWeyl P Q a f := by
  rintro ⟨w, hw⟩
  change ∃ n : normalizerPoints P.inclusion, rationalPoints.map a.groupIso.hom n.val = n.val ∧
    ∀ χ, weylAction P.inclusion n (f χ) = f (w.weightEquiv χ)
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    obtain ⟨v, hv, hj⟩ := h j
    obtain ⟨n, hn, he⟩ := fixedRep P a v hv
    refine ⟨n, hn, fun χ => ?_⟩
    rw [he, RootPairing.Equiv.reflection_weightEquiv, hj]
  | one =>
    refine ⟨1, map_one _, fun χ => ?_⟩
    rw [map_one]
    rfl
  | mul x y _ _ ihx ihy =>
    obtain ⟨n, hn, hx⟩ := ihx
    obtain ⟨m, hm, hy⟩ := ihy
    refine ⟨n * m, by rw [Subgroup.coe_mul, map_mul, hn, hm], fun χ => ?_⟩
    rw [map_mul, LinearEquiv.mul_apply, hy, hx]
    rfl

omit [IsAffineHom G.X.hom] in
private theorem rightConj {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (n : normalizerPoints i) (t : rationalPoints T.toGrp) :
    n.val⁻¹ * rationalPoints.map i t * n.val = rationalPoints.map i
      (rationalPoints.map (CommGroupScheme.groupHom (normalizingAut i n).inv) t) := by
  have hn := (isNormalizingPoint_normalizingAut i n).inv
  rw [IsNormalizingPoint, Iso.symm_hom] at hn
  rw [rationalPoints.map_apply i (rationalPoints.map _ _), rationalPoints.map_apply,
    rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ← hn,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_rationalPoint, inv_inv]

omit [IsAffineHom G.X.hom] in
private theorem fixesOrigin {α : G ≅ G} {e x : rationalPoints G}
    (h : rationalPoints.map (adjointAt α e).hom x = x) : (rationalTwist α).conj x e = e := by
  rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, constantPoint_rationalPoint] at h
  change x⁻¹ * e * (x ≫ α.hom.hom.hom) = e
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp h, inv_mul_cancel_left]

private theorem compatibility [CharZero k] [IsAlgClosed k] {α : G ≅ G} {θ : H ≅ H}
    (N : NormChart α θ)
    (h : LiftsReflections N.P N.Q N.a (characterLattice.comapHom (CommGroupScheme.groupHom N.ξ))) :
    N.WeylCompatibility := by
  intro y hy hy'
  have hmem : y ∈ normalizerPoints N.Q.inclusion := by
    apply Langlands.Geometry.Building.mem_normalizerPoints_of_conj N.Q.isConnectedReductive
      N.Q.inclusion ⟨N.Q.isSplitTorus, N.Q.isMaximalTorus.2.1⟩ y
    · intro t
      obtain ⟨s, hs⟩ := hy' t
      exact ⟨s, hs.symm⟩
    · intro t
      obtain ⟨s, hs⟩ := hy t
      exact ⟨s, hs.symm⟩
  let m : normalizerPoints N.Q.inclusion := ⟨y, hmem⟩
  obtain ⟨w, hw, he⟩ : weylAction N.Q.inclusion m ∈
      Subgroup.map (RootPairing.Equiv.weightHom N.Q.rootDatum) N.Q.rootDatum.weylGroup := by
    rw [← (weylGroup k H N.Q.isConnectedReductive N.Q.torus N.Q.isSplitTorus N.Q.inclusion
      N.Q.isMaximalTorus N.Q.rootIndex N.Q.rootDatum N.Q.isRootDatum).1]
    exact MonoidHom.mem_range.mpr ⟨m, rfl⟩
  obtain ⟨n, hn, hnw⟩ := lift N.P N.Q N.a _ h ⟨w, hw⟩
  have hs : (normalizingAut N.P.inclusion n).inv ≫ N.ξ =
      N.ξ ≫ (normalizingAut N.Q.inclusion m).inv := by
    apply N.Q.isSplitTorus.hom_ext_of_characters
    intro χ
    rw [Category.assoc, Category.assoc]
    change w.weightEquiv = weylAction N.Q.inclusion m at he
    rw [← weylAction_apply N.Q.inclusion m, ← he]
    exact hnw χ
  rw [N.pinned] at hn
  refine ⟨n.val, fixesOrigin hn, fun t => ⟨_, rightConj N.P.inclusion n t, ?_⟩⟩
  refine (rightConj N.Q.inclusion m (N.ξPoints t)).trans ?_
  apply congrArg N.targetT
  have hcomp := congrArg CommGroupScheme.groupHom hs
  change CommGroupScheme.groupHom _ ≫ CommGroupScheme.groupHom N.ξ =
    CommGroupScheme.groupHom N.ξ ≫ CommGroupScheme.groupHom _ at hcomp
  simp only [NormChart.ξPoints, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    hcomp]

end PinnedWeyl

/-- Fixed representatives and the reflection criterion for a norm chart. -/
theorem pinnedWeyl : PinnedWeylStatement.{u} := by
  intro k _ _ _ G H _ _
  exact ⟨PinnedWeyl.fixedRep, PinnedWeyl.lift, PinnedWeyl.compatibility⟩

end Langlands.Endoscopy.MW
