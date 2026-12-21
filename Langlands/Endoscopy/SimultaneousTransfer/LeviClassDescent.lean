import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.FieldPoints
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.MaximalFieldIso
import Langlands.GroupScheme.Torus.MultiplicativeTypeCharacterizationProof
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Dynamic.FlagQuotientProof
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
namespace LeviDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M}

local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "up" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

/-- Over an algebraically closed field, a preserved geometric Borel pair can be
viewed over the field itself by pulling back along the inverse field map. -/
private theorem preservedPair [IsAlgClosed F] {p : rationalPoints G}
    (h : TwistedSemisimple α p) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of F))) (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (i : B ⟶ G) (j : T.toGrp ⟶ G), IsBorelPair i j ∧ ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
      i ≫ (adjointAt α p).hom = e.hom ≫ i ∧ j ≫ (adjointAt α p).hom = d.hom ≫ j := by
  obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, e, d, he, hd⟩ := h
  have hb : Function.Bijective (algebraMap F Ω) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let a := (RingEquiv.ofBijective (algebraMap F Ω) hb).symm
  let c := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hc : c ≫ toAlgebraicClosure F = 𝟙 _ := specMap_symm_comp_specMap _ hb
  let R := GroupScheme.baseChange c
  let t := baseChangeRetractionIso hc G
  have ht : t.hom ≫ (adjointAt α p).hom = R.map ((bc).mapIso (adjointAt α p)).hom ≫ t.hom :=
    (baseChangeRetractionIso_hom_naturality hc _).symm
  refine ⟨R.obj B, (CommGroupScheme.baseChange c).obj T, R.map i ≫ t.hom, R.map j ≫ t.hom,
    ⟨(hi.baseChange_of_bijective a.toRingHom a.bijective).comp_iso t,
     (hj.baseChange_fieldIso a).comp_iso t, R.map f, ?_⟩, R.mapIso e, R.mapIso d, ?_, ?_⟩
  · rw [← Category.assoc, ← R.map_comp, hf]
  · rw [Category.assoc, ht, ← Category.assoc, ← R.map_comp, he, R.map_comp,
      Category.assoc, Functor.mapIso_hom]
  · rw [Category.assoc, ht, ← Category.assoc, ← R.map_comp, hd, R.map_comp,
      Category.assoc, Functor.mapIso_hom]

private theorem fixed_comap {S : Scheme.{u}} {G : GroupScheme S} (a : G ≅ G)
    (f g : G ⟶ G) (ha : a.hom ≫ f = g ≫ a.hom) :
    SubgroupFunctor.comap a.hom (endomorphismFixedSubgroup f) = endomorphismFixedSubgroup g := by
  refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
  have : IsIso a.hom.hom.hom := (Grp.forget _).map_isIso a.hom
  rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
    Category.assoc, ← Grp.comp_hom_hom, ha, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- The full centralizer can be disconnected. Descend commutativity on the
whole group and the torus condition on its identity component separately. -/
private theorem regularOfConj [CharZero F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {p : rationalPoints (geometricGroup G)} (m : RegularModel (geometricTwist α) p)
    {q : rationalPoints G} {x : rationalPoints (geometricGroup G)}
    (hx : (rationalTwist (geometricTwist α)).conj x p = up G q) : Nonempty (RegularModel α q) := by
  let a := (geometricGroup G).innerIso x
  let f := (adjointAt (geometricTwist α) p).hom
  let g := (bc).map (adjointAt α q).hom
  have ha : a.hom ≫ f = g ≫ a.hom := by
    dsimp only [a, f, g, adjointAt, Iso.trans_hom]
    rw [Functor.map_comp, baseChange_innerIso_hom, ← Category.assoc, innerIso_hom_comp,
      Category.assoc, Category.assoc, ← innerIso_mul_hom, ← innerIso_mul_hom]
    change x⁻¹ * p * (x ≫ (geometricTwist α).hom.hom.hom) = _ at hx
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, rationalExtend_eq_baseChangeBasePoint] at hx
    rw [hx]
    rfl
  have hs : TwistedSemisimple α q := by
    have ha' : a.inv ≫ g = f ≫ a.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨B, T, b, j, ⟨hb, hj, r, hr⟩, e, d, hbe, hjd⟩ := preservedPair m.semisimple
    refine ⟨B, T, b ≫ a.inv, j ≫ a.inv,
      ⟨hb.comp_iso a.symm, hj.comp_iso a.symm, r, by rw [← Category.assoc, hr]⟩, e, d, ?_, ?_⟩
    · change (b ≫ a.inv) ≫ g = _
      rw [Category.assoc, ha', ← Category.assoc, hbe, Category.assoc]
    · change (j ≫ a.inv) ≫ g = _
      rw [Category.assoc, ha', ← Category.assoc, hjd, Category.assoc]
  obtain ⟨Z, i, hi, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α q).hom
  have : IsClosedImmersion i.hom.hom.left := hclosed
  have : IsAffineHom Z.X.hom := hclosed.isAffineHom
  have : Smooth Z.X.hom := affineCartierSmooth F Z hclosed.isAffineHom (by
    rw [← Over.w i.hom.hom]; infer_instance)
  have hr := m.represents.comp_iso a.symm
  rw [Iso.symm_inv, fixed_comap a _ g ha] at hr
  have hi' : (endomorphismFixedSubgroup g).IsRepresentedBy ((bc).map i) := by
    rw [show g = (bc).map (adjointAt α q).hom from rfl,
      FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact hi.baseChange _
  let e := hi'.isoOfIsRepresentedBy hr
  have hcomm : IsCommMonObj Z.X := by
    obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc F Ω
    have : IsCommMonObj m.Z.X := m.commutative
    exact isCommMonObj_of_baseChange _ Z (MultiplicativeTypeCharacterization.isCommMonObj_of_iso e)
  refine ⟨{ semisimple := hs, Z := Z, i := i, represents := hi, commutative := hcomm,
            torus := IsTorus.of_baseChange (K := Ω) ?_ }⟩
  exact IsTorus.of_iso (IdentityComponent.baseChangeIso Z (algebraMap F Ω) ≪≫
    IdentityComponent.mapIso e) m.torus

open Langlands.AlgebraicGeometry.PointTopology

/-- A Galois-fixed point of a scheme descends, by factoring through the residue
field of its image. In particular the scheme can be a projective flag variety. -/
private theorem descendPoint [CharZero F] {Q : Over (Spec (CommRingCat.of F))}
    (p : RingPoint F Q Ω)
    (hp : ∀ σ : Ω ≃ₐ[F] Ω, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left = p.left) :
    ∃ y : RationalPoint F Q, baseMap F Ω ≫ y.left = p.left := by
  let a := Q.left.descResidueField (Scheme.stalkClosedPointTo p.left)
  let z := p.left (IsLocalRing.closedPoint Ω)
  have ha : Spec.map a ≫ Q.left.fromSpecResidueField z = p.left :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Q.left p.left
  have hfix (σ : Ω ≃ₐ[F] Ω) : a ≫ CommRingCat.ofHom σ.toRingHom = a := by
    rw [← Spec.map_inj, Spec.map_comp, ← cancel_mono (Q.left.fromSpecResidueField z),
      Category.assoc, ha, hp]
  have h (t : Q.left.residueField z) : a.hom t ∈ Set.range (algebraMap F Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact congrArg (fun f => CommRingCat.Hom.hom f t) (hfix σ)
  choose b hb using h
  let i := (algebraMap F Ω).injective
  let d : Q.left.residueField z →+* F := {
    toFun := b
    map_one' := i (by rw [hb, map_one, map_one])
    map_zero' := i (by rw [hb, map_zero, map_zero])
    map_add' := fun x y => i (by rw [hb, map_add, map_add, hb, hb])
    map_mul' := fun x y => i (by rw [hb, map_mul, map_mul, hb, hb]) }
  have hd : CommRingCat.ofHom d ≫ CommRingCat.ofHom (algebraMap F Ω) = a := by
    ext t
    exact hb t
  let y := Spec.map (CommRingCat.ofHom d) ≫ Q.left.fromSpecResidueField z
  have hy : baseMap F Ω ≫ y = p.left := by
    unfold baseMap y
    rw [← Category.assoc, ← Spec.map_comp, hd, ha]
  refine ⟨Over.homMk y ?_, hy⟩
  have := FieldPoints.effectiveEpi_specMap F Ω
  change y ≫ Q.hom = 𝟙 _
  rw [← cancel_epi (baseMap F Ω), ← Category.assoc, hy, Over.w, Category.comp_id]
  rfl

private abbrev gm {A B : GroupScheme (Spec (CommRingCat.of F))} (i : A ⟶ B) :=
  rationalPoints.map ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map i)

/-- A point fixed modulo a left parabolic coset becomes a parabolic point after
right multiplication by a rational point. -/
private theorem parabolicLift [CharZero F] (hG : IsConnectedReductive G)
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hi : (Dynamic.parabolic χ).IsRepresentedBy i)
    (x : rationalPoints (geometricGroup G)) (hx : ∀ σ, x * (gal G σ x)⁻¹ ∈ (gm i).range) :
    ∃ (g : rationalPoints G) (p : rationalPoints (geometricGroup P)), gm i p = x * up G g := by
  obtain ⟨Q, π, -, hf, hs⟩ := dynamicFlagQuotientExistence F G hG χ
  let X := baseChangeCoeffEquiv F Ω G
  have fib (a b : rationalPoints (geometricGroup G)) :
      X a ≫ π = X b ≫ π ↔ a⁻¹ * b ∈ (gm i).range := by
    rw [hf, ← hi.2, ← map_inv, ← map_mul, SubgroupFunctor.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := (baseChangeCoeffEquiv F Ω P).surjective v
      refine ⟨u, X.injective ?_⟩
      exact (baseChangeCoeffEquiv_map F Ω i u).trans hv
    · rintro ⟨u, hu⟩
      exact ⟨baseChangeCoeffEquiv F Ω P u,
        (baseChangeCoeffEquiv_map F Ω i u).symm.trans (congrArg X hu)⟩
  have fix (σ : Ω ≃ₐ[F] Ω) : X x⁻¹ ≫ π = X (gal G σ x⁻¹) ≫ π := by
    rw [fib, inv_inv, map_inv]
    exact hx σ
  obtain ⟨y, hy⟩ := descendPoint (Q := Q) (X x⁻¹ ≫ π) (fun σ => by
    have h := (fix σ).symm
    unfold X at h
    rw [baseChangeCoeffEquiv_rationalConjugate] at h
    rw [Over.comp_left, ← Category.assoc]
    exact congrArg CommaMorphism.left h)
  obtain ⟨U, s, hU, hπ⟩ := hs (rationalPointEquiv F Q y)
  let b := openPointLift F Q F U (rationalPointEquiv F Q y) hU
  let g := (rationalPointEquiv F G.X).symm (b ≫ s)
  have hg : g ≫ π = y := by
    apply (rationalPointEquiv F Q).injective
    rw [rationalPointEquiv_natural, show rationalPointEquiv F G.X g = b ≫ s from
      Equiv.apply_symm_apply _ _, Category.assoc, hπ]
    exact openPointMap_lift F Q F U _ hU
  have he : X x⁻¹ ≫ π = X (up G g) ≫ π := by
    apply Over.OverMorphism.ext
    rw [← hy, ← hg, Over.comp_left, Over.comp_left]
    unfold X
    rw [baseChangeCoeffEquiv_left, rationalExtend_fst, Category.assoc]
  have hr := (fib _ _).mp he
  rw [inv_inv] at hr
  exact ⟨g, hr⟩

private theorem gmComp {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (i : A ⟶ B) (j : B ⟶ C) (x : rationalPoints (geometricGroup A)) :
    gm (i ≫ j) x = gm j (gm i x) := by
  unfold gm
  rw [Functor.map_comp, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
  rfl

private theorem gmGal {A B : GroupScheme (Spec (CommRingCat.of F))}
    (i : A ⟶ B) (σ : Ω ≃ₐ[F] Ω) (x : rationalPoints (geometricGroup A)) :
    gal B σ (gm i x) = gm i (gal A σ x) := rationalConjugate_naturality F Ω i σ x

/-- The Levi retraction turns the lift of a flag into a lift of the original
Levi coset, without choosing an opposite parabolic. -/
private theorem leviLift [CharZero F] (hG : IsConnectedReductive G)
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G) (l : M ⟶ P)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hi : (Dynamic.parabolic χ).IsRepresentedBy i) (hl : IsRationalLeviSubgroup l)
    (x : rationalPoints (geometricGroup G)) (hx : ∀ σ, x * (gal G σ x)⁻¹ ∈ (gm (l ≫ i)).range) :
    ∃ (m : rationalPoints (geometricGroup M)) (g : rationalPoints G), x = gm (l ≫ i) m * up G g := by
  have : Mono i.hom.hom := hi.1
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨g, p, hp⟩ := parabolicLift hG i χ hi x (fun σ => by
    obtain ⟨a, ha⟩ := hx σ
    exact ⟨gm l a, (gmComp _ _ _).symm.trans ha⟩)
  obtain ⟨_, _, r, -, -, hr, -⟩ := hl.exists_unipotentRadical_retraction
  let m := gm r p
  have hm (σ : Ω ≃ₐ[F] Ω) : m * (gal M σ m)⁻¹ = gm r (p * (gal P σ p)⁻¹) := by
    unfold m
    rw [gmGal, map_mul, map_inv]
  have fix (σ : Ω ≃ₐ[F] Ω) : gal G σ ((gm (l ≫ i) m)⁻¹ * x) = (gm (l ≫ i) m)⁻¹ * x := by
    obtain ⟨a, ha⟩ := hx σ
    have hpa : p * (gal P σ p)⁻¹ = gm l a := by
      apply StableRepresentatives.map_injective i
      change gm i _ = gm i _
      rw [map_mul, map_inv, ← gmGal, hp, ← gmComp, ha, map_mul,
        rationalConjugate_rationalExtend]
      group
    have hma : m * (gal M σ m)⁻¹ = a := by
      rw [hm, hpa, ← gmComp, hr]
      unfold gm
      rw [CategoryTheory.Functor.map_id, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [← hma, map_mul, map_inv] at ha
    rw [map_mul, map_inv, gmGal]
    calc
      _ = (gm (l ≫ i) m)⁻¹ * (gm (l ≫ i) m * (gm (l ≫ i) (gal M σ m))⁻¹) * gal G σ x := by group
      _ = _ := by rw [ha]; group
  obtain ⟨a, ha⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Ω (G := G) _ fix
  exact ⟨m, a, by rw [ha, mul_inv_cancel_left]⟩

/-- Every element of a commutative full centralizer centralizes any cocharacter
fixed by the twisted adjoint action. The commutation holds on all tests. -/
private theorem centralizes {p : rationalPoints G} (m : RegularModel α p)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hχ : χ ≫ (adjointAt α p).hom = χ)
    (x : rationalPoints G) (hx : (rationalTwist α).conj x p = p) :
    x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
  have hr := (schemeCentralizer G α p m.Z m.i m.represents).1
  have hx' : x ∈ (rationalPoints.map m.i).range := hr.symm ▸
    (show x ∈ (rationalTwist α).centralizer p from hx)
  obtain ⟨z, rfl⟩ := hx'
  have hle : SubgroupFunctor.range χ ≤ SubgroupFunctor.range m.i := by
    rw [m.represents.2, range_le_endomorphismFixedSubgroup_iff]
    exact hχ
  rw [← torusCentralizer_gm_eq_dynamicCentralizer]
  intro V a t
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp
    (hle V (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))
  have : IsCommMonObj m.Z.X := m.commutative
  rw [rationalPoints.map_apply, ← hw, ← Category.assoc]
  exact (Commute.all (a ≫ z) w).map ((yonedaGrp.map m.i).app (Opposite.op V)).hom

private theorem invariantGal {p : rationalPoints (geometricGroup M)} (h : InvariantClass β p)
    (σ : Ω ≃ₐ[F] Ω) : ∃ a, gal M σ p = (rationalTwist (geometricTwist β)).conj a p := by
  obtain ⟨a, ha⟩ := h σ
  refine ⟨a, (baseChangeCoeffEquiv F Ω M).injective ?_⟩
  rw [baseChangeCoeffEquiv_rationalConjugate]
  exact Over.OverMorphism.ext ha

private theorem fiberIff {p : rationalPoints (geometricGroup G)} {q : rationalPoints G} :
    q ∈ rationalFiber α p ↔ Nonempty (RegularModel α q) ∧
    ∃ x, (rationalTwist (geometricTwist α)).conj x p = up G q := by
  rw [rationalExtend_eq_baseChangeBasePoint]
  rfl

private theorem conjUp (g q : rationalPoints G) :
    up G ((rationalTwist α).conj g q) = (rationalTwist (geometricTwist α)).conj (up G g) (up G q) :=
  StableRepresentatives.conj_ext α g q

open scoped PointInstances
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  (L : LeviCoordinates α β)

local notation "ι" => L.levi ≫ L.incl
local notation "I" => gm (L.levi ≫ L.incl)
local notation "J" => L.geometricInclusion
local notation "A" => (rationalTwist (geometricTwist α))
local notation "B" => (rationalTwist (geometricTwist β))

private theorem iInj : Function.Injective I := by
  have : Mono (ι).hom.hom :=
    (L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup).mono_overHom
  exact StableRepresentatives.map_injective _

private theorem jEq (p : rationalPoints (geometricGroup M)) : J p = I p * up G L.z := by
  rw [rationalExtend_eq_baseChangeBasePoint]
  rfl

private theorem jInj : Function.Injective J := by
  intro a b h
  rw [jEq, jEq, mul_left_inj] at h
  exact iInj L h

private theorem jExt (p : rationalPoints M) : J (up M p) = up G (L.chart.j p) := by
  rw [jEq, L.origin, L.points, map_mul, GaloisPointComparison.rationalExtend_map F Ω (ι)]

private theorem jGal (σ : Ω ≃ₐ[F] Ω) (p : rationalPoints (geometricGroup M)) :
    gal G σ (J p) = J (gal M σ p) := by
  rw [jEq, map_mul, gmGal, rationalConjugate_rationalExtend, jEq]

private theorem jConj (a p : rationalPoints (geometricGroup M)) :
    (A).conj (I a) (J p) = J ((B).conj a p) := by
  have ht : I (gm β.hom a) = up G L.z * gm α.hom (I a) * (up G L.z)⁻¹ := by
    rw [← gmComp, L.twist, gmComp, rationalExtend_eq_baseChangeBasePoint]
    unfold gm
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    rfl
  rw [jEq, jEq]
  change (I a)⁻¹ * (I p * up G L.z) * gm α.hom (I a) =
    I (a⁻¹ * p * gm β.hom a) * up G L.z
  rw [map_mul, map_mul, map_inv, ht]
  group

/-- Two geometric conjugators from the same point with the same endpoint
have the same left Levi coset. -/
private theorem transporter {p : rationalPoints (geometricGroup M)}
    (m : RegularModel (geometricTwist α) (J p))
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M) (hψ : ψ ≫ β.hom = ψ)
    (hp : (Dynamic.parabolic (ψ ≫ ι)).IsRepresentedBy L.incl)
    {x y : rationalPoints (geometricGroup G)} (h : (A).conj x (J p) = (A).conj y (J p)) :
    x * y⁻¹ ∈ (I).range := by
  let χ := ψ ≫ ι
  let κ := Dynamic.baseChangeCocharacter (toAlgebraicClosure F) χ
  have hi : (Dynamic.centralizer χ).IsRepresentedBy (ι) :=
    ⟨(L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup).mono_overHom,
     (L.rational.centralizer_eq_of_dynamicParabolic L.reductive ψ hp).symm⟩
  have hk : (Dynamic.centralizer κ).IsRepresentedBy ((bc).map (ι)) :=
    Dynamic.isRepresentedBy_centralizer_baseChange _ χ hi
  have hχ : χ ≫ (adjointAt α L.z).hom = χ := by
    unfold χ
    rw [Category.assoc, ← L.twist, ← Category.assoc, hψ]
  have hz : κ ≫ (bc).map (adjointAt α L.z).hom = κ := by
    unfold κ Dynamic.baseChangeCocharacter
    rw [Category.assoc, ← Functor.map_comp, hχ]
  have hκ : κ ≫ (adjointAt (geometricTwist α) (J p)).hom = κ := by
    have hiκ : κ ≫ ((geometricGroup G).innerIso (I p)).hom = κ := by
      rw [← mem_torusCentralizer_base_iff, torusCentralizer_gm_eq_dynamicCentralizer, ← hk.2]
      exact SubgroupFunctor.mem_range.mpr ⟨p, rfl⟩
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom] at hz
    rw [jEq, rationalExtend_eq_baseChangeBasePoint, adjointAt, Iso.trans_hom, innerIso_mul_hom,
      ← Category.assoc (geometricTwist α).hom, ← Category.assoc κ]
    exact (congrArg (fun f => f ≫ ((geometricGroup G).innerIso (I p)).hom) hz).trans hiκ
  have ht := centralizes m κ hκ (x * y⁻¹) (by
    rw [TwistedSpace.conj_mul, h, ← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one])
  rw [← hk.2] at ht
  exact ht

private theorem correspondence [CharZero F] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (p : Regular (geometricTwist β))
    (m : RegularModel (geometricTwist α) (J p.val)) (invC : InvariantClass β p.val)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M) (hψ : ψ ≫ β.hom = ψ)
    (hp : (Dynamic.parabolic (ψ ≫ ι)).IsRepresentedBy L.incl) :
    L.Corresponds (rationalFiber β p.val) (rationalFiber α (J p.val)) := by
  have : IsAffineHom G.X.hom := L.reductive.isAffineHom
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have push {a : rationalPoints M} {v : rationalPoints (geometricGroup M)}
      (hv : (B).conj v p.val = up M a) : (A).conj (I v) (J p.val) = up G (L.chart.j a) := by
    rw [jConj, hv, jExt]
  constructor
  · intro a ha
    obtain ⟨-, v, hv⟩ := fiberIff.mp ha
    exact fiberIff.mpr ⟨regularOfConj m (push hv), I v, push hv⟩
  · intro q hq
    obtain ⟨-, x, hx⟩ := fiberIff.mp hq
    have hcoset (σ : Ω ≃ₐ[F] Ω) : x * (gal G σ x)⁻¹ ∈ (I).range := by
      obtain ⟨a, ha⟩ := invariantGal invC σ
      have he : (A).conj x (J p.val) = (A).conj (I a * gal G σ x) (J p.val) := by
        rw [TwistedSpace.conj_mul, jConj, ← ha, ← jGal]
        refine (show (A).conj x (J p.val) = gal G σ ((A).conj x (J p.val)) by
          rw [hx, rationalConjugate_rationalExtend]).trans ?_
        exact StableRepresentatives.gal_conj α σ x (J p.val)
      have ht := (I).range.mul_mem (transporter L m ψ hψ hp he) (show I a ∈ (I).range from ⟨a, rfl⟩)
      rw [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at ht
      exact ht
    obtain ⟨a, g, rfl⟩ := leviLift L.reductive L.incl L.levi _ hp L.rational x hcoset
    rw [TwistedSpace.conj_mul, jConj] at hx
    have he : J ((B).conj a p.val) = up G ((rationalTwist α).conj g⁻¹ q) := by
      rw [conjUp, map_inv, ← hx, ← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
    have fix (σ : Ω ≃ₐ[F] Ω) : gal M σ ((B).conj a p.val) = (B).conj a p.val := by
      apply jInj L
      rw [← jGal, he, rationalConjugate_rationalExtend]
    obtain ⟨y, hy⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Ω (G := M) _ fix
    refine ⟨y, fiberIff.mpr ⟨regularOfConj p.property.some hy.symm, a, hy.symm⟩, g,
      Subgroup.mem_top _, ?_⟩
    apply StableRepresentatives.ext_injective («J» := G)
    rw [conjUp, ← jExt, hy, hx]
  · intro a ha b hb hg
    obtain ⟨-, v, hv⟩ := fiberIff.mp ha
    obtain ⟨-, w, hw⟩ := fiberIff.mp hb
    obtain ⟨g, -, hg⟩ := hg
    have he : (A).conj (I v * up G g) (J p.val) = (A).conj (I w) (J p.val) := by
      rw [TwistedSpace.conj_mul, push hv, ← conjUp, hg, push hw]
    have ht := transporter L m ψ hψ hp he
    have hu := (I).range.mul_mem ((I).range.inv_mem (show I v ∈ (I).range from ⟨v, rfl⟩))
      ((I).range.mul_mem ht (show I w ∈ (I).range from ⟨w, rfl⟩))
    rw [inv_mul_cancel_right, inv_mul_cancel_left] at hu
    obtain ⟨t, ht⟩ := hu
    have fix (σ : Ω ≃ₐ[F] Ω) : gal M σ t = t := by
      apply iInj L
      rw [← gmGal, ht, rationalConjugate_rationalExtend]
    obtain ⟨r, hr⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Ω (G := M) _ fix
    refine ⟨r, Subgroup.mem_top _, ?_⟩
    apply StableRepresentatives.ext_injective («J» := M)
    apply jInj L
    rw [conjUp, hr, ← jConj, ht, jExt, ← conjUp, hg, jExt]

end LeviDescent

/-- Descent of rational orbits in an invariant geometric Levi class
strongly regular both in the Levi and in the ambient group. -/
theorem leviClassDescent : LeviClassDescentStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ α β L p hm hinv
  obtain ⟨ψ, -, hψ, hp⟩ := LeviPerturbation.invariantCocharacter L
  exact LeviDescent.correspondence L p hm.some hinv ψ hψ hp

end Langlands.Endoscopy.SimultaneousTransfer
