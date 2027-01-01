import Langlands.Endoscopy.SimultaneousTransfer.LeviChamber
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

/-! # Lifting a rational flag for a geometric chamber -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
namespace ChamberDescent
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M}

local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "up" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

/- The flag and retraction argument of `LeviClassDescent`, here isolated from
the regularity and torus hypotheses on the centralizer. -/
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

/-- If `P x` is Galois invariant, some rational `g` satisfies `x g ∈ P`. -/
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

/-- If the coset `M x` is Galois invariant, it contains a rational point.
Apply the Levi retraction to a lift of the flag `x⁻¹ P`. -/
theorem leviLift [CharZero F] (hG : IsConnectedReductive G)
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G) (l : M ⟶ P)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hi : (Dynamic.parabolic χ).IsRepresentedBy i) (hl : IsRationalLeviSubgroup l)
    (x : rationalPoints (geometricGroup G))
    (hx : ∀ σ, x * (gal G σ x)⁻¹ ∈ (rationalPoints.map ((bc).map (l ≫ i))).range) :
    ∃ (m : rationalPoints (geometricGroup M)) (g : rationalPoints G),
      x = rationalPoints.map ((bc).map (l ≫ i)) m * up G g := by
  change ∀ σ, x * (gal G σ x)⁻¹ ∈ (gm (l ≫ i)).range at hx
  change ∃ m g, x = gm (l ≫ i) m * up G g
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

private theorem geom_hit [CharZero F]
    (C : Set (rationalPoints (geometricGroup M))) (hC : L.GeometricChamber C)
    (q : rationalPoints G) (m : rationalPoints (geometricGroup M)) (hm : m ∈ C)
    (x : rationalPoints (geometricGroup G)) (hx : (A).conj x (J m) = up G q) :
    ∃ y, (rationalTwist α).conj y q ∈ L.chart.j '' LeviCoordinates.rationalPart C := by
  have : IsAffineHom G.X.hom := L.reductive.isAffineHom
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have hcoset (σ : Ω ≃ₐ[F] Ω) : x * (gal G σ x)⁻¹ ∈ (I).range := by
    apply hC.2.2 m hm (gal M σ m) (hC.1 σ m hm)
    have he : (A).conj (gal G σ x) (J (gal M σ m)) = up G q := by
      rw [← jGal, ← StableRepresentatives.gal_conj α σ x, hx, rationalConjugate_rationalExtend]
    rw [TwistedSpace.conj_mul, hx, ← he, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one]
  obtain ⟨ψ, -, -, hp⟩ := LeviPerturbation.invariantCocharacter L
  obtain ⟨a, g, rfl⟩ := leviLift L.reductive L.incl L.levi _ hp L.rational x hcoset
  rw [TwistedSpace.conj_mul, jConj] at hx
  have he : J ((B).conj a m) = up G ((rationalTwist α).conj g⁻¹ q) := by
    rw [conjUp, map_inv, ← hx, ← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
  have fix (σ : Ω ≃ₐ[F] Ω) : gal M σ ((B).conj a m) = (B).conj a m := by
    apply jInj L
    rw [← jGal, he, rationalConjugate_rationalExtend]
  obtain ⟨y, hy⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Ω (G := M) _ fix
  refine ⟨g⁻¹, y, ?_, ?_⟩
  · change baseChangeBasePoint _ _ y ∈ C
    rw [← rationalExtend_eq_baseChangeBasePoint, hy]
    exact hC.2.1 _ hm a
  · apply StableRepresentatives.ext_injective («J» := G)
    rw [← jExt, hy, he]

private theorem lift_conjugator [CharZero F]
    (C : Set (rationalPoints (geometricGroup M))) (hC : L.GeometricChamber C)
    (a : rationalPoints M) (ha : a ∈ LeviCoordinates.rationalPart C)
    (b : rationalPoints M) (hb : b ∈ LeviCoordinates.rationalPart C)
    (x : rationalPoints G) (hx : (rationalTwist α).conj x (L.chart.j a) = L.chart.j b) :
    ∃ t, L.chart.i t = x ∧ (rationalTwist β).conj t a = b := by
  have : IsAffineHom G.X.hom := L.reductive.isAffineHom
  have : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  have hu : up G x ∈ (I).range := by
    apply hC.2.2 (up M a) _ (up M b) _
    · rw [jExt, ← conjUp, hx, jExt]
    · rw [rationalExtend_eq_baseChangeBasePoint]; exact ha
    · rw [rationalExtend_eq_baseChangeBasePoint]; exact hb
  obtain ⟨t, ht⟩ := hu
  have fix (σ : Ω ≃ₐ[F] Ω) : gal M σ t = t := by
    apply iInj L
    rw [← gmGal, ht, rationalConjugate_rationalExtend]
  obtain ⟨r, hr⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Ω (G := M) _ fix
  refine ⟨r, ?_, ?_⟩
  · apply StableRepresentatives.ext_injective («J» := G)
    rw [L.points, GaloisPointComparison.rationalExtend_map F Ω (ι), hr]
    exact ht
  · apply StableRepresentatives.ext_injective («J» := M)
    apply jInj L
    rw [conjUp, hr, ← jConj, ht, jExt, ← conjUp, hx, jExt]

end ChamberDescent
open ChamberDescent

theorem leviChamber : LeviChamberStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ α β L C hC D
  refine ⟨fun p => ⟨?_, ?_⟩, lift_conjugator L C hC⟩
  · rintro ⟨x, m, hm, he⟩
    refine ⟨rationalExtend F (AlgebraicClosure F) G x,
      rationalExtend F (AlgebraicClosure F) M m, ?_, ?_⟩
    · rw [rationalExtend_eq_baseChangeBasePoint]; exact hm
    · rw [← rationalExtend_eq_baseChangeBasePoint, jExt, he, conjUp]
  · rintro ⟨x, m, hm, he⟩
    apply geom_hit L C hC p m hm x⁻¹
    rw [he, ← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one,
      rationalExtend_eq_baseChangeBasePoint]

end Langlands.Endoscopy.SimultaneousTransfer
