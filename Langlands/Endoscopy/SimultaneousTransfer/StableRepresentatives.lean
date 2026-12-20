import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.Rational.MaximalTorusWeylFibreProof
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentProof
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen
import Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace StableRepresentatives

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "β" => baseMap F (AlgebraicClosure F)
local notation "BC" => CategoryTheory.Functor.map (GroupScheme.baseChange β)
local notation "JK" => baseChanged F (AlgebraicClosure F) J
local notation "ext" => rationalExtend F (AlgebraicClosure F) J
local notation "gal" => rationalConjugate F (AlgebraicClosure F) J

/-- Twisted conjugation over the algebraic closure. -/
abbrev twistK (φ : J ≅ J) := rationalTwist ((GroupScheme.baseChange β).mapIso φ)

/-- Geometric conjugacy as twisted conjugacy of the extended points. -/
theorem geometricConjugate_iff (φ : J ≅ J) (p q : rationalPoints J) :
    geometricConjugate φ p q ↔ ∃ x, (twistK φ).conj x (ext p) = ext q := by
  simp only [rationalExtend_eq_baseChangeBasePoint]
  rfl

theorem twistK_conj (φ : J ≅ J) (x y : rationalPoints JK) :
    (twistK φ).conj x y = x⁻¹ * y * (x ≫ (BC φ.hom).hom.hom) := rfl

theorem gal_comp (φ : J ⟶ J) (σ : K ≃ₐ[F] K) (x : rationalPoints JK) :
    gal σ (x ≫ (BC φ).hom.hom) = gal σ x ≫ (BC φ).hom.hom :=
  rationalConjugate_naturality F K φ σ x

theorem gal_conj (φ : J ≅ J) (σ : K ≃ₐ[F] K) (x y : rationalPoints JK) :
    gal σ ((twistK φ).conj x y) = (twistK φ).conj (gal σ x) (gal σ y) := by
  rw [twistK_conj, twistK_conj, map_mul, map_mul, map_inv, gal_comp]

/-- The stabilizer of an extended point over the algebraic closure is the fixed
subgroup of the base-changed twisted adjoint action. -/
theorem conj_eq_self_iff (φ : J ≅ J) (p : rationalPoints J) (y : rationalPoints JK) :
    (twistK φ).conj y (ext p) = ext p ↔ y ≫ (BC (adjointAt φ p).hom).hom.hom = y := by
  have h : (BC (adjointAt φ p).hom) = BC φ.hom ≫ (GroupScheme.innerIso JK (ext p)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalExtend_eq_baseChangeBasePoint]
  rw [h, twistK_conj]
  change _ ↔ (y ≫ (BC φ.hom).hom.hom) ≫ (GroupScheme.innerIso JK (ext p)).hom.hom.hom = y
  rw [comp_innerIso_hom, constantPoint_self]
  generalize y ≫ (BC φ.hom).hom.hom = t
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

/-- Extension of scalars to the algebraic closure is injective on rational points. -/
theorem ext_injective [IsAffineHom J.X.hom] : Function.Injective ext := by
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  intro x y h
  apply (rationalCoeffEquiv F J).injective
  apply GaloisPoint.extend_injective F K J
  simpa only [baseChangeCoeffEquiv_rationalExtend] using
    congrArg (baseChangeCoeffEquiv F K J) h

/-- A point over the closure fixed by the twisted adjoint action of `p` lies in the image
of a representing embedding. -/
theorem mem_range_of_fixed {φ : J ≅ J} {p : rationalPoints J}
    {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ J}
    (hi : (endomorphismFixedSubgroup (adjointAt φ p).hom).IsRepresentedBy i)
    (y : rationalPoints JK) (hy : y ≫ (BC (adjointAt φ p).hom).hom.hom = y) :
    ∃ z, rationalPoints.map (BC i) z = y := by
  have h1 : y ∈ (endomorphismFixedSubgroup (BC (adjointAt φ p).hom)).carrier _ :=
    (mem_endomorphismFixedSubgroup _ y).mpr hy
  rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange, ← hi.2, ← SubgroupFunctor.range_baseChangeHom] at h1
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h1
  exact ⟨z, hz⟩

/-- Base change of a monomorphism of group schemes is injective on rational points. -/
theorem map_injective {Z : GroupScheme (Spec (CommRingCat.of F))} (i : Z ⟶ J)
    [Mono i.hom.hom] : Function.Injective (rationalPoints.map (BC i)) := by
  have : Mono (BC i).hom.hom := Functor.map_mono (Over.pullback β) i.hom.hom
  exact fun _ _ h => (cancel_mono (BC i).hom.hom).mp h

/-- Lift a coboundary of the closure points through an injective embedding. -/
theorem lift_cocycle {Z : GroupScheme (Spec (CommRingCat.of F))} (i : Z ⟶ J)
    (hinj : Function.Injective (rationalPoints.map (BC i))) (y : rationalPoints JK)
    (hfix : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, gal σ y = y)
    (hy : ∀ σ, y⁻¹ * gal σ y ∈ (rationalPoints.map (BC i)).range) :
    ∃ c, IsFiniteGaloisCocycle F K Z c ∧
      ∀ σ, rationalPoints.map (BC i) (c σ) = y⁻¹ * gal σ y := by
  have hnat (σ : K ≃ₐ[F] K) (t : rationalPoints (baseChanged F K Z)) :
      rationalPoints.map (BC i) (rationalConjugate F K Z σ t) =
        gal σ (rationalPoints.map (BC i) t) :=
    (rationalConjugate_naturality F K i σ t).symm
  choose c hc using fun σ => MonoidHom.mem_range.mp (hy σ)
  refine ⟨c, ⟨?_, ?_⟩, hc⟩
  · intro σ τ
    apply hinj
    rw [map_mul, hnat, hc, hc, hc, rationalConjugate_mul, map_mul, map_inv]
    group
  · obtain ⟨E, hE, h⟩ := hfix
    refine ⟨E, hE, fun σ hσ => hinj ?_⟩
    rw [hc, h σ hσ, inv_mul_cancel, map_one]

theorem conj_ext (φ : J ≅ J) (g q : rationalPoints J) :
    ext ((rationalTwist φ).conj g q) = (twistK φ).conj (ext g) (ext q) := by
  change ext (g⁻¹ * q * rationalPoints.map φ.hom g) =
    (ext g)⁻¹ * ext q * rationalPoints.map _ (ext g)
  rw [map_mul, map_mul, map_inv, rationalExtend_map]
  rfl

section Cocycle

variable {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ J}

local notation "I" => rationalPoints.map (BC i)
local notation "galZ" => rationalConjugate F (AlgebraicClosure F) Z

/-- A conjugator from `p` to a rational point differs from its Galois conjugates by
points of the centralizer. -/
theorem conj_gal_eq (φ : J ≅ J) {p q : rationalPoints J} {x : rationalPoints JK}
    (hx : (twistK φ).conj x (ext p) = ext q) (σ : K ≃ₐ[F] K) :
    (twistK φ).conj (gal σ x) (ext p) = ext q := by
  have h := congrArg (gal σ) hx
  rwa [gal_conj, rationalConjugate_rationalExtend, rationalConjugate_rationalExtend] at h

theorem conj_mul_inv_gal (φ : J ≅ J) {p q : rationalPoints J} {x : rationalPoints JK}
    (hx : (twistK φ).conj x (ext p) = ext q) (σ : K ≃ₐ[F] K) :
    (twistK φ).conj (x * (gal σ x)⁻¹) (ext p) = ext p := by
  rw [TwistedSpace.conj_mul, hx, ← conj_gal_eq φ hx σ, ← TwistedSpace.conj_mul,
    mul_inv_cancel, twistedSpace_conj_one]

/-- The cocycle `σ ↦ x σ(x)⁻¹` of a geometric conjugator, with values in the centralizer. -/
theorem exists_cocycle [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (φ : J ≅ J) {p q : rationalPoints J}
    (hi : (endomorphismFixedSubgroup (adjointAt φ p).hom).IsRepresentedBy i)
    {x : rationalPoints JK} (hx : (twistK φ).conj x (ext p) = ext q) :
    ∃ c, IsFiniteGaloisCocycle F K Z c ∧ ∀ σ, I (c σ) = x * gal σ x⁻¹ := by
  have : Mono i.hom.hom := hi.1
  obtain ⟨E, hE, hfix⟩ := exists_finite_fixing_rationalPoints F K (G := J)
    (fun _ : PUnit.{u+1} => x⁻¹)
  have h := lift_cocycle (i := i) (map_injective i) x⁻¹
    ⟨E, hE, fun σ hσ => hfix σ hσ PUnit.unit⟩ (fun σ => by
      obtain ⟨z, hz⟩ := mem_range_of_fixed hi _
        ((conj_eq_self_iff φ p _).mp (conj_mul_inv_gal φ hx σ))
      refine ⟨z, ?_⟩
      rw [hz, inv_inv, map_inv])
  simpa only [inv_inv] using h

/-- Two geometric conjugators whose cocycles share a representative give rationally
conjugate points. -/
theorem conj_of_common_representative [CharZero F] [IsAffineHom J.X.hom]
    (φ : J ≅ J) {p q q' : rationalPoints J}
    (hi : (endomorphismFixedSubgroup (adjointAt φ p).hom).IsRepresentedBy i)
    {x x' : rationalPoints JK} (hx : (twistK φ).conj x (ext p) = ext q)
    (hx' : (twistK φ).conj x' (ext p) = ext q')
    (r : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K Z))
    (t t' : rationalPoints (baseChanged F K Z))
    (ht : ∀ σ, x * gal σ x⁻¹ = I (t⁻¹ * r σ * galZ σ t))
    (ht' : ∀ σ, x' * gal σ x'⁻¹ = I (t'⁻¹ * r σ * galZ σ t')) :
    ∃ g : rationalPoints J, (rationalTwist φ).conj g q = q' := by
  have hnat (σ : K ≃ₐ[F] K) (s : rationalPoints (baseChanged F K Z)) :
      gal σ (I s) = I (galZ σ s) :=
    rationalConjugate_naturality F K i σ s
  have hstab (s : rationalPoints (baseChanged F K Z)) :
      (twistK φ).conj (I s) (ext p) = ext p := by
    rw [conj_eq_self_iff]
    have hle := (FiniteOrderFixed.endomorphismFixedSubgroup_baseChange β
        (adjointAt φ p).hom).symm ▸
      (SubgroupFunctor.range_baseChangeHom β i ▸ (hi.2 ▸ le_refl _) :
        SubgroupFunctor.range (BC i) ≤ SubgroupFunctor.baseChange β
          (endomorphismFixedSubgroup (adjointAt φ p).hom))
    exact (mem_endomorphismFixedSubgroup _ _).mp
      (hle _ (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩))
  set Y := x⁻¹ * (I t)⁻¹ with hY
  set Y' := x'⁻¹ * (I t')⁻¹ with hY'
  have hgal {y : rationalPoints JK} {s : rationalPoints (baseChanged F K Z)}
      (hs : ∀ σ, y * gal σ y⁻¹ = I (s⁻¹ * r σ * galZ σ s)) (σ : K ≃ₐ[F] K) :
      gal σ (y⁻¹ * (I s)⁻¹) = y⁻¹ * (I s)⁻¹ * I (r σ) := by
    have h := hs σ
    rw [map_mul, map_mul, map_inv (rationalPoints.map (BC i)) s, ← hnat] at h
    have h2 : gal σ y⁻¹ = y⁻¹ * ((I s)⁻¹ * I (r σ) * gal σ (I s)) := by
      rw [← h]
      group
    rw [map_mul, map_inv (gal σ) (I s), h2]
    group
  have hfixed : ∀ σ, gal σ ((x⁻¹ * (I t)⁻¹) * (x'⁻¹ * (I t')⁻¹)⁻¹) =
      (x⁻¹ * (I t)⁻¹) * (x'⁻¹ * (I t')⁻¹)⁻¹ := by
    intro σ
    rw [map_mul, map_inv, hgal ht σ, hgal ht' σ]
    group
  obtain ⟨g, hg⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := J) _ hfixed
  refine ⟨g, ext_injective ?_⟩
  have hinv (y : rationalPoints JK) (a : rationalPoints JK) :
      (twistK φ).conj y⁻¹ ((twistK φ).conj y a) = a := by
    rw [← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
  have hstab' (s : rationalPoints (baseChanged F K Z)) :
      (twistK φ).conj (I s)⁻¹ (ext p) = ext p := by
    rw [← map_inv]
    exact hstab _
  rw [conj_ext, hg, TwistedSpace.conj_mul, TwistedSpace.conj_mul, ← hx, hinv, hstab',
    mul_inv_rev, inv_inv, inv_inv, TwistedSpace.conj_mul, hstab, hx']

/-- Finitely many rational points of the geometric class meet every rational class in it. -/
theorem exists_finite_family [CharZero F] [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (φ : J ≅ J) (p : rationalPoints J)
    (hi : (endomorphismFixedSubgroup (adjointAt φ p).hom).IsRepresentedBy i)
    (hH : HasFiniteGaloisH1 F K Z) :
    ∃ (n : ℕ) (s : Fin n → rationalPoints J), (∀ a, geometricConjugate φ p (s a)) ∧
      ∀ q, geometricConjugate φ p q →
        ∃ a, ∃ g : rationalPoints J, (rationalTwist φ).conj g (s a) = q := by
  obtain ⟨n, r, _, hr⟩ := hH
  let R (a : Fin n) (q : rationalPoints J) : Prop :=
    ∃ x : rationalPoints JK, (twistK φ).conj x (ext p) = ext q ∧
      ∃ t, ∀ σ, x * gal σ x⁻¹ = I (t⁻¹ * r a σ * galZ σ t)
  have reps (a : Fin n) : ∃ q, (∃ x, (twistK φ).conj x (ext p) = ext q) ∧
      ((∃ q', R a q') → R a q) := by
    by_cases ha : ∃ q', R a q'
    · obtain ⟨q', hq'⟩ := ha
      exact ⟨q', ⟨hq'.choose, hq'.choose_spec.1⟩, fun _ => hq'⟩
    · exact ⟨p, ⟨1, twistedSpace_conj_one _ _⟩, fun h => (ha h).elim⟩
  choose s hs using reps
  refine ⟨n, s, fun a => (geometricConjugate_iff φ p (s a)).mpr (hs a).1, ?_⟩
  intro q hq
  obtain ⟨x, hx⟩ := (geometricConjugate_iff φ p q).mp hq
  obtain ⟨c, hc, he⟩ := exists_cocycle φ hi hx
  obtain ⟨a, t, ht⟩ := hr c hc
  have hxt : ∀ σ, x * gal σ x⁻¹ = I (t⁻¹ * r a σ * galZ σ t) := fun σ => by
    rw [← he σ, ht σ]
  obtain ⟨x', hx', t', ht'⟩ := (hs a).2 ⟨q, x, hx, t, hxt⟩
  obtain ⟨g, hg⟩ := conj_of_common_representative φ hi hx' hx (r a) t' t ht' hxt
  exact ⟨a, g, hg⟩

end Cocycle

/-- A finite covering family of the geometric class yields a transversal of its rational
classes, once every point of the class is regular. -/
theorem stableRepresentatives_of_family (φ : J ≅ J) (p : Regular φ)
    (hreg : ∀ q, geometricConjugate φ p.val q → Nonempty (RegularModel φ q))
    {n : ℕ} (s : Fin n → rationalPoints J) (hs : ∀ a, geometricConjugate φ p.val (s a))
    (hcov : ∀ q, geometricConjugate φ p.val q →
      ∃ a, ∃ g : rationalPoints J, (rationalTwist φ).conj g (s a) = q) :
    Nonempty (StableRepresentatives φ p) := by
  classical
  let B := rationalTwist φ
  let Rel (a b : Fin n) : Prop := ∃ x, B.conj x (s a) = s b
  have hinv (x : rationalPoints J) (y : rationalPoints J) : B.conj x⁻¹ (B.conj x y) = y := by
    rw [← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
  have hrefl (a : Fin n) : Rel a a := ⟨1, twistedSpace_conj_one _ _⟩
  have hsymm {a b : Fin n} : Rel a b → Rel b a := fun ⟨x, hx⟩ => ⟨x⁻¹, by rw [← hx, hinv]⟩
  have htrans {a b c : Fin n} : Rel a b → Rel b c → Rel a c := fun ⟨x, hx⟩ ⟨y, hy⟩ =>
    ⟨x * y, by rw [TwistedSpace.conj_mul, hx, hy]⟩
  let cls (a : Fin n) : Finset (Fin n) := Finset.univ.filter (Rel a)
  have hne (a : Fin n) : (cls a).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl a⟩⟩
  let m (a : Fin n) : Fin n := (cls a).min' (hne a)
  have hm (a : Fin n) : Rel a (m a) := (Finset.mem_filter.mp ((cls a).min'_mem (hne a))).2
  have hmeq {a b : Fin n} (h : Rel a b) : m a = m b := by
    have hc : cls a = cls b := by
      ext c
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hc => htrans (hsymm h) hc, fun hc => htrans h hc⟩
    have key : ∀ (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty), S = T →
        S.min' hS = T.min' hT := by
      rintro S T hS hT rfl
      rfl
    exact key _ _ _ _ hc
  let rep (a : Fin n) : Regular φ := ⟨s (m a), hreg _ (hs (m a))⟩
  refine ⟨{ reps := Finset.univ.image rep, stable := ?_, covers := ?_, unique := ?_ }⟩
  · intro q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
    exact hs (m a)
  · intro q hq
    obtain ⟨a, g, hg⟩ := hcov q hq
    obtain ⟨y, hy⟩ := hm a
    refine ⟨rep a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, y⁻¹ * g, ?_⟩
    have h1 : B.conj y⁻¹ (s (m a)) = s a := by rw [← hy, hinv]
    change B.conj (y⁻¹ * g) (s (m a)) = q
    rw [TwistedSpace.conj_mul, h1, hg]
  · intro r hr r' hr' x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hr'
    have h : Rel (m a) (m b) := ⟨x, hx⟩
    have hab : Rel a b := htrans (hm a) (htrans h (hsymm (hm b)))
    exact Subtype.ext (congrArg s (hmeq hab))

/-- The finite transversal at a regular point, given a regular model there. -/
theorem stableRepresentatives_of_model [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (hJ : IsConnectedReductive J)
    (φ : J ≅ J) (hφ : GeometricallyInner φ) (p : Regular φ) (m : RegularModel φ p.val) :
    Nonempty (StableRepresentatives φ p) := by
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have hT : IsTorus m.Z := full_torus hJ hφ m
  obtain ⟨n, s, hs, hcov⟩ := exists_finite_family φ p.val m.represents
    (localTorusH1Finiteness F K m.Z hT)
  exact stableRepresentatives_of_family φ p (fun q hq => regular_of_geometric hJ m hT hq)
    s hs hcov

end StableRepresentatives

/-- Finiteness of rational conjugacy classes in the stable class of a regular point: a finite
regular transversal exists (`StableRepresentativesStatement`). -/
theorem stableRepresentatives : StableRepresentativesStatement.{u} := by
  intro F _ _ _ _ _ J hJ φ hφ p
  obtain ⟨m⟩ := p.2
  exact StableRepresentatives.stableRepresentatives_of_model hJ.isConnectedReductive φ hφ p m

end Langlands.Endoscopy.SimultaneousTransfer
