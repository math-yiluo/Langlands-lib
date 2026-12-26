import Langlands.Stabilization.Descent.RationalSplitting
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.GroupScheme.Rational.LocalToricComponentH1
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison
import Langlands.Global.FiniteCompletionLocalField

/-! # Rational splitting of a stable class and the strongly regular case -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.StableCorrespondence

open Global GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TwistedElliptic
open GroupScheme.GaloisPointComparison GroupScheme.IdentityComponent

universe u

section FiniteGalois

private theorem units_power {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (hn : 0 < n) (x : Kˣ) : ∃ y : Kˣ, y ^ n = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hn
  have h : z ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z h, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩

variable {k : Type u} [Field k] [CharZero k] [Finite (Gal k)]

local notation "K" => AlgebraicClosure k

/-- On a split torus over the algebraic closure, the power by the order
of the absolute Galois group is surjective with finite fibres. -/
private theorem finite_torus (T : GroupScheme (Spec (CommRingCat.of k))) (hT : IsTorus T) :
    HasFiniteGaloisH1 k K T := by
  classical
  have ht : IsTorus (baseChanged k K T) := hT.baseChange
  have hs := ht.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨I, hI, e, _⟩ := TorusH1.split_coordinates _ hs K
  let b := (rationalCoeffEquiv K (baseChanged k K T)).trans e
  let : CommGroup (rationalPoints (baseChanged k K T)) :=
    { (inferInstance : Group (rationalPoints (baseChanged k K T))) with
      mul_comm := fun x y => b.injective (by rw [map_mul, map_mul, mul_comm]) }
  let := Fintype.ofFinite (Gal k)
  have pow (x : rationalPoints (baseChanged k K T)) :
      ∃ a, x = a ^ Fintype.card (Gal k) * 1 := by
    choose y hy using fun i => units_power (n := Fintype.card (Gal k)) Fintype.card_pos (b x i)
    refine ⟨b.symm y, b.injective ?_⟩
    rw [mul_one, map_pow, b.apply_symm_apply]
    exact funext fun i => (hy i).symm
  obtain ⟨n, r, hr, cover⟩ := TorusH1.finite_representatives
    (rationalConjugate k K T) (rationalConjugate_mul k K T)
    ⟨{1}, Set.finite_singleton _, fun x => ⟨1, rfl, pow x⟩⟩
    (TorusH1.finite_roots b Fintype.card_pos)
  have : FiniteDimensional k K := IsGalois.finiteDimensional_of_finite k K
  refine ⟨n, r, fun i => ⟨hr i, ⊤, inferInstance, ?_⟩, fun c hc => cover c hc.1⟩
  intro σ hσ
  rw [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hσ
  subst σ
  have h := hr i 1 1
  rw [one_mul, eq_comm, mul_eq_left] at h
  exact (map_eq_one_iff _ (MulEquiv.injective _)).mp h

/-- A finite number of projected cocycles suffices when the Galois group
is finite. Compare each fibre with the torus cohomology of the neutral component. -/
private theorem finite_commutative (Z : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (hZ : IsCommMonObj Z.X)
    (hT : IsTorus (identityComponent Z)) : HasFiniteGaloisH1 k K Z := by
  classical
  let π := rationalComponentProjection (baseChanged k K Z)
  let j := rationalPoints.map
    ((GroupScheme.baseChange (baseMap k K)).map (identityComponentι Z))
  let q (c : {c // IsFiniteGaloisCocycle k K Z c}) (σ : Gal k) := π (c.val σ)
  let D := Set.range q
  let := Fintype.ofFinite D
  choose d hd using fun a : D => a.property
  obtain ⟨n, r, hr, cover⟩ := finite_torus _ hT
  let e := Fintype.equivFin (D × Fin n)
  let rep (a : D × Fin n) (σ : Gal k) := j (r a.2 σ) * (d a.1).val σ
  refine ⟨_, fun i => rep (e.symm i), fun i =>
    ToricComponentH1.component_cocycle_product k K Z (d (e.symm i).1).property (hr (e.symm i).2), ?_⟩
  intro c hc
  let a : D := ⟨q ⟨c, hc⟩, Set.mem_range_self _⟩
  obtain ⟨b, hb, hdiff⟩ := ToricComponentH1.component_cocycle_difference k K Z c
    (d a).val hc (d a).property (fun σ => congrFun (hd a).symm σ)
  obtain ⟨i, t, ht⟩ := cover b hb
  refine ⟨e (a, i), j t, fun σ => ?_⟩
  simp only [e.symm_apply_apply]
  change c σ = (j t)⁻¹ * (j (r i σ) * (d a).val σ) * rationalConjugate k K Z σ (j t)
  have hn : j (rationalConjugate k K (identityComponent Z) σ t) =
      rationalConjugate k K Z σ (j t) :=
    (rationalConjugate_naturality k K (identityComponentι Z) σ t).symm
  have h : j (b σ) = c σ / (d a).val σ := hdiff σ
  rw [ht, map_mul, map_mul, map_inv, hn] at h
  rw [div_eq_iff_eq_mul.mp h.symm]
  ac_rfl

end FiniteGalois

private theorem regular_cohomology {F : Type u} [Field F] [NumberField F] (v : Place F)
    (A : Space (Geometric.AtPlace F v)) (p : A.Point) (m : RegularModel A.twist p.val) :
    A.FiniteCentralizerCohomology p := by
  refine ⟨m.toSemisimpleModel, ?_⟩
  cases v with
  | inl w =>
    let : Finite (Gal (Geometric.AtPlace F (.inl w))) := GaloisCohomology.finite_closureGalois w
    exact finite_commutative m.Z m.commutative m.torus
  | inr w =>
    let : ValuativeRel (Geometric.AtPlace F (.inr w)) := FiniteCompletion.valuativeRel w
    let : IsNonarchimedeanLocalField (Geometric.AtPlace F (.inr w)) :=
      FiniteCompletion.isNonarchimedeanLocalField w
    exact localToricComponentH1Finiteness _ _ m.Z m.commutative m.torus

section Local

variable {k : Type u} [Field k] {A : Space k}

local notation "extPt" => rationalExtend k (AlgebraicClosure k) A.group
local notation "coeff" => baseChangeCoeffEquiv k (AlgebraicClosure k) A.group

private theorem endpoint_iff (p q : rationalPoints A.group) (x : Bar A) :
    (StableRepresentatives.twistK A.twist).conj x (extPt p) = extPt q ↔
      endpoint A.twist p (coeff x) = geometricPoint q := by
  rw [← (coeff).injective.eq_iff]
  change coeff (x⁻¹ * extPt p * rationalPoints.map
    ((GroupScheme.baseChange (baseMap k (AlgebraicClosure k))).map A.twist.hom) x) = _ ↔ _
  rw [map_mul, map_mul, map_inv, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend, baseChangeCoeffEquiv_map]
  rfl

private def localOrbit (A : Space k) (p : rationalPoints A.group) : Set A.Point :=
  {q | ∃ g, (rationalTwist A.twist).conj g p = q.val}

private theorem localOrbit_eq {p q : rationalPoints A.group} {g : rationalPoints A.group}
    (h : (rationalTwist A.twist).conj g p = q) : localOrbit A p = localOrbit A q := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨g⁻¹ * x, by rw [← h, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hx]⟩
  · rintro ⟨x, hx⟩
    exact ⟨g * x, by rw [TwistedSpace.conj_mul, h, hx]⟩

variable [CharZero k]

private theorem rational_stable {p q : rationalPoints A.group} {g : rationalPoints A.group}
    (h : (rationalTwist A.twist).conj g p = q) : StablyConjugate A.reductive A.twist p q := by
  refine ⟨coeff (extPt g), (endpoint_iff (A := A) p q _).mp ?_, ?_⟩
  · rw [← StableRepresentatives.conj_ext, h]
  · intro σ
    have hσ : σ • geometricPoint g = geometricPoint g := GaloisPoint.conjugate_extend _ _ _ σ _
    rw [TwistedConjugacy.boundary, baseChangeCoeffEquiv_rationalExtend]
    change geometricPoint g * (σ • geometricPoint g)⁻¹ ∈ _
    rw [hσ, mul_inv_cancel]
    exact Subgroup.one_mem _

private theorem local_cover (O : A.Class)
    (h : ∃ p ∈ O.val, A.FiniteCentralizerCohomology p) :
    (Set.image (fun p : A.Point => localOrbit A p.val) O.val).Finite := by
  obtain ⟨p, hp, m, hm⟩ := h
  obtain ⟨p₀, he⟩ := O.property
  rw [← he] at hp ⊢
  let := A.reductive.isAffineHom
  let := A.reductive.smooth
  obtain ⟨n, s, _, cover⟩ := StableRepresentatives.exists_finite_family A.twist p.val
    m.represents hm
  apply (Set.finite_range fun i => localOrbit A (s i)).subset
  rintro _ ⟨q, hq, rfl⟩
  have e := (stableConjugacy A.reductive A.twist).1
  obtain ⟨x, hx, _⟩ := e.trans (e.symm hp) hq
  obtain ⟨y, rfl⟩ := (coeff).surjective x
  obtain ⟨i, g, hg⟩ := cover q.val ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
    ⟨y, (endpoint_iff (A := A) p.val q.val y).mpr hx⟩)
  exact ⟨i, localOrbit_eq (A := A) hg⟩

end Local

section Product

variable {F : Type u} [Field F] [NumberField F] {A : Space F} {V : Finset (Place F)}

private theorem orbit_same {p q : Points A V} (h : q ∈ rationalOrbit p) :
    rationalOrbit p = rationalOrbit q := by
  ext r
  change (∀ v : V, r v ∈ localOrbit (atCompletion A v) (p v).val) ↔
    ∀ v : V, r v ∈ localOrbit (atCompletion A v) (q v).val
  refine forall_congr' fun v => ?_
  obtain ⟨g, hg⟩ := h v
  rw [localOrbit_eq (A := atCompletion A v) hg]

private theorem covers (O : Classes A V) : (⋃ C ∈ rationalClasses O, C) = members O := by
  ext q
  constructor
  · intro h
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := Set.mem_iUnion₂.mp h
    intro v
    obtain ⟨g, hg⟩ := hq v
    obtain ⟨s, hs⟩ := (O v).property
    have hv := hp v
    rw [← hs] at hv ⊢
    exact (stableConjugacy _ _).1.trans hv (rational_stable (A := atCompletion A v) hg)
  · intro h
    exact Set.mem_biUnion (Set.mem_image_of_mem rationalOrbit h)
      (fun _ => ⟨1, twistedSpace_conj_one _ _⟩)

private theorem disjoint_orbits (O : Classes A V) : (rationalClasses O).PairwiseDisjoint id := by
  rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩ hne
  exact Set.disjoint_left.mpr fun _ hp hq => hne ((orbit_same hp).trans (orbit_same hq).symm)

private theorem finite_orbits (O : Classes A V)
    (h : ∀ v, ∃ p ∈ (O v).val, (atCompletion A v).FiniteCentralizerCohomology p) :
    (rationalClasses O).Finite := by
  let prod (C : ∀ v : V, Set (atCompletion A v).Point) : Set (Points A V) :=
    {p | ∀ v, p v ∈ C v}
  apply ((Set.Finite.pi' (t := fun v : V => Set.image
    (fun p : (atCompletion A v).Point => localOrbit (atCompletion A v) p.val) (O v).val)
    (fun v => local_cover (O v) (h v))).image prod).subset
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun v => localOrbit (atCompletion A v) (p v).val, fun v => ⟨p v, hp v, rfl⟩, rfl⟩

end Product

/-- Rational decomposition for the invariant coefficient of MW VI.5.1. -/
theorem rationalSplitting : RationalSplittingStatement.{u} := by
  intro F _ _ A V O
  refine ⟨covers O, disjoint_orbits O, finite_orbits O, fun h => finite_orbits O fun v => ?_⟩
  obtain ⟨p, hp, ⟨m⟩⟩ := h v
  exact ⟨p, hp, regular_cohomology v.val _ p m⟩

end Langlands.Stabilization.Descent.StableCorrespondence
