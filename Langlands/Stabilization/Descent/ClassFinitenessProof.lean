import Langlands.Stabilization.Descent.ClassFiniteness
import Langlands.Stabilization.Descent.StableSplittingProof
import Langlands.Global.PrimitiveAdelicMinimum
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Stable class bounds by geometric splitting and adelic discreteness -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TwistedElliptic
open GroupScheme.GaloisPointComparison StableCorrespondence

private theorem local_splitting {F : Type} [Field F] [NumberField F] (v : Place F)
    (B : Space (Geometric.AtPlace F v)) (q : B.Point) :
    (stableClassesInOrbit B.reductive B.twist q.val).Finite := by
  cases v with
  | inl w =>
    let : Finite (Gal (Geometric.AtPlace F (.inl w))) := GaloisCohomology.finite_closureGalois w
    exact stableSplitting.1 _ _ B.reductive B.twist q.val
  | inr w =>
    let : ValuativeRel (Geometric.AtPlace F (.inr w)) := FiniteCompletion.valuativeRel w
    let : IsNonarchimedeanLocalField (Geometric.AtPlace F (.inr w)) :=
      FiniteCompletion.isNonarchimedeanLocalField w
    exact stableSplitting.2 _ _ B.reductive B.twist q.val

section Local

variable {k : Type} [Field k] {A B : Space k}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure k)
local notation "coeff" => baseChangeCoeffEquiv k (AlgebraicClosure k)

private abbrev extPoint (A : Space k) (p : A.Point) : Bar A :=
  baseChangeBasePoint (toAlgebraicClosure k) A.group p.val

private abbrev geomTwist (A : Space k) := rationalTwist ((bc).mapIso A.twist)

private theorem coeff_extPoint (p : A.Point) :
    coeff A.group (extPoint A p) = geometricPoint p.val := by
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left]
  change (baseChangeBasePoint (toAlgebraicClosure k) A.group p.val).left ≫ _ =
    baseMap k (AlgebraicClosure k) ≫ (rationalCoeffEquiv k A.group p.val).left
  rw [rationalCoeffEquiv_left]
  exact baseChangeBasePoint_fst _ _ _

private theorem conj_endpoint (p q : A.Point) (x : Bar A) :
    (geomTwist A).conj x (extPoint A p) = extPoint A q ↔
      endpoint A.twist p.val (coeff A.group x) = geometricPoint q.val := by
  rw [← (coeff A.group).injective.eq_iff, coeff_extPoint q]
  change coeff A.group (x⁻¹ * extPoint A p * rationalPoints.map ((bc).map A.twist.hom) x) = _ ↔ _
  rw [map_mul, map_mul, map_inv, coeff_extPoint p,
    baseChangeCoeffEquiv_map k (AlgebraicClosure k) A.twist.hom x]
  rfl

variable [CharZero k]

private theorem orbit_eq {P : B.Class} {q : B.Point} (hq : q ∈ P.val) : P.val = B.orbit q := by
  obtain ⟨s, hs⟩ := P.property
  rw [← hs] at hq ⊢
  have e := (stableConjugacy B.reductive B.twist).1
  exact Set.ext fun _ => ⟨fun h => e.trans (e.symm hq) h, fun h => e.trans hq h⟩

private def above (A : Space k) (p : A.Point) : Set A.Class :=
  {O | ∃ q ∈ O.val, SameOrbit A p q}

private theorem finite_above (p : A.Point)
    (h : (stableClassesInOrbit A.reductive A.twist p.val).Finite) : (above A p).Finite := by
  let restrict : Set (rationalPoints A.group) → Set A.Point := fun s => Subtype.val ⁻¹' s
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn (h.image restrict)
  rintro O ⟨q, hq, x, hx⟩
  exact ⟨{r | StablyConjugate A.reductive A.twist q.val r},
    ⟨q.val, x, hx, rfl⟩, (orbit_eq hq).symm⟩

private theorem reverse_finite (D : Data A B) (P : B.Class)
    (hs : ∀ p : A.Point, (stableClassesInOrbit A.reductive A.twist p.val).Finite) :
    {O : A.Class | P ∈ fibre D O}.Finite := by
  let := A.reductive.isAffineHom
  let := B.reductive.isAffineHom
  obtain ⟨q₀, hq₀⟩ := P.property
  have fixTarget (O : A.Class) (hO : P ∈ fibre D O) :
      ∃ p ∈ O.val, D.chart.Related (extPoint B q₀) (extPoint A p) := by
    obtain ⟨p, hp, q, hq, t, g, x, _, hg, hx⟩ := hO
    rw [← hq₀] at hq
    obtain ⟨z, hz, _⟩ := (stableConjugacy B.reductive B.twist).1.symm hq
    obtain ⟨w, rfl⟩ := (coeff B.group).surjective z
    refine ⟨p, hp, t, g, x * w, hg, ?_⟩
    rw [TwistedSpace.conj_mul, hx]
    exact (conj_endpoint q q₀ w).mpr hz
  rcases {O : A.Class | P ∈ fibre D O}.eq_empty_or_nonempty with h | ⟨O₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨p₀, _, hp₀⟩ := fixTarget O₀ h₀
  refine (finite_above p₀ (hs p₀)).subset ?_
  intro O hO
  obtain ⟨p, hp, h⟩ := fixTarget O hO
  obtain ⟨x, hx⟩ := normClass _ _ _ _ D.chart D.weyl _ _ _ hp₀ h
  exact ⟨p, hp, coeff A.group x, (conj_endpoint p₀ p x).mp hx⟩

end Local

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}

namespace Input

private def atValue (I : A.Invariants) (z : PrimitiveAdelicHeight.Vector F I.n) : Set A.Class :=
  {O | ∃ p ∈ members O, ∃ k, I.eval (A.realization p, k) = z}

private theorem finite_atValue (I : A.Invariants) (z : PrimitiveAdelicHeight.Vector F I.n) :
    (atValue I z).Finite := by
  rcases (atValue I z).eq_empty_or_nonempty with h | ⟨_, p, _, k, hp⟩
  · rw [h]
    exact Set.finite_empty
  have hf : (Set.pi Set.univ fun v : V => above (atCompletion A.X.space v.val) (p v)).Finite :=
    Set.Finite.pi (fun v => finite_above _ (local_splitting v.val _ _))
  refine hf.subset ?_
  rintro O ⟨q, hq, l, hl⟩ v _
  exact ⟨q v, hq v, I.separates p q k l (hp.trans hl.symm) v⟩

private theorem represented {a : A.Point} (ha : A.IntegralOutside a) :
    ∃ k : A.Outside, A.Represents k a := by
  have h (v : {v : Place F // v ∉ V}) :
      ∃ k : ↥(A.levelGroup v.val), ∃ g : PlaceGroupPoints F A.G v.val,
        g * A.diagonal a v.val *
          (A.G.affinePointsTarget A.X.twist.hom (placeCompletion F v.val) g)⁻¹ =
          k.val * A.origin v.val := by
    obtain ⟨g, k, hk, he⟩ := ha _ v.property
    exact ⟨⟨k, hk⟩, g, he⟩
  exact Classical.axiomOfChoice h

private theorem finite_integral (hK : A.GoodLevels) (I : A.Invariants)
    (C : Set A.Product) (hC : IsCompact C) : (A.IntegralClasses C).Finite := by
  let : ∀ v : {v : Place F // v ∉ V}, CompactSpace ↥(A.levelGroup v.val) :=
    fun v => isCompact_iff_compactSpace.mp (hK.1 v.val)
  have h := PrimitiveAdelicHeight.finite_inter_rational_range F I.n _
    ((hC.prod (isCompact_univ (X := A.Outside))).image I.continuous)
  refine (h.biUnion (t := atValue I) (fun z _ => finite_atValue I z)).subset ?_
  rintro O ⟨⟨p, hp, hc⟩, a, ha, hi⟩
  obtain ⟨k, hk⟩ := represented hi
  exact Set.mem_biUnion (x := I.eval (A.realization p, k))
    ⟨⟨(A.realization p, k), ⟨hc, Set.mem_univ _⟩, rfl⟩, I.principal O p hp a ha k hk⟩
    ⟨p, hp, k, rfl⟩

end Input

theorem classFiniteness : ClassFinitenessStatement := by
  intro F _ _ V A
  constructor
  · rintro hK ⟨I⟩
    exact Input.finite_integral hK I
  · intro B D P
    exact Set.Finite.pi' (t := fun v => {O | P v ∈ fibre (D v) O}) fun v =>
      reverse_finite (D v) (P v) (local_splitting v.val _)

end Langlands.Stabilization.Descent.GeometricCoefficients
