import Langlands.Stabilization.Descent.EndoscopicClasses
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.Stabilization.Descent.StableSplittingProof
import Langlands.Stabilization.Descent.NormParametersProof

/-! # Finiteness of the endoscopic stable classes over a product of local fields -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.StableCorrespondence

open Global GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TwistedElliptic
open GroupScheme.GaloisPointComparison

universe u

section Inner

variable {S T U : Scheme.{u}} {G : GroupScheme S}

private def IsInnerMap (f : G ⟶ G) : Prop :=
  ∃ p : Over.mk (𝟙 S) ⟶ G.X, f = (G.innerIso p).hom

private theorem inner_transport {H : GroupScheme S} (j : G ≅ H)
    {f : G ⟶ G} {g : H ⟶ H} (he : f ≫ j.hom = j.hom ≫ g) (hf : IsInnerMap f) :
    IsInnerMap g := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p ≫ j.hom.hom.hom, (cancel_epi j.hom).mp
    (he.symm.trans (innerIso_hom_comp j.hom p))⟩

private theorem inner_comp (a : T ⟶ S) (b : U ⟶ T) (f : G ⟶ G) :
    IsInnerMap ((GroupScheme.baseChange (b ≫ a)).map f) ↔
      IsInnerMap ((GroupScheme.baseChange b).map ((GroupScheme.baseChange a).map f)) := by
  let j := ((Functor.mapGrpNatIso (Over.pullbackComp b a)) ≪≫ Functor.mapGrpCompIso)
  exact ⟨inner_transport (j.app G) (j.hom.naturality f),
    inner_transport (j.symm.app G) (j.inv.naturality f)⟩

private theorem map_iterate (b : T ⟶ S) (α : G ≅ G) (n : ℕ) :
    let B := GroupScheme.baseChange b
    B.map ((fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G)).hom =
      ((fun a : B.obj G ≅ B.obj G => a ≪≫ B.mapIso α)^[n] (Iso.refl _)).hom := by
  intro B
  induction n with
  | zero => exact B.map_id G
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Iso.trans_hom, Iso.trans_hom, Functor.map_comp, ih]
    rfl

private theorem inner_extend (a : T ⟶ S) (b : U ⟶ T) (f : G ⟶ G)
    (h : IsInnerMap ((GroupScheme.baseChange a).map f)) :
    IsInnerMap ((GroupScheme.baseChange (b ≫ a)).map f) := by
  obtain ⟨p, hp⟩ := h
  apply (inner_comp a b f).mpr
  rw [hp]
  exact ⟨_, baseChange_innerIso_hom b p⟩

end Inner

private theorem outer_order_extend {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    (h : FiniteGeometricOuterOrder α) :
    FiniteGeometricOuterOrder ((GroupScheme.baseChange (Spec.algebraMap F L)).mapIso α) := by
  let i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let b := Spec.map (CommRingCat.ofHom i.toRingHom)
  have e : b ≫ toAlgebraicClosure F = toAlgebraicClosure L ≫ Spec.algebraMap F L := by
    unfold b toAlgebraicClosure Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact i.commutes x
  obtain ⟨n, hn, p, hp⟩ := h
  let f := ((fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G)).hom
  have hf : IsInnerMap ((GroupScheme.baseChange (toAlgebraicClosure F)).map f) := by
    exact ⟨p, (map_iterate _ α n).trans (congrArg Iso.hom hp)⟩
  have he := inner_extend _ b f hf
  rw [e, inner_comp] at he
  obtain ⟨q, hq⟩ := he
  refine ⟨n, hn, q, Iso.ext ?_⟩
  unfold f at hq
  rw [map_iterate, map_iterate] at hq
  exact hq

section Local

variable {k : Type u} [Field k] {A B : Space k}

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

/-- Stable classes of rational points conjugate to a prescribed geometric point. -/
private def overPoint (B : Space k) (y : Bar B) : Set B.Class :=
  {P | ∃ q ∈ P.val, ∃ x, (geomTwist B).conj x y = extPoint B q}

private theorem finite_overPoint
    (hs : ∀ q : B.Point, (stableClassesInOrbit B.reductive B.twist q.val).Finite) (y : Bar B) :
    (overPoint B y).Finite := by
  rcases (overPoint B y).eq_empty_or_nonempty with h | ⟨P₀, q₀, _, x₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  let restrict : Set (rationalPoints B.group) → Set B.Point := fun s => Subtype.val ⁻¹' s
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    ((hs q₀).image restrict)
  rintro P ⟨q, hq, x, hx⟩
  refine ⟨{r | StablyConjugate B.reductive B.twist q.val r},
    ⟨q.val, coeff B.group (x₀⁻¹ * x), (conj_endpoint q₀ q _).mp ?_, rfl⟩, (orbit_eq hq).symm⟩
  rw [← h₀, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hx]

private theorem finite_fibre (D : Data A B) (O : A.Class)
    (ha : FiniteGeometricOuterOrder A.twist)
    (hs : ∀ q : B.Point, (stableClassesInOrbit B.reductive B.twist q.val).Finite) :
    (fibre D O).Finite := by
  obtain ⟨p₀, hp₀⟩ := O.property
  let := A.reductive.isAffineHom
  let := B.reductive.isAffineHom
  have h := normParametersFinite _ _ _ _ _ D.chart ha (extPoint A p₀)
  refine (h.biUnion (t := fun u => overPoint B (D.chart.targetT u * D.chart.e'))
    (fun _ _ => finite_overPoint hs _)).subset ?_
  rintro P ⟨p, hp, q, hq, t, g, x, _, hg, hx⟩
  rw [← hp₀] at hp
  obtain ⟨z, hz, _⟩ := (stableConjugacy A.reductive A.twist).1.symm hp
  obtain ⟨w, rfl⟩ := (coeff A.group).surjective z
  refine Set.mem_biUnion (x := D.chart.ξPoints t) ⟨t, g * w, rfl, ?_⟩ ⟨q, hq, x, hx⟩
  rw [TwistedSpace.conj_mul, hg]
  exact (conj_endpoint p p₀ w).mpr hz

end Local

private theorem local_splitting {F : Type u} [Field F] [NumberField F] (v : Place F)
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

/-- The union of MW VI.5.1 is indexed by finitely many stable classes. -/
theorem endoscopicClassesFinite : EndoscopicClassesStatement.{u} := by
  intro F _ _ A B ha V D O
  exact Set.Finite.pi' (t := fun v => fibre (D v) (O v)) fun v =>
    finite_fibre (D v) (O v) (outer_order_extend _ ha) (local_splitting v.val _)

end Langlands.Stabilization.Descent.StableCorrespondence
