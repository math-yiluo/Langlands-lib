import Langlands.Stabilization.Descent.ParameterRestrictions
import Langlands.Stabilization.Descent.OrdinaryParametersProof
import Langlands.Stabilization.Descent.ParameterChangesProof
import Langlands.Stabilization.Descent.RationalSplittingProof
import Langlands.Stabilization.TwistedElliptic.EllipticFinitenessProof
import Langlands.Stabilization.TwistedElliptic.OrbitalEndpointQuasiSemisimple

/-! # The localization square for the ordinary class injection -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters StableCorrespondence Global GeometricCoefficients
open GroupScheme.GaloisPointComparison
open private orbit_same from Langlands.Stabilization.Descent.RationalSplittingProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Any lifts correcting the same cochain by the neutral centralizer give the local class. -/
private theorem LocalEvaluation.class_of_lifts {k : Type} [Field k] [CharZero k]
    {S : Space k} {B : Coordinates k} {χ : ↥S.Class ↪ Stab B} (E : LocalEvaluation S B χ)
    (b : S.Point) (y : Geom E.L.group) (p : Pair B)
    (hμ : E.T.Represents (E.D.translate y (geometricPoint b.val)) (E.mu p.mu))
    (hω : ∀ σ : Gal k, ∃ n, E.T.Carries E.T n (E.weyl (p.omega σ)).val ∧
      n * (E.D.translatedCochain y σ)⁻¹ ∈ E.L.connectedPoints (E.D.translate y (geometricPoint b.val))) :
    χ ⟨_, Set.mem_range_self b⟩ = p.classOf := by
  obtain ⟨q, hq, hμ', hω'⟩ := E.evaluate b y ⟨hμ.choose, hμ.choose_spec.1⟩
  have hm := E.mu.injective (E.T.represents_unique E.geometric hμ hμ')
  refine hq.symm.trans (Eq.symm ((Pair.classOf_eq_iff p q).mpr ?_))
  refine ⟨1, by simpa using hm, fun σ => ?_⟩
  obtain ⟨n, hn, hd⟩ := hω σ
  obtain ⟨m, hm, he⟩ := hω' σ
  refine ⟨q.omega σ * (p.omega σ)⁻¹, E.central _ _ hμ' _ (m * n⁻¹) ?_ ?_, by simp⟩
  · simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
      mul_mem he (inv_mem hd)
  · rw [map_mul, map_inv]
    exact hn.symm.trans hm

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {I : Input F V}
  {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm I.X.twist L} {M : Model A D}
  {C : Comparison M}

/-- Scalar extension realizes the diagonal coordinate at either kind of place. -/
private theorem diagonal_coord (a : I.Point) (v : Place F) :
    I.coord v (rationalExtend F (Geometric.AtPlace F v) I.G a.val) = I.diagonal a v := by
  let f := CommAlgCat.ofHom (Algebra.ofId F (Adeles F))
  let g := CommAlgCat.ofHom (adeleProjection F v)
  change _ = I.G.affinePointMap g (I.G.affinePointMap f (rationalCoeffEquiv F I.G a.val))
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
  cases v with
  | inl w => exact baseChangeCoeffEquiv_rationalExtend F w.Completion I.G a.val
  | inr w => exact baseChangeCoeffEquiv_rationalExtend F (FiniteCompletion F w) I.G a.val

/-- Compose the transporter of an ordinary prenorm with that of its association. -/
private theorem exists_readout (a : MW.Semisimple I.X.twist) (A : MW.Frame L)
    (D : TwistedInnerForm I.X.twist L) : ∃ x p, Readout a x (p : MW.Parameter A D) := by
  obtain ⟨X, y, hy, _⟩ := prenormExistence I.X.group.reductive I.X.twist L D a.val a.property
  obtain ⟨p, z, hμ, _⟩ := (mwAssociation A D).1 X
  have hx : D.translate (z * y) (geometricPoint a.val) ∈ A.T.incl.range := by
    unfold TwistedInnerForm.translate
    rw [mul_inv_rev, Endoscopy.TwistedSpace.conj_mul, ← TwistedInnerForm.translate, hy]
    exact MW.Frame.mem_of_represents hμ
  exact ⟨z * y, ((ordinaryParameters I.X.group.reductive A D).2.2.1 a _ hx).exists⟩

/-- Extend a given readout, including its normalizer lifts, along the common chart. -/
private theorem CommonPlace.restrict_readout (C : Comparison M) {B : Coordinates F}
    {e : M.coords = B} {v : Place F} {U : Coordinates (Geometric.AtPlace F v)}
    {r : Change B U} {χ : ↥(atCompletion I.X.space v).Class ↪ Stab U}
    (H : CommonPlace e v r χ) (hr : r.IsRestriction)
    (a : I.Point) (b : (atCompletion I.X.space v).Point) (hb : I.coord v b.val = I.diagonal a v)
    (s : MW.Semisimple I.X.twist) (hs : s.val = a.val)
    (x : Geom L.group) (p : MW.Parameter A D) (hp : Readout s x p) :
    χ ⟨_, Set.mem_range_self b⟩ = r.onStab (reindex e (C.pair p.val).classOf) := by
  cases e
  have ht : H.extend (D.translate x (geometricPoint s.val)) =
      H.data.D.translate (H.extend x) (geometricPoint b.val) := by
    change H.extend (x⁻¹⁻¹ * D.phi (geometricPoint s.val) * geomAut L.twist x⁻¹) = _
    rw [hs, map_mul, map_mul, H.point a b hb, H.twist, map_inv, map_inv]
    rfl
  have hc (σ : Gal (Geometric.AtPlace F v)) : H.extend (D.translatedCochain x (r.restrict σ)) =
      H.data.D.translatedCochain (H.extend x) σ := by
    unfold TwistedInnerForm.translatedCochain
    rw [map_mul, map_mul, map_inv, H.cochain, H.gal]
  obtain ⟨hm, hw, _⟩ := (parameterChanges C).restrict v r hr p
  apply H.data.class_of_lifts b (H.extend x) (r.onPair (C.pair p.val))
  · obtain ⟨t, hq, hμ⟩ := hp.1
    refine ⟨H.torus t, (H.incl t).symm.trans ((congrArg H.extend hq).trans ht), ?_⟩
    rw [hm, ← hμ]
    exact H.conorm t
  · intro σ
    obtain ⟨n, hn, _, hd⟩ := hp.2 (r.restrict σ)
    refine ⟨H.extend n, ?_, ?_⟩
    · rw [hw]
      exact H.carries (value p.val (r.restrict σ)) n hn
    · have h := H.connected _ _ hd
      rw [map_mul, map_inv, hc, ht] at h
      exact h

/-- The rational point in the local chart is the extension of the underlying point. -/
private theorem point_square (P : I.Parameters) (J : ClassComparison I.X.group.reductive C)
    (e : M.coords = P.source) (v : Place F) {U : Coordinates (Geometric.AtPlace F v)}
    (r : Change P.source U) (χ : ↥(atCompletion I.X.space v).Class ↪ Stab U)
    (hr : r.IsRestriction) (H : CommonPlace e v r χ) (a : I.Point) :
    ∃ b : (atCompletion I.X.space v).Point, I.coord v b.val = I.diagonal a v ∧
      χ ⟨_, Set.mem_range_self b⟩ = r.onStab ((withClasses P J e).chi (orbitClass a)) := by
  let s := J.point.symm a
  have ha : J.point s = a := J.point.apply_symm_apply a
  have hs : s.val = a.val := (J.point_val s).symm.trans (congrArg Subtype.val ha)
  have hq : IsQuasiSemisimple I.X.twist a.val := hs ▸ s.property
  let b : (atCompletion I.X.space v).Point :=
    ⟨_, CompactClasses.semisimple_of_quasi (hq.fieldExtension I.X.group.reductive
      (Geometric.AtPlace F v))⟩
  have hb : I.coord v b.val = I.diagonal a v := diagonal_coord a v
  obtain ⟨x, p, hp⟩ := exists_readout (I := I) s A D
  refine ⟨b, hb, ?_⟩
  have hχ := J.compute s x p hp
  rw [ha] at hχ
  change _ = r.onStab (reindex e (J.chiDesc (orbitClass a)))
  rw [hχ]
  exact H.restrict_readout C hr a b hb s hs x p hp

private theorem mem_class_iff {k : Type} [Field k] [CharZero k] {S : Space k}
    (b : S.Point) (O : ↥S.Class) :
    b ∈ O.val ↔ (⟨_, Set.mem_range_self b⟩ : ↥S.Class) = O := by
  obtain ⟨_, a, rfl⟩ := O
  have E := (stableConjugacy S.reductive S.twist).1
  constructor
  · intro h
    exact Subtype.ext (Set.ext fun _ => ⟨E.trans h, E.trans (E.symm h)⟩)
  · intro h
    have he : S.orbit b = S.orbit a := congrArg Subtype.val h
    change b ∈ S.orbit a
    rw [← he]
    exact E.refl b.val

/-- Test a rational orbit at any one of its representatives. -/
private theorem rational_index {S : Space F} (O : Classes S V)
    {c : ↥(Set.range (rationalOrbit (A := S) (V := V)))} {p : Points S V} (hp : p ∈ c.val) :
    c.val ∈ rationalClasses O ↔ p ∈ members O := by
  constructor
  · intro hc
    rw [← (rationalSplitting F S V O).1]
    exact Set.mem_biUnion hc hp
  · intro h
    obtain ⟨_, q, rfl⟩ := c
    exact ⟨p, h, (orbit_same (p := q) hp).symm⟩

/-- The pointwise squares identify the two indexing conditions on global rational classes. -/
private theorem product_square (Q : I.Parameters)
    (h : ∀ (v : V) (a : I.Point), ∃ b : (atCompletion I.X.space v.val).Point,
      I.coord v.val b.val = I.diagonal a v.val ∧
        Q.localChi v ⟨_, Set.mem_range_self b⟩ = (Q.restriction v).onStab (Q.chi (orbitClass a))) :
    ∀ (c : I.GlobalClass) (O : I.Class),
      (Q.atV c).val ∈ rationalClasses O ↔ Q.label c ∈ Q.fibre O := by
  rintro ⟨_, a, rfl⟩ O
  obtain ⟨p, hp, hcoord⟩ := Q.projects a
  have he : Q.stableClass ⟨_, Set.mem_range_self a⟩ = orbitClass a :=
    Subtype.ext (Q.stableClass_eq a)
  rw [rational_index O hp]
  change (∀ v, p v ∈ (O v).val) ↔ Q.loc (Q.chi (Q.stableClass ⟨_, Set.mem_range_self a⟩)) = Q.chiV O
  rw [he, funext_iff]
  refine forall_congr' fun v => ?_
  obtain ⟨b, hb, hχ⟩ := h v a
  have hbp : b = p v := Subtype.ext ((I.coord v.val).injective (hb.trans (congrFun hcoord v).symm))
  rw [hbp] at hχ
  change _ ↔ (Q.restriction v).onStab (Q.chi (orbitClass a)) = Q.localChi v (O v)
  rw [← hχ, (Q.localChi v).injective.eq_iff]
  exact mem_class_iff _ _

/-- Localization of the ordinary injection, on points, on the product over `V`, and outside `V`. -/
theorem parameterRestrictions : ParameterRestrictionsStatement := by
  intro F _ _ V I P L A D M C J e Q
  refine ⟨point_square P J e, fun h => product_square Q ?_, ?_⟩
  · intro v a
    exact point_square P J e v.val (P.restriction v) (P.localChi v) (P.isRestriction v)
      (h v).some a
  · intro R h a v hv
    exact point_square P J e (.inr v) (R.restriction v) (R.chi v) (R.isRestriction v)
      (h v hv).some a

end Langlands.Stabilization.Descent.PrenormParameters
