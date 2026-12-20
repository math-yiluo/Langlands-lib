import Langlands.Ngo.Nonstandard.StableTrace
import Langlands.Ngo.Counting.DegreeSchemeProof

/-! # Stable Frobenius power traces over finite extensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint GaloisPointComparison AlgebraicGeometry.PointTopology

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X)

/-- Alternating trace of the powers of one family of Frobenius operators on
the invariant subspaces over the original ground field. -/
def stablePowerTrace (n : ℕ) : PadicAlgCl ℓ :=
  degreeCharacterTrace ℓ k G a 1 (stableFrobenius ℓ k G a) n

theorem stablePowerTrace_one : stablePowerTrace ℓ k G a 1 = stableTrace ℓ k G a := by
  simp only [stablePowerTrace, stableTrace, degreeCharacterTrace, characterTrace, pow_one]

/-- The stable degree mass computes the trace of a power of geometric
Frobenius. The coefficient identification is arbitrary. -/
theorem stablePowerTrace_eq (n : ℕ) (hn : 0 < n)
    (hf : GroupoidCardinality.IsFinite (DegreeTwists k G a n)) (j : PadicAlgCl ℓ ≃+* ℂ) :
    j (stablePowerTrace ℓ k G a n) =
      degreeMass k G a (1 : geometricPoints k G →* ℂˣ) (fun _ => rfl) n hf := by
  obtain ⟨h, hc⟩ := degreeScheme ℓ k G X a
  obtain ⟨F, hF, ht⟩ := hc 1 (fun _ => rfl)
  have he : stableFrobenius ℓ k G a = F := by
    funext i
    apply LinearEquiv.ext
    intro v
    exact Subtype.ext ((isCharacterFrobenius_stable ℓ k G a i v).trans (hF i v).symm)
  unfold stablePowerTrace
  rw [he]
  change j (degreeCharacterTrace ℓ k G a ((1 : componentGroup k G →* (PadicAlgCl ℓ)ˣ).comp
    (componentProjection k G)) F n) = _
  rw [← ht n hn]
  simp only [degreeMass, GroupoidCardinality.weightedCard, map_mul, map_natCast, map_sum, map_div₀,
    twistWeight, MonoidHom.comp_apply, MonoidHom.one_apply, Units.val_one, map_one]

omit [QuasiCompact G.X.hom] [Finite k] [Fact (ringChar k).Prime]
    [Fact (ringChar (AlgebraicClosure k)).Prime] in
/-- An isomorphism from a scalar extension transports the neutral order. -/
theorem neutralOrder_eq_of_baseChangeIso (E : Type u) [Field E] [Algebra k E] [Finite E]
    (H : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType H.X.hom]
    (q : ((GroupScheme.baseChange (Spec.algebraMap k E)).obj G.toGrp) ≅ H.toGrp) :
    neutralOrder k G E = neutralOrder E H E := by
  let r := IdentityComponent.FiniteType.specMap (algebraMap k E)
  let i := (GroupScheme.baseChange r).map (finiteTypeIdentityComponentι G.toGrp)
  let j := i ≫ q.hom
  have : IsIso q.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget (Over (Spec (.of E)))) ⋙ (Over.forget _)).map q.hom))
  have : IsOpenImmersion i.hom.hom.left := by unfold i r; infer_instance
  have : IsClosedImmersion i.hom.hom.left := by unfold i r; infer_instance
  have : IsOpenImmersion j.hom.hom.left := by
    change IsOpenImmersion (i.hom.hom.left ≫ q.hom.hom.hom.left)
    infer_instance
  have : IsClosedImmersion j.hom.hom.left := by
    change IsClosedImmersion (i.hom.hom.left ≫ q.hom.hom.hom.left)
    infer_instance
  let e := IdentityComponent.FiniteType.isoOfIsOpenImmersion H.toGrp j
  let g := (Grp.forget (Over (Spec (.of E)))).mapIso e
  exact Nat.card_congr (((baseChangeCoeffEquiv k E (finiteTypeIdentityComponent G.toGrp)).symm.toEquiv.trans
    (Iso.homCongr (Iso.refl _) g)).trans (rationalCoeffEquiv E (finiteTypeIdentityComponent H.toGrp)).toEquiv)

/-- Compare powers with the trace on a possibly different action over the
extension, using equivariant isomorphisms of the scalar extensions. -/
theorem stablePowerTrace_eq_of_iso (E : Type u) [Field E] [Algebra k E] [Finite E]
    [Fact (ringChar E).Prime] [Fact (ringChar E ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure E)).Prime] [Fact (ringChar (AlgebraicClosure E) ≠ ℓ)]
    (H : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom]
    {Y : Over (Spec (.of E))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b : SchemeAction H.toGrp Y)
    (q : ((GroupScheme.baseChange (Spec.algebraMap k E)).obj G.toGrp) ≅ H.toGrp)
    (f : (Over.pullback (Spec.algebraMap k E)).obj X ≅ Y)
    (eqv : IsActionMap (Lie.pullAction (Spec.algebraMap k E) a) b q.hom f.hom) :
    stablePowerTrace ℓ k G a (Module.finrank k E) = stableTrace ℓ E H b := by
  obtain ⟨hf, _⟩ := degreeScheme ℓ k G X a
  obtain ⟨hb, _⟩ := schemeTrace ℓ E H Y b
  let j := GaloisRepresentation.padicAlgClComplexEquiv ℓ
  apply j.injective
  rw [stablePowerTrace_eq ℓ k G a _ Module.finrank_pos (hf _ Module.finrank_pos),
    stableDegreeMass_eq_of_iso k G a E H b q f eqv _ hb, stableTrace_eq ℓ E H b hb,
    neutralOrder_eq_of_baseChangeIso k G E H q]

/-- All powers agree on the two stable summands for geometric torsors with
isogenous neutral groups. -/
theorem stablePowerTrace_eq_of_torsors (H : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom]
    {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (b : SchemeAction H.toGrp Y) (ha : IsGeometricTorsor k G a) (hb : IsGeometricTorsor k H b)
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] (n : ℕ) (hn : 0 < n) :
    stablePowerTrace ℓ k G a n = stablePowerTrace ℓ k H b n := by
  let j := GaloisRepresentation.padicAlgClComplexEquiv ℓ
  apply j.injective
  rw [stablePowerTrace_eq ℓ k G a n hn (finite_of_geometricTorsor k G a ha n),
    stablePowerTrace_eq ℓ k H b n hn (finite_of_geometricTorsor k H b hb n)]
  exact degreeMass_eq_of_geometricTorsors k G H a b ha hb q n hn

end Langlands.Ngo.Nonstandard
