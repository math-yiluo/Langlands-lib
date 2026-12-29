import Langlands.Endoscopy.Global.AuxiliaryDualModels
import Langlands.Stabilization.Ordinary.EllipticComparison
import Langlands.Stabilization.Singular.GeometricTwistProof
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.GroupScheme.Reductive.RootDatumBaseChangeProof
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Rational.RelativeWeylAbsoluteRestrictionProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Endoscopy.Weighted.LocalModelChamber

/-! # Dual models on inner forms and after localization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Stabilization.Singular Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Global
namespace DualExtension

variable {F K : Type} [Field F] [Field K]
  {G : GroupScheme (Spec (CommRingCat.of F))} {H : GroupScheme (Spec (CommRingCat.of K))}
  {L : MatrixLGroup (Field.absoluteGaloisGroup F)}

local notation "E" => AlgebraicClosure F
local notation "M" => AlgebraicClosure K
local notation "bF" => algebraBaseMap F E
local notation "bK" => algebraBaseMap K M
local notation "TF" => CommGroupScheme.baseChange bF
local notation "TK" => CommGroupScheme.baseChange bK
local notation "GF" => GroupScheme.baseChange bF
local notation "GK" => GroupScheme.baseChange bK

section Matrix

variable {a : Choice F G} {b c : Choice K H}

/-- Pull back characters of the cocharacter lattice along a change of coordinates. -/
def pull (e : a.lattice E ≃+ b.lattice M) : TorusDualPoints b ≃* TorusDualPoints a where
  toFun z := z.comp e.toAddMonoidHom.toMultiplicative
  invFun z := z.comp e.symm.toAddMonoidHom.toMultiplicative
  left_inv z := by
    refine MonoidHom.ext fun x => ?_
    change z (ofAdd (e (e.symm x.toAdd))) = z x
    rw [AddEquiv.apply_symm_apply, ofAdd_toAdd]
  right_inv z := by
    refine MonoidHom.ext fun x => ?_
    change z (ofAdd (e.symm (e x.toAdd))) = z x
    rw [AddEquiv.symm_apply_apply, ofAdd_toAdd]
  map_mul' _ _ := rfl

/-- Only comparisons of the reference torus with itself are needed as input. -/
def SelfComparison (a : Choice F G) (L : MatrixLGroup (Field.absoluteGaloisGroup F))
    (j : TorusDualPoints a →* ComplexGL L.n) : Prop :=
  ∀ p : (TF).obj a.torus ≅ (TF).obj a.torus,
    (∃ n, a.IsConjugationComparison E a n p) ↔
      ∃ x ∈ L.dual, ∀ z, x * j z * x⁻¹ = j (dualPullback a a p.hom z)

/-- Comparison of transported embeddings reduces to comparison at the reference torus. -/
theorem compare_pull {j : TorusDualPoints a →* ComplexGL L.n} (hj : SelfComparison a L j)
    (e : a.lattice E ≃+ b.lattice M) (d : a.lattice E ≃+ c.lattice M)
    (p : (TF).obj a.torus ≅ (TF).obj a.torus) (q : (TK).obj b.torus ≅ (TK).obj c.torus)
    (h : ∀ ν : a.lattice E, d (ν ≫ p.hom) = e ν ≫ q.hom) :
    (∃ n, a.IsConjugationComparison E a n p) ↔
      ∃ x ∈ L.dual, ∀ z, x * j (pull d z) * x⁻¹ = j (pull e (dualPullback b c q.hom z)) := by
  rw [hj p]
  have comm (z : TorusDualPoints c) :
      dualPullback a a p.hom (pull d z) = pull e (dualPullback b c q.hom z) := by
    refine MonoidHom.ext fun y => ?_
    change z (ofAdd (d (y.toAdd ≫ p.hom))) = z (ofAdd (e y.toAdd ≫ q.hom))
    rw [h]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor
  · intro hx z
    rw [hx, comm]
  · intro hx z
    obtain ⟨w, rfl⟩ := (pull d).surjective z
    rw [comm, hx]

/-- The same polynomial one-parameter subgroups give the roots in the new coordinates. -/
theorem root_pull (j : TorusDualPoints a →* ComplexGL L.n)
    (f : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup F)
    (e : a.lattice E ≃+ b.lattice M) (ν : a.lattice E) :
    IsDualRoot a L j ν ↔ IsDualRoot b (L.weilPullback f) (j.comp (pull e).toMonoidHom) (e ν) := by
  unfold IsDualRoot
  have h0 : e 0 = 0 := e.toAddMonoidHom.map_zero
  have hz : e ν ≠ 0 ↔ ν ≠ 0 := by rw [← h0, e.injective.ne_iff]
  rw [Data.dual_weilPullback, hz]
  refine and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h z r
    exact h (pull e z) r
  · intro h z r
    obtain ⟨w, rfl⟩ := (pull e).surjective z
    exact h w r

/-- Transport of the actual reduced root datum, including its coroot map. -/
def CarriesDatum (e : a.lattice E ≃+ b.lattice M) : Prop :=
  ∀ (h : IsConnectedReductive ((GF).obj G)),
    haveI := h.isAffineHom
    ∀ (J : Type) (P : RootDatum J (characterLattice ((TF).obj a.torus)) (a.lattice E)),
      IsRootDatumOf ((GF).map a.inclusion) P → P.IsReduced →
      ∃ h' : IsConnectedReductive ((GK).obj H),
        haveI := h'.isAffineHom
        ∃ Q : RootDatum J (characterLattice ((TK).obj b.torus)) (b.lattice M),
          IsRootDatumOf ((GK).map b.inclusion) Q ∧ Q.IsReduced ∧ ∀ i, Q.coroot i = e (P.coroot i)

/-- Transport an embedding when the actions on cocharacters agree up to a geometric
normalizer of the source torus. Its dual representative corrects the given Galois lift. -/
theorem embedding_pull {j : TorusDualPoints a →* ComplexGL L.n} (hj : IsDualEmbedding a L j)
    (hc : SelfComparison a L j) (f : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup F)
    (e : a.lattice E ≃+ b.lattice M) (he : CarriesDatum e)
    (hσ : ∀ σ : Field.absoluteGaloisGroup K, ∃ p : (TF).obj a.torus ≅ (TF).obj a.torus,
      (∃ n, a.IsConjugationComparison E a n p) ∧
      ∀ ν, torusAction b σ (e ν) = e (torusAction a (f σ) ν ≫ p.hom)) :
    IsDualEmbedding b (L.weilPullback f) (j.comp (pull e).toMonoidHom) := by
  obtain ⟨hinj, hr, ⟨A, w, hw⟩, hz, ⟨h, J, hJ, P, hP, hred, hroot⟩, hg⟩ := hj
  have hrange : (j.comp (pull e).toMonoidHom : TorusDualPoints b →* ComplexGL L.n).range =
      j.range := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact ((pull e).surjective.exists (p := fun y => j y = x)).symm
  refine ⟨hinj.comp (pull e).injective, ?_, ⟨A, e ∘ w, fun z => hw (pull e z)⟩, ?_, ?_, ?_⟩
  · rw [Data.dual_weilPullback, hrange]; exact hr
  · rw [Data.dual_weilPullback, hrange]; exact hz
  · obtain ⟨h', Q, hQ, hred', hcor⟩ := he h J P hP hred
    refine ⟨h', J, hJ, Q, hQ, hred', ?_⟩
    ext y
    obtain ⟨ν, rfl⟩ := e.surjective y
    change (∃ i, Q.coroot i = e ν) ↔
      IsDualRoot b (L.weilPullback f) (j.comp (pull e).toMonoidHom) (e ν)
    rw [← root_pull j f e ν]
    change _ ↔ ν ∈ {x | IsDualRoot a L j x}
    rw [← hroot]
    exact exists_congr fun i => by rw [hcor, e.injective.eq_iff]
  · intro σ
    obtain ⟨g, hgL, hg⟩ := hg (f σ)
    obtain ⟨p, hp, hact⟩ := hσ σ⁻¹
    obtain ⟨x, hx, hxj⟩ := (hc p).mp hp
    refine ⟨g * x, ?_, fun z => ?_⟩
    · change (g * x, f σ) ∈ L.group
      simpa only [Prod.mk_mul_mk, mul_one] using L.group.mul_mem hgL
        (show (x, (1 : Field.absoluteGaloisGroup F)) ∈ L.group from hx)
    · change g * x * j (pull e z) * (g * x)⁻¹ =
        j (pull e (z.comp (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative))
      rw [show g * x * j (pull e z) * (g * x)⁻¹ = g * (x * j (pull e z) * x⁻¹) * g⁻¹ by group,
        hxj, hg]
      apply congrArg j
      refine MonoidHom.ext fun y => ?_
      change z (ofAdd (e (torusAction a (f σ)⁻¹ y.toAdd ≫ p.hom))) =
        z (ofAdd (torusAction b σ⁻¹ (e y.toAdd)))
      rw [hact]
      exact congrArg (fun τ : Field.absoluteGaloisGroup F =>
        z (ofAdd (e (torusAction a τ y.toAdd ≫ p.hom)))) (map_inv f σ).symm

end Matrix

section Inner

variable {J : GroupScheme (Spec (CommRingCat.of F))} {a a' : Choice F G} {b c : Choice F J}
  {φ : (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G ≅
    (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj J}
  {t : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj b.torus}

/-- Pull a conjugation between target tori back through two matchings. -/
theorem comparison_back {u : (TF).obj a'.torus ≅ (TF).obj c.torus}
    (ht : MatchesTori E a b φ t) (hu : MatchesTori E a' c φ u)
    (q : (TF).obj b.torus ≅ (TF).obj c.torus)
    (hq : ∃ n, b.IsConjugationComparison E c n q) :
    ∃ n, a.IsConjugationComparison E a' n (t ≪≫ q ≪≫ u.symm) := by
  change HomConjugate ((GF).map b.inclusion)
    (CommGroupScheme.groupHom q.hom ≫ (GF).map c.inclusion) at hq
  unfold MatchesTori at ht hu
  let p := t ≪≫ q ≪≫ u.symm
  have hp : CommGroupScheme.groupHom p.hom ≫ CommGroupScheme.groupHom u.hom =
      CommGroupScheme.groupHom t.hom ≫ CommGroupScheme.groupHom q.hom := by
    change CommGroupScheme.groupHom (p.hom ≫ u.hom) = CommGroupScheme.groupHom (t.hom ≫ q.hom)
    simp only [p, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hx := hu.precomp (CommGroupScheme.groupHom p.hom)
  rw [← Category.assoc (CommGroupScheme.groupHom p.hom) (CommGroupScheme.groupHom u.hom),
    hp, Category.assoc] at hx
  have hy := ((ht.trans (hq.precomp (CommGroupScheme.groupHom t.hom))).trans hx.symm).postcomp φ.inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hy
  exact hy

/-- Passing through matchings detects conjugation in both directions. -/
theorem comparison_iff {u : (TF).obj a.torus ≅ (TF).obj c.torus}
    (ht : MatchesTori E a b φ t) (hu : MatchesTori E a c φ u)
    (q : (TF).obj b.torus ≅ (TF).obj c.torus) :
    (∃ n, b.IsConjugationComparison E c n q) ↔
      ∃ n, a.IsConjugationComparison E a n (t ≪≫ q ≪≫ u.symm) := by
  refine ⟨comparison_back ht hu q, fun hp => ?_⟩
  have h := comparison_back ht.symm hu.symm (t ≪≫ q ≪≫ u.symm) hp
  have he : t.symm ≪≫ (t ≪≫ q ≪≫ u.symm) ≪≫ u.symm.symm = q := by
    apply Iso.ext
    simp
  rwa [he] at h

/-- A matching transports the root datum via the ambient isomorphism corrected by
an inner automorphism. -/
theorem datum_of_matching (ht : MatchesTori E a b φ t) :
    CarriesDatum (a := a) (b := b) (cocharacterLattice.congr t) := by
  intro h I P hP hred
  have := h.isAffineHom
  have : P.IsReduced := hred
  have h' := connectedReductiveFieldExtensionStatement F E J b.isCover.isConnectedReductive
  have := h'.isAffineHom
  obtain ⟨g, hg⟩ := ht
  let ψ := φ ≪≫ ((GF).obj J).innerIso g
  have hs : (GF).map a.inclusion ≫ ψ.hom = CommGroupScheme.groupHom t.hom ≫
      (GF).map b.inclusion := (Category.assoc _ _ _).symm.trans hg
  exact ⟨h', torusTransportRootDatum t P, hP.torusTransport t ψ hs,
    Weighted.LocalModel.isReduced_map P _ _ _, fun _ => rfl⟩

/-- An inner identification carries a single dual embedding with its normalizer
criterion to a coherent system on the target. -/
theorem extend_inner [CharZero F] (hφ : IsInnerGeometric E φ)
    {j : TorusDualPoints a →* ComplexGL L.n} (hj : IsDualEmbedding a L j)
    (hc : SelfComparison a L j)
    (hclosed : IsClosed (L.group : Set (ComplexGL L.n × Field.absoluteGaloisGroup F)))
    (hsection : ∃ s : Field.absoluteGaloisGroup F →* ComplexGL L.n,
      Continuous s ∧ ∀ σ, (s σ, σ) ∈ L.group)
    (halg : L.Algebraic)
    (hred : ∀ N : Subgroup L.dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    Nonempty (DualModel F J L) := by
  choose t ht using fun b : Choice F J => exists_matchesTori a b φ
  let e (b : Choice F J) : a.lattice E ≃+ b.lattice E := cocharacterLattice.congr (t b)
  refine ⟨⟨hclosed, hsection, halg, hred,
    fun b => j.comp (pull (a := a) (b := b) (e b)).toMonoidHom, ?_, ?_⟩⟩
  · intro b
    refine embedding_pull (b := b) hj hc (MonoidHom.id _) (e b) (datum_of_matching (ht b)) ?_
    intro σ
    obtain ⟨t', ht', hσ⟩ := (ht b).exists_galois hφ σ
    refine ⟨t' ≪≫ (t b).symm, ht'.symm.exists_isConjugationComparison (ht b).symm, fun ν => ?_⟩
    change torusAction b σ (ν ≫ (t b).hom) =
      (torusAction a σ ν ≫ (t' ≪≫ (t b).symm).hom) ≫ (t b).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hσ ν
  · intro b c q
    refine (comparison_iff (ht b) (ht c) q).trans (compare_pull hc (e b) (e c) _ q ?_)
    intro ν
    change (ν ≫ (t b ≪≫ q ≪≫ (t c).symm).hom) ≫ (t c).hom = (ν ≫ (t b).hom) ≫ q.hom
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse of the projected frame cochain gives the discrepancy in the
convention of `InnerIdentification`. -/
def frameIdentification [CharZero F] {I : Type} {C : I → Component F}
    (f : Langlands.Stabilization.Geometric.Frame C) (i k : I) :
    InnerIdentification (C i).G (C k).G where
  ψ := f.ψ k i
  inner := by
    intro σ
    let u := (C k).project (f.u k i σ)
    refine ⟨u⁻¹, fun x => ?_⟩
    change galArrow σ ≫ (f.ψ k i).toFun (𝟙 _) x =
      u⁻¹ * (f.ψ k i).toFun (𝟙 _) (galArrow σ ≫ x) * (u⁻¹)⁻¹
    have h := f.inner k i σ (𝟙 _) (galArrow σ ≫ x)
    simp only [Category.id_comp, MulAut.conj_apply] at h
    rw [← LocalGroupIso.naturality, Category.comp_id, h]
    dsimp only [u]
    group

theorem model_of_frame [CharZero F] {I : Type} {C : I → Component F}
    (f : Langlands.Stabilization.Geometric.Frame C) (i k : I)
    (d : DualModel F (C i).G L) : Nonempty (DualModel F (C k).G L) := by
  let a := chosenChoice F _ (C i).reductive
  exact extend_inner (GeometricTwist.isInnerGeometric (C i).reductive (C k).reductive
    (frameIdentification f i k)) (d.isDual a) (d.compare a a)
    d.closed d.section_exists d.algebraic d.reductive

end Inner

section Split

variable {k R : Type} [Field k] [Field R] [Algebra k R]
  {A : CommGroupScheme (Spec (CommRingCat.of k))}
local notation "rB" => algebraBaseMap k R
local notation "rT" => CommGroupScheme.baseChange rB

/-- Every automorphism of a split torus after extending the field comes from a
unique automorphism before extension. -/
theorem unique_lift (hA : IsSplitTorus A.toGrp) (q : (rT).obj A ≅ (rT).obj A) :
    ∃! p : A ≅ A, (rT).mapIso p = q := by
  let d := cocharacterLattice.baseChangeEquiv rB A hA
  obtain ⟨p, hp⟩ := DualRealization.exists_iso_of_cocharacterEquiv hA hA
    (d.trans ((cocharacterLattice.congr q).trans d.symm))
  have comm (ν : cocharacterLattice A) : d (ν ≫ p.hom) = d ν ≫ q.hom := by
    rw [hp]
    exact d.apply_symm_apply _
  have h : (rT).mapIso p = q := by
    apply Iso.ext
    have hB : IsSplitTorus ((rT).obj A).toGrp := hA.baseChange rB
    apply hB.hom_ext_of_cocharacters_over_field
    intro y
    obtain ⟨ν, rfl⟩ := d.surjective y
    exact (cocharacterLattice.baseChange_comp rB ν p.hom).symm.trans (comm ν)
  refine ⟨p, h, fun p' hp' => ?_⟩
  apply Iso.ext
  apply hA.hom_ext_of_cocharacters_over_field
  intro ν
  apply d.injective
  have he : (rT).map p'.hom = (rT).map p.hom := congrArg Iso.hom (hp'.trans h.symm)
  simp only [d, cocharacterLattice.baseChangeEquiv_apply, cocharacterLattice.baseChange_comp, he]

end Split

section Extension

variable [CharZero F] [Algebra (AlgebraicClosure F) (AlgebraicClosure K)]
  {a : Choice F G} {b : Choice K H}
local notation "bm" => algebraBaseMap E M
local notation "Tm" => CommGroupScheme.baseChange bm

variable (s : (CommGroupScheme.baseChange
    (algebraBaseMap (AlgebraicClosure F) (AlgebraicClosure K))).obj
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus) ≅
    (CommGroupScheme.baseChange (algebraBaseMap K (AlgebraicClosure K))).obj b.torus)
  (ψ : (GroupScheme.baseChange (algebraBaseMap (AlgebraicClosure F) (AlgebraicClosure K))).obj
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G) ≅
    (GroupScheme.baseChange (algebraBaseMap K (AlgebraicClosure K))).obj H)
  (square : (GroupScheme.baseChange (algebraBaseMap (AlgebraicClosure F) (AlgebraicClosure K))).map
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) ≫ ψ.hom =
    CommGroupScheme.groupHom s.hom ≫
      (GroupScheme.baseChange (algebraBaseMap K (AlgebraicClosure K))).map b.inclusion)

/-- Extend cocharacters and apply the chosen identification with the target torus. -/
def extendLattice : a.lattice E ≃+ b.lattice M :=
  (cocharacterLattice.baseChangeEquiv bm ((TF).obj a.torus)
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)).trans
      (cocharacterLattice.congr s)

include ψ square in
/-- Both steps in the lattice change carry the actual root datum. -/
theorem datum_of_extension : CarriesDatum (a := a) (b := b) (extendLattice s) := by
  intro h I P hP hred
  have := h.isAffineHom
  have := h.smooth
  have := (connectedReductiveFieldExtensionStatement E M ((GF).obj G) h).isAffineHom
  have : P.IsReduced := hred
  have hs := isSplitTorus_baseChange_of_isSepClosure («E» := E) a.torus a.isMaximal.1
  let P' := SplitRootDatum.baseChange bm ((TF).obj a.torus) hs P
  have hP' := hP.baseChange (K := M) ((GF).obj G) ((TF).obj a.torus) hs ((GF).map a.inclusion)
  have h' := connectedReductiveFieldExtensionStatement K M H b.isCover.isConnectedReductive
  have := h'.isAffineHom
  have : P'.IsReduced := Weighted.LocalModel.isReduced_map P _ _ _
  exact ⟨h', torusTransportRootDatum s P', hP'.torusTransport s ψ square,
    Weighted.LocalModel.isReduced_map P' _ _ _, fun _ => rfl⟩

include ψ square in
/-- The base-changed inclusion detects exactly the same normalizing automorphisms.
The representative may change when descending to the smaller field. -/
theorem extension_compare {j : TorusDualPoints a →* ComplexGL L.n}
    (hc : SelfComparison a L j) (f : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup F) :
    SelfComparison b (L.weilPullback f) (j.comp (pull (a := a) (b := b)
      (extendLattice s)).toMonoidHom) := by
  intro q
  have hs := isSplitTorus_baseChange_of_isSepClosure («E» := E) a.torus a.isMaximal.1
  obtain ⟨p, hp, hu⟩ := unique_lift (R := M) hs (s ≪≫ q ≪≫ s.symm)
  have comm (ν : a.lattice E) : extendLattice s (ν ≫ p.hom) = extendLattice s ν ≫ q.hom := by
    change cocharacterLattice.baseChange bm _ (ν ≫ p.hom) ≫ s.hom =
      (cocharacterLattice.baseChange bm _ ν ≫ s.hom) ≫ q.hom
    have he : (Tm).map p.hom = (s ≪≫ q ≪≫ s.symm).hom := congrArg Iso.hom hp
    simp only [cocharacterLattice.baseChange_comp, he, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Data.dual_weilPullback]
  refine Iff.trans ?_ (compare_pull (b := b) (c := b) hc (extendLattice s) (extendLattice s) p q comm)
  constructor
  · rintro ⟨n, hn⟩
    change IsNormalizingPoint (T := (TK).obj b.torus) ((GK).map b.inclusion) n q at hn
    have hn' := hn.transport s.symm ψ.symm (torusTransport_inverse_square s ψ square)
    have hG := a.isCover.isConnectedReductive
    obtain ⟨m, p', hm, hp'⟩ := exists_isNormalizingPoint_baseChange_mapIso
      (k := E) (K := M) (S := (TF).obj a.torus) (i := (GF).map a.inclusion)
      (connectedReductiveFieldExtensionStatement F E G hG)
      (Choice.isMaximalSplitTorus_baseChange («E» := E) hG a) hn'
    rw [hu p' hp'] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    change IsNormalizingPoint (T := (TF).obj a.torus) ((GF).map a.inclusion) m p at hm
    obtain ⟨n, hn⟩ := hm.exists_baseChange bm
    have he : s.symm ≪≫ (Tm).mapIso p ≪≫ s = q := by
      rw [hp]
      apply Iso.ext
      simp
    have hn' := hn.transport s ψ square
    rw [he] at hn'
    exact ⟨_, hn'⟩

include ψ square in
/-- A Galois-compatible extension at one torus supplies the entire model for
the pullback. The remaining tori are reached by matching over the new closure. -/
theorem model_of_extension [CharZero K] (d : DualModel F G L)
    (f : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup F)
    (act : ∀ (σ : Field.absoluteGaloisGroup K) (ν : a.lattice E),
      extendLattice s (torusAction a (f σ) ν) = torusAction b σ (extendLattice s ν)) :
    Nonempty (DualModel K H (L.weilPullback f.toMonoidHom)) := by
  have hc : SelfComparison a L (d.embed a) := d.compare a a
  have he := datum_of_extension (a := a) (b := b) s ψ square
  have hj := embedding_pull (b := b) (d.isDual a) hc f.toMonoidHom (extendLattice s) he
    (fun σ => ⟨Iso.refl _, ⟨1, Choice.isConjugationComparison_refl E a⟩, fun ν => by
      rw [Iso.refl_hom, Category.comp_id]
      exact (act σ ν).symm⟩)
  have hH := b.isCover.isConnectedReductive
  refine extend_inner (GeometricTwist.isInnerGeometric hH hH (InnerIdentification.refl H))
    hj (extension_compare s ψ square hc f.toMonoidHom) ?_ ?_ ?_ ?_
  · exact d.closed.preimage (show Continuous (fun x : ComplexGL L.n × Field.absoluteGaloisGroup K =>
      (x.1, f x.2)) from continuous_fst.prodMk (f.continuous.comp continuous_snd))
  · obtain ⟨u, hu, hu'⟩ := d.section_exists
    exact ⟨u.comp f.toMonoidHom, hu.comp f.continuous, fun σ => hu' (f σ)⟩
  · unfold MatrixLGroup.Algebraic
    rw [Data.dual_weilPullback]
    exact d.algebraic
  · let red (D : Subgroup (ComplexGL L.n)) := ∀ N : Subgroup D, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥
    change red (L.weilPullback f.toMonoidHom).dual
    rw [Data.dual_weilPullback]
    exact d.reductive

end Extension

section Localization

open Langlands.Galois StarActionFiniteStage

variable [CharZero F] [CharZero K] [Algebra F K] {C : Component F} {D : Component K}
local notation "loc" => algebraBaseMap F K
local notation "dir" => algebraBaseMap F M
local notation "locT" => CommGroupScheme.baseChange loc
local notation "locG" => GroupScheme.baseChange loc

/-- Use the scalar extension of the reference torus as the first local choice. -/
def localChoice (l : ComponentLocalization C D) (a : Choice F C.G) : Choice K D.G :=
  DualRealization.choiceOfTorus D.reductive ((locT).obj a.torus)
    ((locG).map a.inclusion ≫ l.iso.hom) (by
      have := C.reductive.smooth
      have := C.reductive.isAffineHom
      exact ((maximalTorusBaseChange F K C.G a.torus a.inclusion a.isMaximal.1
        a.isMaximal.2.1).mp a.isMaximal).comp_iso l.iso)

/-- Compare the two towers through the direct base change to the larger closure.
Restriction along the closure map intertwines their actions on cocharacters. -/
theorem local_model (l : ComponentLocalization C D) (r : ClosureMap F K)
    (d : DualModel F C.G L) : Nonempty (DualModel K D.G (L.weilPullback r.res.toMonoidHom)) := by
  let : Algebra E M := r.fieldEmbedding.toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' r.fieldEmbedding.comp_algebraMap.symm
  let a := chosenChoice F C.G C.reductive
  let b := localChoice l a
  let j := algebraBaseMap E M
  have h₁ : j ≫ bF = dir := Lie.algebraBaseMap_tower (k := F) (K := E) (L := M)
  have h₂ : bK ≫ loc = dir := Lie.algebraBaseMap_tower (k := F) (K := K) (L := M)
  let t₁ := towerIsoOf bF j a.torus dir h₁
  let t₂ := towerIsoOf loc bK a.torus dir h₂
  let g₁ := groupTowerIsoOf bF j dir h₁ C.G
  let g₂ := groupTowerIsoOf loc bK dir h₂ C.G
  let s : (CommGroupScheme.baseChange j).obj ((TF).obj a.torus) ≅ (TK).obj b.torus :=
    t₁.symm ≪≫ t₂
  let ψ := g₁.symm ≪≫ g₂ ≪≫ (GK).mapIso l.iso
  have square : (GroupScheme.baseChange j).map ((GF).map a.inclusion) ≫ ψ.hom =
      CommGroupScheme.groupHom s.hom ≫ (GK).map b.inclusion := by
    have h := torusTransport_inverse_square t₁ g₁
      (towerIsoOf_square bF j a.torus dir h₁ a.inclusion)
    have h' := towerIsoOf_square loc bK a.torus dir h₂ a.inclusion
    change _ ≫ g₁.inv ≫ g₂.hom ≫ (GK).map l.iso.hom =
      (CommGroupScheme.groupHom t₁.inv ≫ CommGroupScheme.groupHom t₂.hom) ≫
        (GK).map ((locG).map a.inclusion ≫ l.iso.hom)
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc _ g₂.hom, h',
      Functor.map_comp, Category.assoc, Category.assoc]
  refine model_of_extension (a := a) (b := b) s ψ square d r.res ?_
  intro σ ν
  have hs := isSplitTorus_baseChange_of_isSepClosure («E» := E) a.torus a.isMaximal.1
  have hs' := hs.baseChange_fieldTower F E M a.torus.toGrp
  have ext_eq (ν₀ : a.lattice E) : extendLattice (a := a) (b := b) s ν₀ =
      cocharacterLattice.congr t₂ (cocharacterLattice.towerExtension F E M a.torus ν₀) :=
    (Category.assoc (cocharacterLattice.baseChange j _ ν₀) t₁.inv t₂.hom).symm
  rw [ext_eq, ext_eq]
  have hres := (decompositionMonoidHom_eq_iff (Kv := K) r.fieldEmbedding σ (r.res σ)).mp
    (r.fieldEmbedding_res σ)
  exact (congrArg (cocharacterLattice.congr t₂)
    (cocharacterLattice.towerExtension_galois F E M a.torus hs (r.res σ)
      (σ.restrictScalars F) (fun x => (hres x).symm) ν)).trans
        (cocharacterLattice.galoisRepresentation_scalarExtension F K M a.torus hs' σ
          (cocharacterLattice.towerExtension F E M a.torus ν))

end Localization
end DualExtension

/-- Extend the given dual model through the inner family and pull it back at every place. -/
theorem auxiliaryDualModels : AuxiliaryDualModelsStatement := by
  classical
  intro F _ _ H i _ L d
  constructor
  · obtain ⟨f, -, -⟩ := H.isClass
    let models (k : H.Index) : DualModel F (H.component k).G L :=
      (DualExtension.model_of_frame f i k d).some
    exact ⟨Function.update models i d, Function.update_self i d models⟩
  · intro v
    exact DualExtension.local_model ((H.localization v).component i) (H.localization v).closure d

end Langlands.Endoscopy.Global
