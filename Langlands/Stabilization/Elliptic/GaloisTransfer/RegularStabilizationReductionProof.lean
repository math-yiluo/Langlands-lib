import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilizationReduction
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof
import Langlands.Stabilization.Elliptic.StrongRepresentativeTransportProof
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent

/-! # Regrouping the regular κ-expansion along endoscopic classes

The regular κ-expansion is a finitely supported sum over regular pairs `p`. Each pair
comes from a class on exactly one representative of the section, and from exactly
`|Out|` classes there. The coefficient of the representative cancels this multiplicity
and the relative factor of the endoscopic group. -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section Regroup

variable {I P : Type*} {W : I → Type*}

/-- Finite support on the dependent pairs gives finite support of the inner sums. -/
private theorem sumSupport (f : (i : I) → W i → ℂ)
    (hf : {q : Σ i, W i | f q.1 q.2 ≠ 0}.Finite) :
    (Function.support fun i => ∑ᶠ w, f i w).Finite := by
  refine (hf.image Sigma.fst).subset ?_
  intro i hi
  by_contra hn
  apply hi
  exact finsum_eq_zero_of_forall_eq_zero fun w => by
    by_contra hw
    exact hn ⟨⟨i,w⟩, hw, rfl⟩

/-- A finitely supported sum over dependent pairs is the iterated sum. -/
private theorem sigmaSum (f : (Σ i, W i) → ℂ)
    (hf : (Function.support f).Finite) :
    (∑ᶠ x, f x) = ∑ᶠ i, ∑ᶠ w, f ⟨i,w⟩ := by
  have hr (i : I) : (Function.support fun w => f ⟨i,w⟩).Finite :=
    hf.preimage sigma_mk_injective.injOn
  have hs := sumSupport (W := W) (fun i w => f ⟨i,w⟩) hf
  have ht : Summable f := summable_of_hasFiniteSupport hf
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hf, ht.tsum_sigma,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) hs]
  exact tsum_congr fun i => tsum_eq_finsum (hr i)

/-- Regrouping a finitely supported sum over `P` along a relation `C` that assigns
to each pair `(i, w)` exactly one `p`, when the fibre over each `p` lies over a
single index `i` and has a cardinality that cancels against `coef i * fac i`. -/
private theorem regroupPairs
    (C : (i : I) → W i → P → Prop) (hu : ∀ i w, ∃! p, C i w p)
    (v : P → ℂ) (hv : (Function.support v).Finite)
    (B : (i : I) → W i → ℂ) (hB : ∀ i w p, C i w p → B i w = v p)
    (coef fac : I → ℂ) (a : ℂ)
    (hcount : ∀ p, ∃ i, (∀ j w, C j w p → j = i) ∧
      Finite {w // C i w p} ∧ (Nat.card {w // C i w p} : ℂ) * (coef i * fac i) = a) :
    {q : Σ i, W i | B q.1 q.2 ≠ 0}.Finite ∧
    (Function.support fun i => fac i * ∑ᶠ w, B i w).Finite ∧
    a * (∑ᶠ p, v p) = ∑ᶠ i, coef i * (fac i * ∑ᶠ w, B i w) := by
  classical
  choose r hr using hcount
  let T (p : P) := {w // C (r p) w p}
  have hT (p : P) : Finite (T p) := (hr p).2.1
  let g : (Σ p, T p) → (Σ i, W i) := fun x => ⟨r x.1, x.2.val⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨p,u⟩ ⟨q,w⟩ he
      have hc : C (g ⟨q,w⟩).1 (g ⟨q,w⟩).2 p := by rw [← he]; exact u.property
      have hpq : p = q := (hu _ _).unique hc w.property
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext (sigma_mk_injective he))
    · rintro ⟨i,w⟩
      obtain ⟨p, hp, _⟩ := hu i w
      have he := (hr p).1 i w hp
      subst i
      exact ⟨⟨p, w, hp⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have ht : (Sigma.fst ⁻¹' Function.support v : Set (Σ p, T p)).Finite := by
    refine hv.preimage' fun p _ => (Set.finite_range (@Sigma.mk P T p)).subset ?_
    rintro ⟨q,w⟩ (h : q = p)
    subst q
    exact ⟨w, rfl⟩
  have hb : {q : Σ i, W i | B q.1 q.2 ≠ 0}.Finite := by
    refine (ht.image g).subset ?_
    intro q hq
    obtain ⟨⟨p,w⟩, rfl⟩ := hg.2 q
    refine ⟨⟨p,w⟩, ?_, rfl⟩
    change v p ≠ 0
    rw [← hB _ _ _ w.property]
    exact hq
  refine ⟨hb, (sumSupport B hb).subset (fun i hi he => hi (mul_eq_zero_of_right _ he)), ?_⟩
  let R : (Σ i, W i) → ℂ := fun q => coef q.1 * (fac q.1 * B q.1 q.2)
  have hR : (Function.support R).Finite := by
    refine hb.subset fun q hq he => hq ?_
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ he)
  have hRe : (Function.support fun x => R (e x)).Finite := hR.preimage e.injective.injOn
  calc
    _ = ∑ᶠ p, ∑ᶠ u : T p, R (e ⟨p,u⟩) := by
      rw [mul_finsum]
      refine finsum_congr fun p => ?_
      let := Fintype.ofFinite (T p)
      calc
        _ = ∑ᶠ _ : T p, (coef (r p) * fac (r p)) * v p := by
          rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Nat.card_eq_fintype_card, ← mul_assoc]
          exact congrArg (· * v p) (hr p).2.2.symm
        _ = _ := by
          refine finsum_congr fun u => ?_
          change _ = coef (r p) * (fac (r p) * B (r p) u.val)
          rw [hB _ _ _ u.property, mul_assoc]
    _ = ∑ᶠ x, R (e x) := (sigmaSum _ hRe).symm
    _ = ∑ᶠ q, R q := finsum_comp_equiv e
    _ = _ := by
      rw [sigmaSum R hR]
      refine finsum_congr fun i => ?_
      rw [mul_finsum, mul_finsum]

end Regroup

section Transport

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)

omit [NumberField F] in
/-- Base change of rational points commutes with a torus isomorphism. -/
private theorem pointChange {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T ≅ U) (t : rationalPoints T.toGrp) (t' : rationalPoints U.toGrp)
    (hj : rationalPoints.map (CommGroupScheme.groupHom j.hom) t = t') :
    rationalPoints.map (CommGroupScheme.groupHom ((TC).map j.inv))
      (baseChangeSectionHom (algebraBaseMap F K) U.toGrp t') =
        baseChangeSectionHom (algebraBaseMap F K) T.toGrp t := by
  subst t'
  change baseChangeSectionHom (algebraBaseMap F K) U.toGrp
    (t ≫ (CommGroupScheme.groupHom j.hom).hom.hom) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.groupHom j.inv)).hom.hom = _
  rw [← baseChangeSectionHom_naturality, Category.assoc]
  have h : (CommGroupScheme.groupHom j.hom).hom.hom ≫
      (CommGroupScheme.groupHom j.inv).hom.hom = 𝟙 _ :=
    congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) j.hom_inv_id
  rw [h, Category.comp_id]

/-- Strong image is preserved by a torus isomorphism carrying one point to the other
and intertwining the two dual embeddings up to conjugation by an element of `L.dual`. -/
private theorem pushImage (M : DualModel F G L) (A B : GaloisEllipticTriple F L)
    (r : StrongRepresentative F A.H) (s : StrongRepresentative F B.H)
    (j : r.a.torus ≅ s.a.torus) (hj : rationalPoints.map (CommGroupScheme.groupHom j.hom) r.t = s.t)
    (d : ComplexGL L.n) (hd : d ∈ L.dual)
    (he : ∀ z : TorusDualPoints s.a, d * A.model.embed r.a
      (dualPullback r.a s.a ((TC).map j.hom) z) * d⁻¹ = B.model.embed s.a z)
    (hr : HasStrongImage M A r) : HasStrongImage M B s := by
  obtain ⟨a, f, x, hadm, hcent⟩ := hr
  refine ⟨a, ((TC).mapIso j).symm ≪≫ f, x * d⁻¹, ⟨L.dual.mul_mem hadm.1
    (L.dual.inv_mem hd), ?_⟩, ?_⟩
  · intro z
    have eq := he (dualPullback s.a a ((TC).map j.inv ≫ f.hom) z)
    rw [dualPullback_comp, ← Category.assoc, ← Functor.map_comp, j.hom_inv_id,
      (TC).map_id, Category.id_comp] at eq
    change x * d⁻¹ * B.model.embed s.a (dualPullback s.a a ((TC).map j.inv ≫ f.hom) z) *
        (x * d⁻¹)⁻¹ = M.embed a z
    rw [← eq, ← show x * A.model.embed r.a (dualPullback r.a a f.hom z) * x⁻¹ =
      M.embed a z from hadm.2 z]
    group
  · have eq : rationalPoints.map (CommGroupScheme.groupHom ((TC).map j.inv ≫ f.hom))
        (baseChangeSectionHom (algebraBaseMap F K) s.a.torus.toGrp s.t) =
      rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t) := by
      rw [← pointChange j r.t s.t hj, rationalPoints.map_apply, rationalPoints.map_apply,
        rationalPoints.map_apply, Category.assoc]
      rfl
    dsimp only at hcent ⊢
    rw [← eq] at hcent
    exact hcent

/-- An equivalence of triples carries an endoscopic class with strong image to such a
class of the second triple. -/
private theorem transportClass (h : StrongRepresentativeTransportStatement)
    (M : DualModel F G L) (A B : GaloisEllipticTriple F L) (z : EndoscopicClasses M A)
    (hAB : A.Equivalent B) : ∃ w : EndoscopicClasses M B, ∃ e, CarriesClass M A B z w e := by
  obtain ⟨e, x, hx⟩ := hAB
  obtain ⟨b, j, hj, y, hy, he⟩ := hx.2 z.val.rep.a
  obtain ⟨hell, hcent, hpt⟩ := h z.val.rep b e j hj
  let r : StrongRepresentative F B.H :=
    ⟨b, rationalPoints.map (CommGroupScheme.groupHom j.hom) z.val.rep.t, hell, hcent⟩
  let w : StrongClass F B.H := ⟨r.stable, r, rfl⟩
  have hy' : y ∈ L.dual := B.D.le hy
  have hr : HasStrongImage M B r := by
    refine pushImage M A B z.val.rep r j rfl (y * x) (L.dual.mul_mem hy' hx.1.1) ?_ z.property
    intro v
    change y * x * A.model.embed z.val.rep.a
      (dualPullback z.val.rep.a b ((TC).map j.hom) v) * (y * x)⁻¹ = B.model.embed b v
    rw [← show y * (x * A.model.embed z.val.rep.a
      (dualPullback z.val.rep.a b ((TC).map j.hom) v) * x⁻¹) * y⁻¹ =
        B.model.embed b v from he v]
    group
  have hc : r.stable = w.rep.stable := w.property.choose_spec.symm
  obtain ⟨φ, g, hφ, hconj⟩ := strongRepresentativeDescent r w.rep hc
  obtain ⟨d, hd, hd'⟩ := (B.model.compare r.a w.rep.a ((TC).mapIso φ)).mp ⟨g, hconj⟩
  have hdB : d ∈ B.D.dual := by rw [← B.dual_eq]; exact hd
  have hdL : d ∈ L.dual := B.D.le hdB
  have hw : HasStrongImage M B w.rep := by
    refine pushImage M B B r w.rep φ hφ d⁻¹ (L.dual.inv_mem hdL) ?_ hr
    intro v
    have eq : d * B.model.embed w.rep.a v * d⁻¹ =
        B.model.embed r.a (dualPullback r.a w.rep.a ((TC).map φ.hom) v) := hd' v
    rw [← eq]
    group
  refine ⟨⟨w, hw⟩, e, ⟨x, hx⟩, ?_⟩
  rw [← hpt]
  rfl

end Transport

/-- The five inputs imply `RegularStabilizationStatement` by the unstarred strongly
regular version of Kottwitz (1986), (9.6.5) to (9.6.6) and Lemma 9.7. -/
theorem regularStabilizationReduction : RegularStabilizationReductionStatement := by
  intro hinner hexp hex hcorr hcoef ht hs F _ _ G _ S L M E m f t hf hm
  have hsc : ∀ a : Choice F S.J, IsSimplyConnected a.derived :=
    fun a => ((hinner (F := F) (G := G)).2 S |>.1 a).1
  have hx := hexp ht hs S m f hf.1.1 hf.2.1
  have hv : (Function.support (S.kappaOrbital m f)).Finite :=
    sumSupport (W := fun p : RegularPair F S.J => AdelicClasses F G (S.e.image p.1))
      (S.weighted m f) hx.2.2.1
  let W := fun i : E.reps => EndoscopicClasses M i.val
  let C := fun i : E.reps => ComesFrom M i.val
  have count (p : RegularPair F S.J) : ∃ i : E.reps,
      (∀ j w, C j w p → j = i) ∧ Finite {w // C i w p} ∧
      (Nat.card {w // C i w p} : ℂ) * ((E.coefficient i : ℂ) * (E.coeff i).H.tau) =
        (groupTau S.a : ℂ) := by
    obtain ⟨A, z, hp⟩ := hex M S.quasi hsc p
    obtain ⟨i, hi, huniq⟩ := E.unique A
    obtain ⟨w, e, he⟩ := transportClass strongRepresentativeTransport M A i.val z hi
    have hp' := (hcorr M S.quasi hsc p A z hp).1
    have hw := (hp' i.val w).1.mpr ⟨e, he⟩
    obtain ⟨_, _, hfin, hcard, _⟩ := hcorr M S.quasi hsc p i.val w hw
    refine ⟨i, ?_, hfin, ?_⟩
    · intro j u hu
      obtain ⟨e', he'⟩ := (hp' j.val u).1.mp hu
      exact huniq j ⟨e', he'.1⟩
    · have hpos : Nat.card (PairFibre M i.val p) ≠ 0 :=
        (Nat.card_pos_iff.mpr ⟨⟨⟨w, hw⟩⟩, hfin⟩).ne'
      rw [hcard] at hpos
      obtain ⟨_, htau, _, hH, hval⟩ :=
        ((hcoef S ⟨M⟩).2 i.val).2 (E.coeff i) w.val.rep.a
      have eq : (Nat.card (PairFibre M i.val p) : ℚ) *
          (E.coefficient i * (E.coeff i).H.tau) = groupTau S.a := by
        unfold TripleSection.coefficient
        rw [hcard, hval, htau]
        have hout : (Nat.card i.val.D.Out : ℚ) ≠ 0 := by exact_mod_cast hpos
        field_simp
      exact_mod_cast eq
  have hr := regroupPairs (W := W) C
    (fun i => GaloisTransfer.regularTransfer M S.quasi hsc i.val)
    (S.kappaOrbital m f) hv (fun i w => (t i).measures.stableOrbital (t i).f w.val) hm
    (fun i => E.coefficient i) (fun i => (E.coeff i).H.tau) (groupTau S.a) count
  exact ⟨hr.1, hr.2.1, hx.2.2.2.2.trans hr.2.2⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer
