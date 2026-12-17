import Langlands.Ngo.Counting.LatticeGroupExistence.Etale
import Langlands.FieldTheory.FiniteIntermediateField
import Langlands.GroupScheme.Descent.CoproductTestDatum
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Realizing periodic Frobenius sets by étale schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Function

namespace Langlands.Ngo.Counting.LatticeQuotient
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Decompose a periodic set into pointed finite cycles. -/
lemma cycles {A : Type u} (f : A → A) (hp : ∀ a, a ∈ periodicPts f) :
    ∃ (I : Type u) (r : I → A),
      Function.Bijective (fun z : Σ i : I, Fin (minimalPeriod f (r i)) =>
        f^[z.2.val] (r z.1)) := by
  let O (a : A) := Set.range (fun n : ℕ => f^[n] a)
  have hO (a : A) (n : ℕ) : O (f^[n] a) = O a := by
    ext b
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m+n, iterate_add_apply _ _ _ _⟩
    · rintro ⟨m, rfl⟩
      let d := minimalPeriod f a
      have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts (hp a)
      have hn : n ≤ m + d*n := by nlinarith
      refine ⟨m + d*n - n, ?_⟩
      dsimp only
      rw [← iterate_add_apply, Nat.sub_add_cancel hn, iterate_add_apply,
        show f^[d*n] a = a from (isPeriodicPt_minimalPeriod f a).mul_const n]
  let I := Set.range O
  let r (i : I) := i.property.choose
  have hr (i : I) : O (r i) = i.val := i.property.choose_spec
  refine ⟨I, r, ?_, ?_⟩
  · rintro ⟨i,m⟩ ⟨j,n⟩ h
    change f^[m.val] (r i) = f^[n.val] (r j) at h
    have hij : i = j := Subtype.ext (by rw [← hr, ← hr, ← hO (r i) m.val, h, hO])
    subst j
    have : m = n := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod m.isLt n.isLt).mp h)
    rw [this]
  · intro a
    let i : I := ⟨O a, a, rfl⟩
    have ha : a ∈ O (r i) := by rw [hr]; exact ⟨0,rfl⟩
    obtain ⟨n, hn⟩ := ha
    exact ⟨⟨i, n % minimalPeriod f (r i), Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hp _))⟩,
      iterate_mod_minimalPeriod_eq.trans hn⟩

variable {k : Type u} [Field k] [Finite k]

abbrev Frob (k : Type u) [Field k] [Finite k] :=
  FiniteField.geometricFrobenius k (AlgebraicClosure k)

def frobTest (k : Type u) [Field k] [Finite k] : Test k ⟶ Test k :=
  ringTestMap k (Frob k).toAlgHom

lemma frob_iter {X : Over (Spec (.of k))} (p : Test k ⟶ X) (n : ℕ) :
    (fun x : Test k ⟶ X => frobTest k ≫ x)^[n] p =
      ringTestMap k (Frob k ^ n).toAlgHom ≫ p := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : Gal(AlgebraicClosure k/k)).toAlgHom = AlgHom.id _ _ from rfl,
      ringTestMap_id, Category.id_comp]; rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ', ← Category.assoc]
    unfold frobTest
    rw [← ringTestMap_comp]; rfl

lemma frob_pow (n : ℕ) (a : AlgebraicClosure k) :
    (Frob k ^ n) a ^ (Nat.card k ^ n) = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ' (Nat.card k), pow_mul, Frob, FiniteField.geometricFrobenius_pow_card]
    exact ih

section Field
variable (E : IntermediateField k (AlgebraicClosure k)) [Finite E]

abbrev incl : Test k ⟶ ringTest k E := ringTestMap k E.val

lemma etaleField : Etale (ringTest k E).hom := by
  have : Algebra.FormallyEtale k E := Algebra.FormallyEtale.of_isSeparable k E
  have : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale k E := {}
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr this)

omit [Finite E] in
lemma onField (n : ℕ) : (fun x : Test k ⟶ ringTest k E => frobTest k ≫ x)^[n] (incl E) =
    ringTestMap k (E.val.comp (FiniteField.geometricFrobenius k E ^ n).toAlgHom) := by
  rw [frob_iter, incl, ← ringTestMap_comp]
  congr 1
  ext a
  change (Frob k ^ n) (E.val a) = E.val ((FiniteField.geometricFrobenius k E ^ n) a)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (FiniteField.geometricFrobenius k E), AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, ih, Frob, FiniteField.geometricFrobenius_eq_iff, ← map_pow,
      FiniteField.geometricFrobenius_pow_card]

lemma fieldPeriod : IsPeriodicPt (fun x : Test k ⟶ ringTest k E => frobTest k ≫ x)
    (Module.finrank k E) (incl E) := by
  let := Fintype.ofFinite k
  unfold IsPeriodicPt IsFixedPt
  rw [onField, FiniteField.geometricFrobenius]
  change ringTestMap k (E.val.comp ((FiniteField.frobeniusAlgEquivOfAlgebraic k E)⁻¹ ^
    Module.finrank k E).toAlgHom) = incl E
  rw [inv_pow, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E, pow_orderOf_eq_one,
    inv_one]
  rfl

lemma fieldCycle : Bijective (fun n : Fin (Module.finrank k E) =>
    (fun x : Test k ⟶ ringTest k E => frobTest k ≫ x)^[n.val] (incl E)) := by
  let := Fintype.ofFinite k
  have hb := ((affineRingPointEquiv k E (AlgebraicClosure k)).symm.bijective.comp
    ((Normal.algHomEquivAut k (AlgebraicClosure k) E).symm.bijective.comp
      ((Equiv.inv _).bijective.comp (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E))))
  have he : (fun n : Fin (Module.finrank k E) =>
      (fun x : Test k ⟶ ringTest k E => frobTest k ≫ x)^[n.val] (incl E)) =
      (fun n : Fin (Module.finrank k E) => ringTestMap k (E.val.comp
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ n.val)⁻¹).toAlgHom)) := by
    funext n
    rw [onField, ← inv_pow]
    rfl
  rw [he]
  exact hb

/-- A point fixed by the power attached to a finite subfield is defined over it. -/
lemma descend {X : Over (Spec (.of k))} (p : Test k ⟶ X)
    (hp : IsPeriodicPt (fun x : Test k ⟶ X => frobTest k ≫ x) (Module.finrank k E) p) :
    ∃ q : ringTest k E ⟶ X, incl E ≫ q = p := by
  let := Fintype.ofFinite E
  let Ω := AlgebraicClosure k
  let d := Module.finrank k E
  let σ := CommRingCat.ofHom (Frob k ^ d).toRingEquiv.toRingHom
  unfold IsPeriodicPt IsFixedPt at hp
  rw [frob_iter] at hp
  obtain ⟨⟨x, ι⟩, hxι⟩ := (Scheme.SpecToEquivOfField Ω X.left).symm.surjective p.left
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hxι
  have hfix : ι ≫ σ = ι := by
    have h : Spec.map σ ≫ p.left = p.left := congrArg CommaMorphism.left hp
    have h2 : (Scheme.SpecToEquivOfField Ω X.left).symm ⟨x, ι ≫ σ⟩ =
        (Scheme.SpecToEquivOfField Ω X.left).symm ⟨x, ι⟩ := by
      simp only [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc, hxι, h]
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((Scheme.SpecToEquivOfField Ω X.left).symm.injective h2)).2
  have hmem : ∀ y, ι y ∈ E := by
    intro y
    have he : (Frob k ^ d) (ι y) = ι y := congrArg (fun f => f y) hfix
    have ha := frob_pow (k := k) d (ι y)
    rw [he] at ha
    have hh : ι y ^ Fintype.card E = ι y := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k)]
      exact ha
    obtain ⟨a, ha'⟩ := FiniteFieldTorsorPoint.mem_range_algebraMap_of_pow_card_eq (k := E) hh
    exact ha' ▸ a.property
  let τ := ι.hom.codRestrict E.toSubring hmem
  let f := Spec.map (CommRingCat.ofHom τ) ≫ X.left.fromSpecResidueField x
  have he : (incl E).left ≫ f = p.left := by
    change Spec.map _ ≫ Spec.map _ ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    exact hxι
  have : Epi (incl E).left := Langlands.AlgebraicGeometry.SurjectiveReducedEpi.epi_SpecMap_of_fields _
  refine ⟨Over.homMk f ?_, Over.OverMorphism.ext he⟩
  apply (cancel_epi (incl E).left).mp
  rw [← Category.assoc, he, Over.w, Over.w]

end Field

section Sum
open Langlands.GroupScheme.Descent
variable {S : Scheme.{u}} {I : Type u} (U : I → Over S)

abbrev unionOver := Over.mk (Sigma.desc (fun i => (U i).hom))

def join (i : I) : U i ⟶ unionOver U :=
  Over.homMk (Sigma.ι (fun j => (U j).left) i) (Sigma.ι_comp_desc (fun j => (U j).hom) i)

lemma unionDesc {X : Over S} (f : ∀ i, U i ⟶ X) :
    ∃ g : unionOver U ⟶ X, ∀ i, join U i ≫ g = f i := by
  refine ⟨Over.homMk (Sigma.desc (fun j => (f j).left)) ?_, fun i =>
    Over.OverMorphism.ext (Sigma.ι_comp_desc (fun j => (f j).left) i)⟩
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc, Over.w]
  exact (Sigma.ι_comp_desc (fun j => (U j).hom) i).symm

/-- Over a connected test, maps to the coproduct factor through one summand. -/
lemma unionPoints (T : Over S) [ConnectedSpace T.left] : Bijective
    (fun z : Σ i, T ⟶ U i => z.2 ≫ join U z.1) := by
  let pieces := fun j => (U j).left
  let factor (f : T ⟶ unionOver U) (c : CoproductFactor pieces f.left) : Σ i, T ⟶ U i :=
    ⟨c.index, Over.homMk c.map (by
      calc
        _ = (c.map ≫ Sigma.ι pieces c.index) ≫ (unionOver U).hom := by
          rw [Category.assoc]
          exact congrArg (c.map ≫ ·) (Sigma.ι_comp_desc (fun j => (U j).hom) c.index).symm
        _ = f.left ≫ (unionOver U).hom := congrArg (· ≫ (unionOver U).hom) c.fac
        _ = T.hom := Over.w f)⟩
  let g (f : T ⟶ unionOver U) := factor f (CoproductFactor.ofConnected f.left)
  have h : LeftInverse g (fun z : Σ i, T ⟶ U i => z.2 ≫ join U z.1) := by
    rintro ⟨j,f⟩
    let c : CoproductFactor pieces (f ≫ join U j).left := ⟨j, f.left, rfl⟩
    have hc : CoproductFactor.ofConnected (f ≫ join U j).left = c := Subsingleton.elim _ _
    exact (congrArg (factor (f ≫ join U j)) hc).trans (by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Over.OverMorphism.ext rfl))
  exact ⟨h.injective, fun f => ⟨g f, Over.OverMorphism.ext (CoproductFactor.ofConnected f.left).fac⟩⟩

end Sum

/-- A scheme realizing a periodic set and its maps to geometric points. -/
structure Realization (k : Type u) [Field k] [Finite k] {A : Type u} (f : A → A) where
  obj : Over (Spec (.of k))
  et : Etale obj.hom
  pt : A ≃ (Test k ⟶ obj)
  shift : ∀ a, pt (f a) = frobTest k ≫ pt a
  realize : ∀ {X : Over (Spec (.of k))} (v : A → (Test k ⟶ X)),
    (∀ a, v (f a) = frobTest k ≫ v a) → ∃ r : obj ⟶ X, ∀ a, pt a ≫ r = v a

lemma Realization.qc {A : Type u} [Finite A] {f : A → A} (R : Realization k f) :
    QuasiCompact R.obj.hom := by
  have := R.et
  have := Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified R.obj.hom
  have := IsLocallyArtinian.of_locallyQuasiFinite R.obj.hom
  let t : (Test k).left := IsLocalRing.closedPoint (AlgebraicClosure k)
  have : Surjective (fun a => (R.pt a).left t) := by
    intro z
    obtain ⟨p, r, _, hp⟩ := closed_lift R.obj z isClosed_singleton
    obtain ⟨a, rfl⟩ := R.pt.surjective p
    exact ⟨a, by dsimp only; rw [hp, Scheme.Hom.comp_apply]; exact R.obj.left.fromSpecResidueField_apply z _⟩
  have : Finite R.obj.left := Finite.of_surjective _ this
  exact quasiCompact_of_compactSpace _

/-- A cycle of length `d` is the geometric fibre of the extension of degree `d`.
Taking the coproduct over the cycles realizes the whole periodic set. -/
lemma existsRealization (k : Type u) [Field k] [Finite k] {A : Type u} (f : A → A)
    (hp : ∀ a, a ∈ periodicPts f) : Nonempty (Realization k f) := by
  obtain ⟨I, r, hr⟩ := cycles f hp
  let d (i : I) := minimalPeriod f (r i)
  have hd (i : I) : 0 < d i := minimalPeriod_pos_of_mem_periodicPts (hp _)
  choose E hE hdeg using fun i =>
    Langlands.exists_finiteIntermediateField_finrank (F := k) (Ω := AlgebraicClosure k) (hd i)
  let U (i : I) := ringTest k (E i)
  let W := unionOver U
  let p (i : I) := incl (E i) ≫ join U i
  let F {X : Over (Spec (.of k))} (x : Test k ⟶ X) := frobTest k ≫ x
  have comp {X Y : Over (Spec (.of k))} (v : X ⟶ Y) (x : Test k ⟶ X) (n : ℕ) :
      F^[n] x ≫ v = F^[n] (x ≫ v) :=
    (show Semiconj (fun a => a ≫ v) F F from fun y => Category.assoc _ _ _).iterate_right n x
  let a : (Σ i, Fin (d i)) ≃ A := Equiv.ofBijective _ hr
  let b (i : I) : Fin (d i) ≃ (Test k ⟶ U i) :=
    (finCongr (hdeg i).symm).trans (Equiv.ofBijective _ (fieldCycle (E i)))
  have : ConnectedSpace (Test k).left := inferInstanceAs (ConnectedSpace (Spec (.of (AlgebraicClosure k))))
  let e := a.symm.trans ((Equiv.sigmaCongrRight b).trans (Equiv.ofBijective _ (unionPoints U (Test k))))
  have he (i : I) (n : ℕ) : e (f^[n] (r i)) = F^[n] (p i) := by
    have h : IsPeriodicPt F (d i) (p i) := by
      change F^[d i] (incl (E i) ≫ join U i) = _
      rw [← comp, ← hdeg, show F^[Module.finrank k (E i)] (incl (E i)) = incl (E i) from fieldPeriod _]
    rw [← h.iterate_mod_apply n, ← iterate_mod_minimalPeriod_eq (f := f) (x := r i) (n := n)]
    let z : Σ i, Fin (d i) := ⟨i, n % d i, Nat.mod_lt _ (hd i)⟩
    change e (a z) = _
    rw [show e (a z) = b i z.2 ≫ join U i from by simp [e, z, Equiv.ofBijective]]
    exact comp _ _ _
  refine ⟨⟨W, IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i => etaleField (E i)), e, ?_, ?_⟩⟩
  · intro x
    obtain ⟨⟨i,n⟩, rfl⟩ := hr.2 x
    dsimp only
    rw [← iterate_succ_apply' f n.val (r i), he, he, iterate_succ_apply']
  · intro X v hv
    have hv' : Semiconj v f F := hv
    have hfixed (i : I) : IsPeriodicPt F (Module.finrank k (E i)) (v (r i)) := by
      rw [hdeg]
      exact (isPeriodicPt_minimalPeriod f (r i)).map hv'
    choose u hu using fun i => descend (E i) _ (hfixed i)
    obtain ⟨g, hg⟩ := unionDesc U u
    refine ⟨g, fun x => ?_⟩
    obtain ⟨⟨i,n⟩, rfl⟩ := hr.2 x
    dsimp only
    rw [he, comp, hv'.iterate_right n.val (r i)]
    unfold p
    rw [Category.assoc, hg, hu]

end Langlands.Ngo.Counting.LatticeQuotient
