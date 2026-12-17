import Langlands.Ngo.Counting.LatticeRefinement
import Langlands.Ngo.Counting.LatticeOrbitProof
import Langlands.Ngo.Counting.DiscreteLatticeProof
import Langlands.GroupScheme.SchemeActionQuotientGeometry
import Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finite-index refinement of a lattice quotient

Choose a common étale base for the finitely many coset representatives. There the
relative quotient has a split finite étale model. A section of the original
quotient map then identifies the refined quotient with this model locally over
the original quotient.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.Refinement

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]

private theorem discrete {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Etale p] :
    DiscreteTopology X := by
  have := locallyQuasiFinite_of_etale p
  have h := p.isDiscrete_preimage_singleton (IsLocalRing.closedPoint k)
  rw [show p ⁻¹' {IsLocalRing.closedPoint k} = Set.univ from
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _] at h
  exact isDiscrete_univ_iff.mp h

/-- Each point of `Y` has a geometric lift over the specified geometric point of `V`.
The preimage of its singleton in the geometric fiber is open and nonempty. -/
private theorem hits {V Y : Scheme.{u}} (s : V ⟶ Spec (.of k))
    (p : Y ⟶ V) [Etale (p ≫ s)] [Etale p]
    (v : Spec (.of (AlgebraicClosure k)) ⟶ V) [Surjective v] (y : Y) :
    ∃ a : Spec (.of (AlgebraicClosure k)) ⟶ Y, a ≫ p = v ∧
      a (IsLocalRing.closedPoint (AlgebraicClosure k)) = y := by
  let P : Over (Spec (.of (AlgebraicClosure k))) := Over.mk (pullback.snd p v)
  have : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.snd p v)
    infer_instance
  have := discrete (p ≫ s)
  let U : Y.Opens := ⟨{y}, isOpen_discrete _⟩
  obtain ⟨z, hz⟩ := (pullback.fst p v).surjective y
  obtain ⟨a, ha⟩ := ClosedRationalPoints.exists_rationalPoint_mem (X := P)
    (pullback.fst p v ⁻¹ᵁ U) ⟨z, hz⟩
  have e : a.left ≫ pullback.snd p v = 𝟙 _ := Over.w a
  refine ⟨a.left ≫ pullback.fst p v, ?_, ha⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, e]
  exact Category.id_comp v

private theorem etale_over {S : Scheme.{u}} {A B : Over S}
    [Etale A.hom] [Etale B.hom] (f : A ⟶ B) : Etale f.left := by
  have : Etale (f.left ≫ B.hom) := by rw [Over.w]; infer_instance
  exact Etale.of_comp _ B.hom

/-- Bijectivity on this geometric fiber implies surjectivity of both the map and
its diagonal. Étaleness then upgrades both to isomorphisms. -/
private theorem iso_of_fiber {A B V : Over (Spec (.of k))}
    [Etale A.hom] [Etale B.hom] [Etale V.hom]
    (f : A ⟶ B) (p : B ⟶ V) (v : ringTest k (AlgebraicClosure k) ⟶ V)
    [Surjective v.left]
    (h : ∀ b : ringTest k (AlgebraicClosure k) ⟶ B, b ≫ p = v →
      ∃! a : ringTest k (AlgebraicClosure k) ⟶ A, a ≫ f = b) : IsIso f := by
  have := etale_over f
  have := etale_over p
  have hp : Etale (p.left ≫ V.hom) := by rw [Over.w]; infer_instance
  have hs : Surjective f.left := by
    constructor
    intro y
    obtain ⟨b, hb, hy⟩ := hits V.hom p.left v.left y
    let b' : ringTest k (AlgebraicClosure k) ⟶ B := Over.homMk b (by
      rw [← Over.w p, ← Category.assoc, hb, Over.w])
    obtain ⟨a, ha, -⟩ := h b' (Over.OverMorphism.ext hb)
    refine ⟨a.left (IsLocalRing.closedPoint _), ?_⟩
    change (a ≫ f).left _ = _
    rw [ha]
    exact hy
  let q := pullback.fst f.left f.left ≫ f.left ≫ p.left
  have : Etale q := by dsimp [q]; infer_instance
  have : Etale (q ≫ V.hom) := by dsimp [q]; infer_instance
  have hd : Surjective (pullback.diagonal f.left) := by
    constructor
    intro y
    obtain ⟨b, hb, hy⟩ := hits V.hom q v.left y
    have h₁ : (b ≫ pullback.fst f.left f.left) ≫ A.hom = (ringTest k (AlgebraicClosure k)).hom := by
      rw [← Over.w v, ← hb, ← Over.w f]
      simp only [q, Category.assoc, Over.w]
    let a₁ : ringTest k (AlgebraicClosure k) ⟶ A := Over.homMk (b ≫ pullback.fst _ _) h₁
    let a₂ : ringTest k (AlgebraicClosure k) ⟶ A := Over.homMk (b ≫ pullback.snd f.left f.left) (by
      rw [← h₁, ← Over.w f, Category.assoc, Category.assoc,
        pullback.condition_assoc])
    have he : a₁ ≫ f = a₂ ≫ f := Over.OverMorphism.ext (by
      change (b ≫ pullback.fst _ _) ≫ f.left = (b ≫ pullback.snd _ _) ≫ f.left
      rw [Category.assoc, pullback.condition, Category.assoc])
    have hv : (a₁ ≫ f) ≫ p = v := Over.OverMorphism.ext (by
      change ((b ≫ pullback.fst _ _) ≫ f.left) ≫ p.left = _
      simpa only [q, Category.assoc] using hb)
    have e : a₁ = a₂ := (h _ hv).unique rfl he.symm
    have eb : a₁.left ≫ pullback.diagonal f.left = b := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]; rfl
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, e]; rfl
    exact ⟨a₁.left (IsLocalRing.closedPoint (AlgebraicClosure k)),
      (congrArg (fun g => g (IsLocalRing.closedPoint (AlgebraicClosure k))) eb).trans hy⟩
  have : IsIso (pullback.diagonal f.left) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hd⟩
  have : Mono f.left := by
    constructor
    intro Z a b hab
    have e : pullback.fst f.left f.left = pullback.snd f.left f.left :=
      (cancel_epi (pullback.diagonal f.left)).mp (by simp)
    exact (pullback.lift_fst a b hab).symm.trans (by rw [e, pullback.lift_snd])
  have : IsIso f.left := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨_root_.AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono _, hs⟩
  have : IsIso ((Over.forget _).map f) := ‹IsIso f.left›
  exact isIso_of_reflects_iso f (Over.forget _)

private theorem prod_snd {S : Scheme.{u}} (A B : Over S)
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (h : P A.hom) :
    P (prod.snd : A ⨯ B ⟶ B).left :=
  P.of_isPullback (Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (prod.fst : A ⨯ B ⟶ A) prod.snd) (prodIsProd A B)) h

private theorem prod_etale {S : Scheme.{u}} (A B : Over S)
    [Etale A.hom] [Etale B.hom] : Etale (A ⨯ B).hom := by
  have : Etale (prod.snd : A ⨯ B ⟶ B).left := prod_snd A B @Etale inferInstance
  rw [← Over.w (prod.snd : A ⨯ B ⟶ B)]
  infer_instance

local notation "Ω" => ringTest k (AlgebraicClosure k)

private theorem spread (D : Over (Spec (.of k))) [Etale D.hom]
    (I : Type u) [Finite I] (a : I → (Ω ⟶ D)) :
    ∃ (V : Over (Spec (.of k))) (v : Ω ⟶ V) (s : I → (V ⟶ D)),
      Etale V.hom ∧ ∀ i, v ≫ s i = a i := by
  classical
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨V, v, s, hV, hs⟩ := ih (a ∘ e)
    exact ⟨V, v, s ∘ e.symm, hV, fun i => by simpa using hs (e.symm i)⟩
  | h_empty =>
    exact ⟨Over.mk (𝟙 _), Over.homMk (Ω).hom (Category.comp_id _), fun i => i.elim,
      inferInstanceAs (Etale (𝟙 (Spec (.of k)))), fun i => i.elim⟩
  | h_option ih =>
    obtain ⟨V, v, s, hV, hs⟩ := ih (a ∘ some)
    refine ⟨D ⨯ V, prod.lift (a none) v,
      fun i => i.elim prod.fst (fun j => prod.snd ≫ s j), prod_etale D V, ?_⟩
    rintro (_|j)
    · exact prod.lift_fst _ _
    · exact (prod.lift_snd_assoc _ _ _).trans (hs j)

/-- Restrict the product carrying the tuple to the open singleton hit by the tuple. -/
private theorem spread_point (D : Over (Spec (.of k))) [Etale D.hom]
    (I : Type u) [Finite I] (a : I → (Ω ⟶ D)) :
    ∃ (V : Over (Spec (.of k))) (v : Ω ⟶ V) (s : I → (V ⟶ D)),
      Etale V.hom ∧ Surjective v.left ∧ Surjective V.hom ∧ ∀ i, v ≫ s i = a i := by
  obtain ⟨B, b, s, hB, hs⟩ := spread D I a
  have := discrete B.hom
  let z := IsLocalRing.closedPoint (AlgebraicClosure k)
  let U : B.left.Opens := ⟨{b.left z}, isOpen_discrete _⟩
  let V : Over (Spec (.of k)) := Over.mk (U.ι ≫ B.hom)
  let j : V ⟶ B := Over.homMk U.ι
  have : Subsingleton (Ω).left := inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure k))))
  have hr : Set.range b.left ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨b.left x, congrArg b.left (Subsingleton.elim x z)⟩, rfl⟩
  let v : Ω ⟶ V := Over.homMk (IsOpenImmersion.lift U.ι b.left hr) (by
    change _ ≫ U.ι ≫ B.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have hj : v ≫ j = b := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have : Etale V.hom := inferInstanceAs (Etale (U.ι ≫ B.hom))
  refine ⟨V, v, fun i => j ≫ s i, this, ⟨fun x => ⟨z, ?_⟩⟩, ⟨fun x => ⟨v.left z, ?_⟩⟩, ?_⟩
  · apply Subtype.ext
    exact (v.left z).property.trans x.property.symm
  · exact Subsingleton.elim _ _
  · intro i
    rw [← Category.assoc, hj, hs]

private theorem representatives {A P Q : Type u} [CommGroup A] [Group P] [Group Q]
    (f : P →* A) (g : Q →* A) (hf : Function.Injective f) (hg : Function.Injective g)
    (l : Q → P) (hl : ∀ q, f (l q) = g q)
    (hi : (g.range.subgroupOf f.range).FiniteIndex) :
    ∃ (I : Type u) (_ : Finite I) (_ : Nonempty I) (a : I → P),
      ∀ p : P, ∃! b : Q × I, l b.1 * a b.2 = p := by
  classical
  let H := g.range.subgroupOf f.range
  let I := f.range ⧸ H
  let c : P →* I := (QuotientGroup.mk' H).comp f.rangeRestrict
  have hc : Function.Surjective c :=
    (QuotientGroup.mk'_surjective H).comp f.rangeRestrict_surjective
  choose a ha using hc
  have hk : ∀ q, c (l q) = 1 := by
    intro q
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨q, (hl q).symm⟩
  refine ⟨I, inferInstance, inferInstance, a, fun p => ?_⟩
  have hm : c (p * (a (c p))⁻¹) = 1 := by rw [map_mul, map_inv, ha, mul_inv_cancel]
  obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff (f.rangeRestrict (p * (a (c p))⁻¹)) (N := H)).mp hm
  change g q = f (p * (a (c p))⁻¹) at hq
  have he : l q * a (c p) = p := by rw [hf ((hl q).trans hq), inv_mul_cancel_right]
  refine ⟨(q, c p), he, ?_⟩
  rintro ⟨r, i⟩ (h : l r * a i = p)
  have hi : i = c p := by rw [← h, map_mul, hk, one_mul, ha]
  subst i
  have e := mul_right_cancel (h.trans he.symm)
  exact Prod.ext (hg (by rw [← hl, ← hl, e])) rfl

open CoproductChart

private theorem sigma_lift {V : Over (Spec (.of k))} {I : Type u}
    (v : Ω ⟶ V) (m : Ω ⟶ sigmaOver (fun _ : I => V))
    (hm : m ≫ sigmaOverDesc (fun _ : I => V) (fun _ => 𝟙 V) = v) :
    ∃ i : I, m = v ≫ sigmaOverι (fun _ : I => V) i := by
  let F : I → Over (Spec (.of k)) := fun _ => V
  let z := IsLocalRing.closedPoint (AlgebraicClosure k)
  obtain ⟨i, x, hx⟩ := (sigmaOpenCover (fun _ : I => V.left)).exists_eq (m.left z)
  let j : V ⟶ sigmaOver F := sigmaOverι F i
  have hr : Set.range m.left ⊆ Set.range j.left := by
    rintro _ ⟨y, rfl⟩
    have : Subsingleton (Ω).left := inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure k))))
    rw [Subsingleton.elim y z]
    exact ⟨x, hx⟩
  have : _root_.AlgebraicGeometry.IsOpenImmersion j.left := isOpenImmersion_ι F i
  let w : Ω ⟶ V := Over.homMk (IsOpenImmersion.lift j.left m.left hr) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have hw : w ≫ j = m := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨i, ?_⟩
  rw [← hw] at hm ⊢
  rw [Category.assoc, show j ≫ _ = 𝟙 V from ι_desc F (fun _ => 𝟙 V) i, Category.comp_id] at hm
  rw [hm]

variable {S : Scheme.{u}} {D E : GroupScheme S}

private theorem decompose_of_iso {V M : Over S} (l : E.X ⟶ D.X)
    (s : M ⟶ D.X) (r : M ⟶ V)
    (f : E.X ⨯ M ⟶ D.X ⨯ V)
    (hf : ∀ (T : Over S) (w : T ⟶ E.X ⨯ M), w ≫ f =
      prod.lift ((w ≫ prod.fst ≫ l) * (w ≫ prod.snd ≫ s)) (w ≫ prod.snd ≫ r))
    [IsIso f] (T : Over S) (d : T ⟶ D.X) (t : T ⟶ V) :
    ∃! m : T ⟶ M, m ≫ r = t ∧ ∃ e : T ⟶ E.X, (e ≫ l) * (m ≫ s) = d := by
  let w := prod.lift d t ≫ inv f
  have hw : w ≫ f = prod.lift d t := by simp [w]
  have e := (hf _ w).symm.trans hw
  refine ⟨w ≫ prod.snd, ⟨?_, w ≫ prod.fst, ?_⟩, ?_⟩
  · simpa only [prod.lift_snd, Category.assoc] using congrArg (fun g => g ≫ prod.snd) e
  · simpa only [prod.lift_fst, Category.assoc] using congrArg (fun g => g ≫ prod.fst) e
  · rintro m ⟨hm, b, hb⟩
    have he : prod.lift b m = w := by
      apply (cancel_mono f).mp
      rw [hw, hf, prod.lift_fst_assoc, prod.lift_snd_assoc, prod.lift_snd_assoc, hb, hm]
    rw [← he, prod.lift_snd]

/-- On an étale cover `V`, the finite coproduct `M` of copies of `V` parametrizes
the cosets on arbitrary tests. This allows the index to vary on a disconnected test. -/
private theorem split {D E : GroupScheme (Spec (.of k))} [Etale D.X.hom] [Etale E.X.hom]
    (l : E.X ⟶ D.X) (I : Type u) [Finite I] [Nonempty I] (a : I → (Ω ⟶ D.X))
    (ha : ∀ d : Ω ⟶ D.X, ∃! b : (Ω ⟶ E.X) × I, (b.1 ≫ l) * a b.2 = d) :
    ∃ (V M : Over (Spec (.of k))) (r : M ⟶ V) (s : M ⟶ D.X),
      Etale V.hom ∧ Surjective V.hom ∧ IsFinite r.left ∧ Etale r.left ∧ Surjective r.left ∧
      ∀ (T : Over (Spec (.of k))) (d : T ⟶ D.X) (t : T ⟶ V),
        ∃! m : T ⟶ M, m ≫ r = t ∧ ∃ e : T ⟶ E.X, (e ≫ l) * (m ≫ s) = d := by
  obtain ⟨V, v, u, hV, hv, hV', hu⟩ := spread_point D.X I a
  let F : I → Over (Spec (.of k)) := fun _ => V
  let M := sigmaOver F
  let r : M ⟶ V := sigmaOverDesc F (fun _ => 𝟙 V)
  let s : M ⟶ D.X := sigmaOverDesc F u
  have hr : Etale r.left := by
    change Etale (Sigma.desc (fun _ : I => 𝟙 V.left))
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ => inferInstance)
  have hfin : IsFinite r.left := by
    have : IsProper r.left := FiniteCoproduct.isProper_sigmaDesc (fun _ : I => V.left)
      (fun _ => 𝟙 V.left) (fun _ => inferInstance)
    have := locallyQuasiFinite_of_etale r.left
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  have hsur : Surjective r.left := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have e : (sigmaOverι F i).left ≫ r.left = 𝟙 V.left :=
      congrArg Over.Hom.left (ι_desc F (fun _ => 𝟙 V) i)
    exact ⟨fun y => ⟨(sigmaOverι F i).left y, congrArg (fun f => f y) e⟩⟩
  have : Etale M.hom := by rw [← Over.w r]; infer_instance
  have := prod_etale E.X M
  have := prod_etale D.X V
  let f : E.X ⨯ M ⟶ D.X ⨯ V := prod.lift ((prod.fst ≫ l) * (prod.snd ≫ s)) (prod.snd ≫ r)
  have hf : ∀ (T : Over (Spec (.of k))) (w : T ⟶ E.X ⨯ M), w ≫ f =
      prod.lift ((w ≫ prod.fst ≫ l) * (w ≫ prod.snd ≫ s)) (w ≫ prod.snd ≫ r) := by
    intro T w
    apply prod.hom_ext
    · rw [Category.assoc, show f ≫ prod.fst = _ from prod.lift_fst _ _, MonObj.comp_mul,
        prod.lift_fst]
    · rw [Category.assoc, show f ≫ prod.snd = _ from prod.lift_snd _ _, prod.lift_snd]
  have : IsIso f := by
    apply iso_of_fiber f prod.snd v
    intro b hb
    obtain ⟨⟨e, i⟩, he, hun⟩ := ha (b ≫ prod.fst)
    change (e ≫ l) * a i = b ≫ prod.fst at he
    refine ⟨prod.lift e (v ≫ sigmaOverι F i), ?_, ?_⟩
    · change prod.lift e (v ≫ sigmaOverι F i) ≫ f = b
      rw [hf, prod.lift_fst_assoc, prod.lift_snd_assoc, prod.lift_snd_assoc]
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, show sigmaOverι F i ≫ s = _ from ι_desc F u i, hu, he]
      · rw [prod.lift_snd, Category.assoc, show sigmaOverι F i ≫ r = 𝟙 V from
          ι_desc F (fun _ => 𝟙 V) i, Category.comp_id, hb]
    · intro w hw
      rw [hf] at hw
      have hm : (w ≫ prod.snd) ≫ r = v := by
        rw [← hw, prod.lift_snd] at hb
        exact (Category.assoc _ _ _).trans hb
      obtain ⟨j, hj⟩ := sigma_lift v (w ≫ prod.snd) hm
      have h₁ : (w ≫ prod.fst ≫ l) * (w ≫ prod.snd ≫ s) = b ≫ prod.fst :=
        (prod.lift_fst _ _).symm.trans (congrArg (fun g => g ≫ prod.fst) hw)
      rw [← Category.assoc, ← Category.assoc, hj, Category.assoc v,
        show sigmaOverι F j ≫ s = _ from ι_desc F u j, hu] at h₁
      have eq := hun (w ≫ prod.fst, j) h₁
      apply prod.hom_ext
      · rw [prod.lift_fst]; exact congrArg Prod.fst eq
      · rw [prod.lift_snd, hj, show j = i from congrArg Prod.snd eq]
  exact ⟨V, M, r, s, hV, hV', hfin, hr, hsur, decompose_of_iso (E := E) l s r f hf⟩

variable {X Y U W : Over S}

private theorem invariant (b : SchemeAction D X) (π : X ⟶ Y)
    (hπ : IsFppfActionQuotient b ((schemeSheaf S).map π))
    {T : Over S} (d : T ⟶ D.X) (x : T ⟶ X) : b.act d x ≫ π = x ≫ π := by
  open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
    have h := congrArg (fun g => g.hom.app (op T) (⟨lift d x⟩ :
      ((schemeYoneda S).obj (D.X ⊗ X)).obj (op T))) hπ.choose
    change (ULift.up (b.act d x ≫ π) : ULift.{u+1} (T ⟶ Y)) =
      ⟨(lift d x ≫ snd D.X X) ≫ π⟩ at h
    simpa only [lift_snd] using congrArg ULift.down h

private theorem comparison (b : SchemeAction E X) (π : X ⟶ Y)
    (h : ∀ (T : Over S) (e : T ⟶ E.X) (x : T ⟶ X), b.act e x ≫ π = x ≫ π)
    {Q : FppfSheaf S} (q : (schemeSheaf S).obj X ⟶ Q) (hq : IsFppfActionQuotient b q) :
    ∃! p : Q ⟶ (schemeSheaf S).obj Y, q ≫ p = (schemeSheaf S).map π := by
  obtain ⟨w, ⟨hc⟩⟩ := hq
  open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
    have hw : (schemeSheaf S).map b.hom ≫ (schemeSheaf S).map π =
        (schemeSheaf S).map (snd E.X X) ≫ (schemeSheaf S).map π := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg
      simpa only [SchemeAction.act, lift_fst_snd, Category.id_comp] using
        h (E.X ⊗ X) (fst E.X X) (snd E.X X)
    have he : q ≫ Cofork.IsColimit.desc hc _ hw = (schemeSheaf S).map π :=
      Cofork.IsColimit.π_desc' hc _ hw
    exact ⟨_, he, fun r hr => Cofork.IsColimit.hom_ext hc (hr.trans he.symm)⟩

private theorem represented_quotient (b : SchemeAction E X) (Z : Over S)
    (e : (schemeYoneda S).obj Z ≅ b.quotientSheaf.obj) :
    ∃ q : X ⟶ Z, IsFppfActionQuotient b ((schemeSheaf S).map q) := by
  let i : b.quotientSheaf ≅ (schemeSheaf S).obj Z :=
    { hom := ObjectProperty.homMk e.inv
      inv := ObjectProperty.homMk e.hom
      hom_inv_id := ObjectProperty.hom_ext _ e.inv_hom_id
      inv_hom_id := ObjectProperty.hom_ext _ e.hom_inv_id }
  obtain ⟨q, hq⟩ := (schemeSheaf S).map_surjective (b.quotientMap ≫ i.hom)
  refine ⟨q, ?_⟩
  rw [hq]
  obtain ⟨w, ⟨hc⟩⟩ := b.quotientMap_isFppfActionQuotient
  exact ⟨by rw [← Category.assoc, w, Category.assoc],
    ⟨IsColimit.ofIsoColimit hc (Cofork.ext i rfl)⟩⟩

/-- A pullback criterion for the comparison map out of a sheaf quotient.
Check unique lifts for classes represented by maps to `X`, then glue the lifts
on the covering image sieve of each section of `Q`. -/
private theorem local_square {Q : FppfSheaf S}
    (π : X ⟶ Y) (q : (schemeSheaf S).obj X ⟶ Q) [Epi q]
    (p : Q ⟶ (schemeSheaf S).obj Y) (hp : q ≫ p = (schemeSheaf S).map π)
    (g : U ⟶ Y) (c : W ⟶ X) (r : W ⟶ U) (hw : c ≫ π = r ≫ g)
    (hlift : ∀ (T : Over S) (x : T ⟶ X) (u : T ⟶ U), x ≫ π = u ≫ g →
      ∃! w : T ⟶ W, q.hom.app (op T) ⟨w ≫ c⟩ = q.hom.app (op T) ⟨x⟩ ∧ w ≫ r = u) :
    IsPullback ((schemeYoneda S).map c ≫ q.hom) ((schemeYoneda S).map r) p.hom
      ((schemeYoneda S).map g) := by
  have hq : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) q.hom :=
    (Sheaf.isLocallySurjective_iff_epi q).mpr inferInstance
  have hqp (T : Over S) (x : T ⟶ X) :
      p.hom.app (op T) (q.hom.app (op T) ⟨x⟩) = ⟨x ≫ π⟩ :=
    congrArg (fun m => m.hom.app (op T) ⟨x⟩) hp
  have hinj {T : Over S} (w w' : T ⟶ W)
      (h : q.hom.app (op T) ⟨w ≫ c⟩ = q.hom.app (op T) ⟨w' ≫ c⟩) (e : w ≫ r = w' ≫ r) :
      w = w' :=
    (hlift T (w' ≫ c) (w' ≫ r) (by rw [Category.assoc, hw, Category.assoc])).unique
      ⟨h, e⟩ ⟨rfl, rfl⟩
  have hnat {T V : Over S} (a : V ⟶ T) (x : T ⟶ X) :
      q.hom.app (op V) ⟨a ≫ x⟩ = Q.obj.map a.op (q.hom.app (op T) ⟨x⟩) :=
    NatTrans.naturality_apply q.hom a.op ⟨x⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨T⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨w⟩
    apply ULift.ext
    change (p.hom.app (op T) (q.hom.app (op T) ⟨w ≫ c⟩)).down = (w ≫ r) ≫ g
    rw [hqp, Category.assoc, hw, Category.assoc]
  · rintro ⟨w⟩ ⟨w'⟩ ⟨h, h'⟩
    exact congrArg ULift.up (hinj w w' h (congrArg ULift.down h'))
  · rintro z ⟨u⟩ hz
    change p.hom.app (op T) z = ⟨u ≫ g⟩ at hz
    let J := CategoryTheory.Presheaf.imageSieve q.hom z
    have hJ : J ∈ fppfTopology S T :=
      CategoryTheory.Presheaf.imageSieve_mem (fppfTopology S) q.hom z
    have hloc : ∀ ⦃V : Over S⦄ (a : V ⟶ T), J a →
        ∃ w : V ⟶ W, q.hom.app (op V) ⟨w ≫ c⟩ = Q.obj.map a.op z ∧ w ≫ r = a ≫ u := by
      rintro V a ⟨⟨x⟩, hx⟩
      have he : x ≫ π = (a ≫ u) ≫ g := by
        have e := hqp V x
        rw [hx, NatTrans.naturality_apply, hz] at e
        exact (congrArg ULift.down e.symm).trans (Category.assoc a u g).symm
      obtain ⟨w, ⟨hc, hr⟩, -⟩ := hlift V x (a ≫ u) he
      exact ⟨w, hc.trans hx, hr⟩
    choose w hc hr using hloc
    let fam : Presieve.FamilyOfElements (yoneda.obj W) J.arrows := fun _ a ha => w a ha
    have hf : fam.Compatible := by
      intro V₁ V₂ V₃ b₁ b₂ a₁ a₂ h₁ h₂ e
      apply hinj (b₁ ≫ w a₁ h₁) (b₂ ≫ w a₂ h₂)
      · rw [Category.assoc, Category.assoc, hnat b₁, hnat b₂, hc, hc,
          ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
      · rw [Category.assoc, Category.assoc, hr, hr, ← Category.assoc, ← Category.assoc, e]
    have hs := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := fppfTopology S) (yoneda.obj W) J hJ
    let y : T ⟶ W := hs.amalgamate fam hf
    have hy {V : Over S} (a : V ⟶ T) (ha : J a) : a ≫ y = w a ha := hs.valid_glue hf a ha
    refine ⟨⟨y⟩, ?_, ?_⟩
    · change q.hom.app (op T) ⟨y ≫ c⟩ = z
      apply (((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp Q.property) J hJ).isSeparatedFor.ext
      intro V a ha
      rw [← hnat, ← Category.assoc, hy a ha, hc]
    · apply ULift.ext
      change y ≫ r = u
      apply (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := fppfTopology S) (yoneda.obj U) J hJ).isSeparatedFor.ext
      intro V a ha
      change a ≫ y ≫ r = a ≫ u
      rw [← Category.assoc, hy a ha, hr]

private theorem orbit_eq (b : SchemeAction E X)
    (hfree : ∀ (T : Over S) (x : T ⟶ X), Function.Injective (fun e => b.act e x))
    {Q : FppfSheaf S} (q : (schemeSheaf S).obj X ⟶ Q) (hq : IsFppfActionQuotient b q)
    {T : Over S} (x y : T ⟶ X) :
    q.hom.app (op T) ⟨x⟩ = q.hom.app (op T) ⟨y⟩ ↔ ∃ e : T ⟶ E.X, b.act e x = y := by
  constructor
  · intro h
    exact (b.existsUnique_act_of_isFppfActionQuotient hfree hq x y h).exists
  · rintro ⟨e, rfl⟩
    open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
      have h := congrArg (fun g => g.hom.app (op T) (⟨lift e x⟩ :
        ((schemeYoneda S).obj (E.X ⊗ X)).obj (op T))) hq.choose
      change q.hom.app (op T) ⟨b.act e x⟩ = q.hom.app (op T) ⟨lift e x ≫ snd E.X X⟩ at h
      simpa only [lift_snd] using h.symm

/-- Translate the section `x` by the representatives defined over `V`.
Passing to `E`-orbits gives the pullback of `Q` over `U`. -/
private theorem model {M V : Over S} (l : E.X ⟶ D.X) (r : M ⟶ V) (s : M ⟶ D.X)
    (hs : ∀ (T : Over S) (d : T ⟶ D.X) (t : T ⟶ V),
        ∃! m : T ⟶ M, m ≫ r = t ∧ ∃ e : T ⟶ E.X, (e ≫ l) * (m ≫ s) = d)
    (a : SchemeAction D X) (b : SchemeAction E X)
    (hl : ∀ (T : Over S) (e : T ⟶ E.X) (x : T ⟶ X), b.act e x = a.act (e ≫ l) x)
    (ha : ∀ (T : Over S) (x : T ⟶ X), Function.Injective (fun d => a.act d x))
    (hb : ∀ (T : Over S) (x : T ⟶ X), Function.Injective (fun e => b.act e x))
    (π : X ⟶ Y) (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π))
    {Q : FppfSheaf S} (q : (schemeSheaf S).obj X ⟶ Q) (hq : IsFppfActionQuotient b q)
    (p : Q ⟶ (schemeSheaf S).obj Y) (hp : q ≫ p = (schemeSheaf S).map π)
    (x : U ⟶ X) (t : U ⟶ V) :
    ∃ c : pullback r t ⟶ X, c ≫ π = pullback.snd r t ≫ x ≫ π ∧
      IsPullback ((schemeYoneda S).map c ≫ q.hom) ((schemeYoneda S).map (pullback.snd r t))
        p.hom ((schemeYoneda S).map (x ≫ π)) := by
  have : Epi q := Cofork.IsColimit.epi hq.choose_spec.some
  let c := a.act (pullback.fst r t ≫ s) (pullback.snd r t ≫ x)
  have hw : c ≫ π = pullback.snd r t ≫ x ≫ π :=
    (invariant a π hπ _ _).trans (Category.assoc _ _ _)
  refine ⟨c, hw, local_square π q p hp (x ≫ π) c _ hw ?_⟩
  intro T y u hy
  obtain ⟨d, hd, -⟩ := a.existsUnique_act_of_isFppfActionQuotient ha hπ (u ≫ x) y
    (congrArg ULift.up ((Category.assoc u x π).trans hy.symm))
  obtain ⟨m, ⟨hm, e, he⟩, hu⟩ := hs T d (u ≫ t)
  have hc (w : T ⟶ pullback r t) (hw' : w ≫ pullback.snd r t = u) (e' : T ⟶ E.X) :
      b.act e' (w ≫ c) = a.act ((e' ≫ l) * ((w ≫ pullback.fst r t) ≫ s)) (u ≫ x) := by
    dsimp only [c]
    rw [hl, a.naturality, ← Category.assoc w (pullback.snd _ _), hw', a.act_mul,
      Category.assoc w (pullback.fst _ _)]
  refine ⟨pullback.lift m u hm, ⟨(orbit_eq b hb q hq _ _).mpr ⟨e, ?_⟩,
    pullback.lift_snd _ _ _⟩, ?_⟩
  · rw [hc _ (pullback.lift_snd _ _ _), pullback.lift_fst, he, hd]
  · rintro w ⟨hw₁, hw₂⟩
    obtain ⟨e', he'⟩ := (orbit_eq b hb q hq _ _).mp hw₁
    rw [hc w hw₂] at he'
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hu
      exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hw₂],
        e', ha T (u ≫ x) (he'.trans hd.symm)⟩
    · exact hw₂.trans (pullback.lift_snd _ _ _).symm

private theorem local_properties {V M : Over S} (r : M ⟶ V) (t : U ⟶ V)
    [IsFinite r.left] [Etale r.left] [Surjective r.left] :
    IsFinite (pullback.snd r t).left ∧ Etale (pullback.snd r t).left ∧
      Surjective (pullback.snd r t).left := by
  have h := (IsPullback.of_hasPullback r t).map (Over.forget S)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) h ‹IsFinite r.left›,
    MorphismProperty.of_isPullback (P := @Etale) h ‹Etale r.left›,
    MorphismProperty.of_isPullback (P := @Surjective) h ‹Surjective r.left›⟩

private theorem descend (g : U ⟶ Y) [Etale g.left] [Surjective g.left]
    (Q : FppfSheaf S) (p : Q ⟶ (schemeSheaf S).obj Y)
    (hloc : ∀ (T : Over S) (t : T ⟶ U), ∃ (Z : Over S) (z : Z ⟶ T)
      (c : (schemeYoneda S).obj Z ⟶ Q.obj),
      IsPullback c ((schemeYoneda S).map z) p.hom ((schemeYoneda S).map (t ≫ g)) ∧
      IsFinite z.left ∧ Etale z.left) :
    ∃ Z : Over S, Nonempty ((schemeYoneda S).obj Z ≅ Q.obj) := by
  obtain ⟨Z, _, e, -⟩ := LocallyQuasiFiniteDescent.fppfSeparatedLocallyQuasiFiniteDescent
    S Q Y p.hom _ (generate_singleton_mem_fppfTopology g) (by
      rintro T f ⟨A, t, a, ha, he⟩
      cases ha
      subst f
      obtain ⟨Z, z, c, hpb, hf, het⟩ := hloc T t
      exact ⟨Z, z, c, hpb, inferInstance, locallyQuasiFinite_of_etale z.left, inferInstance⟩)
  exact ⟨Z, ⟨e⟩⟩

private theorem descend_properties {Z : Over S}
    (g : U ⟶ Y) [Etale g.left] [Surjective g.left] (p : Z ⟶ Y)
    (c : W ⟶ Z) (z : W ⟶ U) [IsFinite z.left] [Etale z.left] [Surjective z.left]
    (hpb : IsPullback ((schemeYoneda S).map c) ((schemeYoneda S).map z)
      ((schemeYoneda S).map p) ((schemeYoneda S).map g)) :
    IsFinite p.left ∧ Etale p.left ∧ Surjective p.left ∧
      (QuasiCompact Y.hom → QuasiCompact Z.hom) ∧
      (LocallyOfFiniteType Y.hom → LocallyOfFiniteType Z.hom) ∧
      (IsSeparated Y.hom → IsSeparated Z.hom) := by
  have hw : c ≫ p = z ≫ g := (schemeYoneda S).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hpb.w])
  have h := ((IsPullback.of_map (schemeYoneda S) hw hpb).map (Over.forget S)).flip
  have hf : IsFinite p.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsFinite) (Q := @Etale ⊓ @Surjective) h ⟨‹Etale g.left›, ‹Surjective g.left›⟩
    ‹IsFinite z.left›
  have : MorphismProperty.DescendsAlong (@Etale.{u}) (@Etale.{u} ⊓ @Surjective.{u}) :=
    SchemeFlatPropertyDescent.descendsAlong_etale_surjective _
  have het : Etale p.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) (Q := @Etale ⊓ @Surjective) h ⟨‹Etale g.left›, ‹Surjective g.left›⟩
    ‹Etale z.left›
  have : Surjective (c.left ≫ p.left) := by
    change Surjective (c ≫ p).left
    rw [hw]
    exact inferInstanceAs (Surjective (z.left ≫ g.left))
  refine ⟨hf, het, Surjective.of_comp c.left _, ?_, ?_, ?_⟩ <;>
    intro hY <;> rw [← Over.w p] <;> infer_instance

private theorem refinement (horb : LatticeOrbitStatement.{u}) (hdisc : DiscreteLatticeStatement.{u}) :
    LatticeRefinementStatement.{u} := by
  intro k _ _ G _ L' L hL hi X Y _ a π hstab hπ
  obtain ⟨i, hi', -⟩ := (hdisc k G).2 L' L hL
  let l := i.hom.hom
  have hil : l ≫ L.incl.hom.hom = L'.incl.hom.hom := congrArg (fun f => f.hom.hom) hi'
  have := L.mono
  have := L'.mono
  obtain ⟨I, hI, hn, reps, hreps⟩ := representatives
    (affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k)))
    (affinePointsTarget L'.D L'.incl (CommAlgCat.of k (AlgebraicClosure k)))
    (fun _ _ h => (cancel_mono L.incl.hom.hom).mp h)
    (fun _ _ h => (cancel_mono L'.incl.hom.hom).mp h) (fun q => q ≫ l)
    (fun q => (Category.assoc q l _).trans (congrArg (fun m => q ≫ m) hil)) hi
  have := L.étale
  have := L'.étale
  obtain ⟨V, M, r, s, hV, hVs, hfin, het, hsur, hs⟩ :=
    split (D := L.D) (E := L'.D) l I reps hreps
  let b := a.restrict L'.incl
  let d := a.restrict L.incl
  have hl (T : Over (Spec (.of k))) (e : T ⟶ L'.D.X) (x : T ⟶ X) :
      b.act e x = d.act (e ≫ l) x := by
    simp only [b, d, SchemeAction.restrict_act, Category.assoc, hil]
  obtain ⟨ha, hmap⟩ := horb k G L X a hstab
  obtain ⟨hπe, hπs, -⟩ := hmap Y π hπ
  have hb := (horb k G L' X a hstab).1
  have hinv (T : Over (Spec (.of k))) (e : T ⟶ L'.D.X) (x : T ⟶ X) :
      b.act e x ≫ π = x ≫ π := by rw [hl, invariant d π hπ]
  let g : V ⨯ X ⟶ Y := prod.snd ≫ π
  have : Etale (prod.snd : V ⨯ X ⟶ X).left := prod_snd V X @Etale hV
  have : Surjective (prod.snd : V ⨯ X ⟶ X).left := prod_snd V X @Surjective hVs
  have : Etale g.left := inferInstanceAs (Etale ((prod.snd : V ⨯ X ⟶ X).left ≫ π.left))
  have : Surjective g.left := inferInstanceAs (Surjective ((prod.snd : V ⨯ X ⟶ X).left ≫ π.left))
  constructor
  · obtain ⟨p, hp, -⟩ := comparison b π hinv b.quotientMap b.quotientMap_isFppfActionQuotient
    obtain ⟨Z, ⟨e⟩⟩ := descend g b.quotientSheaf p (by
      intro T t
      obtain ⟨c, -, hc⟩ := model l r s hs d b hl ha hb π hπ b.quotientMap
        b.quotientMap_isFppfActionQuotient p hp (t ≫ prod.snd) (t ≫ prod.fst)
      obtain ⟨hf, he, -⟩ := local_properties r (t ≫ prod.fst)
      rw [Category.assoc t prod.snd π] at hc
      exact ⟨_, _, _, hc, hf, he⟩)
    exact ⟨Z, represented_quotient b Z e⟩
  · intro Z q hq
    obtain ⟨p, hp, hu⟩ := comparison b π hinv _ hq
    constructor
    · obtain ⟨p', rfl⟩ := (schemeSheaf _).map_surjective p
      refine ⟨p', (schemeSheaf _).map_injective (by rw [Functor.map_comp, hp]), ?_⟩
      intro y hy
      apply (schemeSheaf _).map_injective
      exact hu _ (by dsimp only; rw [← Functor.map_comp, hy])
    · intro p' hp'
      have he : (schemeSheaf _).map q ≫ (schemeSheaf _).map p' = (schemeSheaf _).map π := by
        rw [← Functor.map_comp, hp']
      obtain ⟨c, -, hc⟩ := model l r s hs d b hl ha hb π hπ _ hq _ he
        (prod.snd : V ⨯ X ⟶ X) prod.fst
      obtain ⟨hf, he', hs'⟩ := local_properties r (prod.fst : V ⨯ X ⟶ V)
      exact descend_properties g p' (c ≫ q) (pullback.snd r (prod.fst : V ⨯ X ⟶ V))
        (by rw [Functor.map_comp]; exact hc)

end Langlands.Ngo.Counting.Refinement

namespace Langlands.Ngo.Counting

universe u

/-- Finite-index refinement preserves representability and induces a surjective
finite étale comparison map. -/
theorem latticeRefinement : LatticeRefinementStatement.{u} :=
  Refinement.refinement latticeOrbit discreteLattice

end Langlands.Ngo.Counting
