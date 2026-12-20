import Langlands.Ngo.Counting.ExtensionMass
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.DegreeTwistsProof
import Langlands.Ngo.Counting.QuotientTwistsProof
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Rational quotient masses and powers of geometric Frobenius -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology
open Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace ExtensionMass

private lemma action_eq {S : Scheme.{u}} {H : GroupScheme S} {X : Over S}
    {a b : SchemeAction H X} (h : a.hom = b.hom) : a = b := by
  cases a
  cases b
  congr

private lemma weight_eq {C : Type*} [Category* C] {K : Type*} {w v : Weight C K}
    (h : ∀ x, w.val x = v.val x) : w = v := by
  cases w
  cases v
  congr
  exact funext h

variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] {K : Type v} [Field K] (χ : geometricPoints k G →* Kˣ)
  (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)

include hχ

/-- Every Galois element agrees on a given geometric point with some nonnegative
power of geometric Frobenius, by openness of the stabilizer. -/
private lemma galois_invariant (g : Gal(AlgebraicClosure k/k)) (p : geometricPoints k G) :
    χ (g • p) = χ p := by
  let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have hd : DenseRange (fun n : ℕ => σ ^ n) :=
    denseRange_zpow_iff_pow.mp (isZHatGenerator_geometricFrobenius k).dense
  have ho : IsOpen {a : Gal(AlgebraicClosure k/k) | a • p = p} :=
    ((finiteFieldPoint k G.X).2.1 p).1
  have hc : Continuous fun a : Gal(AlgebraicClosure k/k) => g⁻¹ * a :=
    continuous_const.mul continuous_id
  obtain ⟨n, hn⟩ := hd.exists_mem_open (ho.preimage hc)
    ⟨g, show (g⁻¹ * g) • p = p by rw [inv_mul_cancel, one_smul]⟩
  change (g⁻¹ * σ ^ n) • p = p at hn
  rw [mul_smul, inv_smul_eq_iff] at hn
  rw [← hn]
  clear hn
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact (hχ _).trans ih

/-- Changing the identification of the closures acts on the projected point
by an automorphism over the base field. -/
private lemma change_closure {E : Type u} [Field E] [Algebra k E]
    (s t : AlgebraicClosure E ≃+* AlgebraicClosure k)
    (hs : ∀ c : k, s (algebraMap E (AlgebraicClosure E) (algebraMap k E c)) =
      algebraMap k (AlgebraicClosure k) c)
    (ht : ∀ c : k, t (algebraMap E (AlgebraicClosure E) (algebraMap k E c)) =
      algebraMap k (AlgebraicClosure k) c)
    (r : Spec (.of (AlgebraicClosure E)) ⟶ G.X.left) (p : geometricPoints k G)
    (hp : p.left = Spec.map (CommRingCat.ofHom s.toRingHom) ≫ r) :
    ∃ q : geometricPoints k G, q.left = Spec.map (CommRingCat.ofHom t.toRingHom) ≫ r ∧
      χ p = χ q := by
  let g : Gal(AlgebraicClosure k/k) := {
    s.symm.trans t with
    commutes' c := by
      change t (s.symm (algebraMap k (AlgebraicClosure k) c)) = _
      rw [← hs c, s.symm_apply_apply, ht, hs] }
  refine ⟨g • p, ?_, (galois_invariant k G χ hχ g p).symm⟩
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ p.left = _
  rw [hp, ← Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom s.toRingHom ≫ CommRingCat.ofHom g.toRingHom =
      CommRingCat.ofHom t.toRingHom := by
    ext z
    change t (s.symm (s z)) = t z
    rw [s.symm_apply_apply]
  rw [he]

/-- The label of the identity arrow between two choices of section gives
a Frobenius coboundary, which disappears under the character. -/
private lemma change_section [IsSmoothRep (pointModule k G)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [SchemeAction G.toGrp X]
    (A : QuotientObject G.toGrp X) (x y : GeoSection k G A) :
    let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
    χ (sectionTwist k G A x σ) = χ (sectionTwist k G A y σ) := by
  intro σ
  obtain ⟨labels, _⟩ := (torsorRealization k G X).2 A A x y
  let h := (labels (𝟙 A)).val
  have he : sectionTwist k G A y σ =
      h * sectionTwist k G A x σ * (geometricFrobeniusOnPoints k G.toGrp h)⁻¹ :=
    (labels (𝟙 A)).property.2 σ
  rw [he, map_mul, map_mul, map_inv, hχ, mul_comm (χ h), mul_assoc, mul_inv_cancel, mul_one]

end ExtensionMass

open ExtensionMass

/-- Over a finite extension, the character-weighted rational quotient mass,
normalized by the neutral point count, equals the degree mass. -/
theorem extensionMass : ExtensionMassStatement.{u,v} := by
  intro k _ _ G _ X _ a hqc K _ _ χ hχ E _ _ _ hf m
  let b := Spec.algebraMap k E
  let GE := (CommGroupScheme.baseChange b).obj G
  let XE := (Over.pullback b).obj X
  let n := Module.finrank k E
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let σE := FiniteField.geometricFrobenius E (AlgebraicClosure E)
  let := geometricAction k G a
  obtain ⟨s, aE, f, r, hs, ha, hproj, _, _, hfrob, _, hstab, e, he, _⟩ :=
    degreeTwists k G X a E
  have haE : aE = Lie.pullAction b a := action_eq ha
  subst aE
  let : SchemeAction GE.toGrp XE := Lie.pullAction b a
  have : LocallyOfFiniteType GE.X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom b)
    infer_instance
  have : LocallyOfFiniteType XE.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd X.hom b)
    infer_instance
  obtain ⟨hsmooth, x, d, _, hd, _, _⟩ := quotientTwists E GE XE (hstab hqc)
  let c := d.trans e
  have power (i : ℕ) (p : geometricPoints k G) : χ ((σ ^ i) p) = χ p := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', MulAut.mul_apply, show ∀ q, χ (σ q) = χ q from hχ, ih]
  let w := twistWeight (σ ^ n) (pointFrobenius k X ^ n) (degreeAction k G a n) χ (power n)
  let W := w.pullback c.functor
  have value (A : QuotientObject GE.toGrp XE) :
      W.val A = (χ (f (sectionTwist E GE A (x A) σE)) : K) := by
    change (χ (e.functor.obj (d.functor.obj A)).back.twist : K) = _
    rw [(he _).2, (hd A).2]
  let H := finiteTypeIdentityComponent G.toGrp
  obtain ⟨j, _⟩ := (degreeNeutral k G n Module.finrank_pos).2.2 E rfl IsAlgClosed.lift
  have mass : (Nat.card (affinePoints H (CommAlgCat.of k E)) : K) *
      weightedCard (hf.of_equivalence c) W = degreeMass k G a χ hχ n hf := by
    unfold W
    rw [weightedCard_pullback, Nat.card_congr j]
    rfl
  constructor
  · rintro ⟨h, v, hv, hm⟩
    have hvw : v = W := by
      apply weight_eq
      intro A
      obtain ⟨p, hp, hpv⟩ := (hv A).2 (x A) s hs
      have heq : p = f (sectionTwist E GE A (x A) σE) :=
        Over.OverMorphism.ext (hp.trans (hproj _).symm)
      rw [hpv, heq, value]
    rw [hm, hvw]
    exact mass
  · intro hm
    refine ⟨hf.of_equivalence c, W, ?_, hm.trans mass.symm⟩
    intro A
    refine ⟨⟨x A⟩, ?_⟩
    intro y t ht
    obtain ⟨q, hq, hχq⟩ := change_closure k G χ hχ s t hs ht _ _
      (hproj (sectionTwist E GE A y σE))
    refine ⟨q, hq, ?_⟩
    let ψ := χ.comp f.toMonoidHom
    have hψ (p : geometricPoints E GE) : ψ (geometricFrobeniusOnPoints E GE.toGrp p) = ψ p := by
      change χ (f _) = χ (f p)
      rw [hfrob]
      exact power n (f p)
    rw [value]
    exact congrArg (fun z : Kˣ => (z : K))
      ((change_section E GE ψ hψ A (x A) y).trans hχq)

end Langlands.Ngo.Counting
