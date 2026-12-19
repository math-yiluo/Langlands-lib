import Langlands.Ngo.Counting.DegreeLattice
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.DegreeSchemeProof
import Langlands.Ngo.Counting.LatticeActionProof
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.CategoryTheory.GroupoidPresentationProof

/-! # Trace powers after passage to a represented lattice quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace DegreeLattice

variable {k : Type u} [Field k] [Finite k]
  {G Q : CommGroupScheme (Spec (.of k))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q.X.hom]
  {X Y : Over (Spec (.of k))}

/-- Count both fixed kernels using the same extension of the base field. -/
private theorem fixedCard
    (i : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp)
    (n : ℕ) (hn : 0 < n) :
    Nat.card (FixedKernel (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp ^ n)) =
    Nat.card (FixedKernel (componentProjection k Q) (geometricFrobeniusOnPoints k Q.toGrp ^ n)) := by
  let E := FiniteField.galoisExtension k n
  have : Finite E := Module.finite_of_finite k
  have hE : Module.finrank k E = n := FiniteField.finrank_galoisExtension k n hn.ne'
  let j := FiniteField.galoisExtension.liftAlgebraicClosure k n
  obtain ⟨eG, -⟩ := (degreeNeutral k G n hn).2.2 E hE j
  obtain ⟨eQ, -⟩ := (degreeNeutral k Q n hn).2.2 E hE j
  refine Nat.card_congr (eG.symm.trans (Equiv.trans ?_ eQ))
  exact Iso.homCongr (Iso.refl _) ((Grp.forget (Over (Spec (.of k)))).mapIso i)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q.X.hom] in
private theorem projectFrobenius (q : G.toGrp ⟶ Q.toGrp) (g : geometricPoints k G) :
    geometricHom k G Q q (geometricFrobeniusOnPoints k G.toGrp g) =
      geometricFrobeniusOnPoints k Q.toGrp (geometricHom k G Q q g) :=
  Category.assoc (ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom)
    g q.hom.hom

omit [LocallyOfFiniteType Q.X.hom] in
/-- The geometric kernel acts simply transitively on each fibre, independently
of the degree. Both projections commute with every power of Frobenius. -/
private theorem compareTwists [LocallyOfFiniteType X.hom]
    (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp)
    (hf : Function.Surjective (geometricHom k G Q q)) (hk : (geometricHom k G Q q).ker = L.points)
    (a : SchemeAction G.toGrp X) (b : SchemeAction Q.toGrp Y) (π : X ⟶ Y)
    (ha : HasQuasiCompactGeometricStabilizers k G a) (hπ : IsOrbitQuotient L a π)
    (hb : IsActionMap a b q π) (n : ℕ) :
    letI := geometricAction k G a
    letI := geometricAction k Q b
    ∃ e : DegreeTwists k G a n ≌ DegreeTwists k Q b n,
      ∀ z, (e.functor.obj z).back.twist = geometricHom k G Q q z.back.twist := by
  let := geometricAction k G a
  let := geometricAction k Q b
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let σQ := geometricFrobeniusOnPoints k Q.toGrp
  let τ : Equiv.Perm _ := pointFrobenius k X
  let τY : Equiv.Perm _ := pointFrobenius k Y
  let f := geometricHom k G Q q
  let p := geometricMap k π
  obtain ⟨-, -, hp, hfibre⟩ := (latticeOrbit k G L X a ha).2 Y π hπ
  have hs (g) : f ((σ ^ n) g) = (σQ ^ n) (f g) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
      exact (projectFrobenius q _).trans (congrArg σQ ih)
  have ht (x) : p ((τ ^ n) x) = (τY ^ n) (p x) := by
    clear hs
    have h (y) : p (τ y) = τY (p y) := Category.assoc
      (ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom) y π
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  have hk' (g) : f g = 1 ↔ g ∈ L.points := by rw [← hk]; rfl
  have htorsor (x y) (h : p x = p y) : ∃! g, f g = 1 ∧ g • x = y := by
    obtain ⟨d, hd, hu⟩ := (hfibre x y).mp h
    refine ⟨d.val, ⟨(hk' _).mpr d.property, hd⟩, fun g hg => ?_⟩
    exact congrArg Subtype.val (hu ⟨g, (hk' _).mp hg.1⟩ hg.2)
  obtain ⟨e, he, -⟩ := freeQuotient.{u, u, u, u, 0}
    (geometricPoints k G) (RingPoint k X (AlgebraicClosure k)) (σ ^ n) (τ ^ n)
    (degreeAction k G a n) (geometricPoints k Q) (RingPoint k Y (AlgebraicClosure k))
    (σQ ^ n) (τY ^ n) (degreeAction k Q b n) f p hf hp hs ht (fun g x => hb _ g x) htorsor
  exact ⟨e, fun z => (he z).2⟩

/-- Factor through a surjective group homomorphism killing only elements
on which the given character is trivial. -/
private theorem factor {P R : Type u} [Group P] [Group R] {A : Type*} [Group A]
    (f : P →* R) (hf : Function.Surjective f) (χ : P →* A) (hk : f.ker ≤ χ.ker) :
    ∃ ψ : R →* A, ∀ g, ψ (f g) = χ g := by
  refine ⟨f.liftOfSurjective hf ⟨χ, hk⟩, ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply f _ _ ⟨χ, hk⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- First descend to the quotient group, then use Lang on its neutral
component. The character is transported to the cohomology coefficients. -/
private theorem descend (ℓ : ℕ) [Fact ℓ.Prime] (q : G.toGrp ⟶ Q.toGrp)
    (hf : Function.Surjective (geometricHom k G Q q))
    {K : Type v} [Field K] (eK : PadicAlgCl ℓ ≃+* K)
    (χ : geometricPoints k G →* Kˣ)
    (hχ : ∀ g, χ (geometricFrobeniusOnPoints k G.toGrp g) = χ g)
    (hk : (geometricHom k G Q q).ker ≤ χ.ker) :
    let d := componentProjection k Q
    let σQ := geometricFrobeniusOnPoints k Q.toGrp
    ∃ ξ : componentGroup k Q →* (PadicAlgCl ℓ)ˣ,
      (∀ y, ξ (d (σQ y)) = ξ (d y)) ∧
      ∀ g, eK (ξ (d (geometricHom k G Q q g)) : PadicAlgCl ℓ) = (χ g : K) := by
  intro d σQ
  obtain ⟨ψ, hψ⟩ := factor _ hf χ hk
  have hinv (y) : ψ (σQ y) = ψ y := by
    obtain ⟨g, rfl⟩ := hf y
    exact (congrArg ψ (projectFrobenius q g).symm).trans
      ((hψ _).trans ((hχ g).trans (hψ g).symm))
  have hd : d.ker ≤ ψ.ker := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := (neutralPoint k Q).2.2.2.1 x hx
    change ψ (y * (σQ y)⁻¹) = 1
    rw [map_mul, map_inv, hinv, mul_inv_cancel]
  obtain ⟨ρ, hρ⟩ := factor d (QuotientGroup.mk'_surjective _) ψ hd
  refine ⟨(Units.map eK.symm.toMonoidHom).comp ρ, fun y => ?_, fun g => ?_⟩
  · exact congrArg (Units.map eK.symm.toMonoidHom)
      ((hρ _).trans ((hinv y).trans (hρ _).symm))
  · change eK (eK.symm (ρ (d (geometricHom k G Q q g)) : K)) = _
    rw [eK.apply_symm_apply, hρ, hψ]

/-- Transport a weighted count along both an equivalence and a field map. -/
private theorem transport {C D : Type u} [Category.{u} C] [Category.{u} D]
    {A : Type} [Field A] {K : Type v} [Field K] (f : A ≃+* K)
    (e : C ≌ D) (hc : IsFinite C) (hd : IsFinite D) (a : Weight C K) (b : Weight D A)
    (h : ∀ x, f (b.val (e.functor.obj x)) = a.val x) :
    weightedCard hc a = f (weightedCard hd b) := by
  have hw : (b.map f.toRingHom).pullback e.functor = a := by
    cases a
    unfold Weight.pullback
    congr 1
    exact funext h
  change _ = f.toRingHom (weightedCard hd b)
  rw [presentation.{u, u, 0, 0, v}.2 D hd A K f.toRingHom b, ← hw]
  exact weightedCard_pullback e hd _

end DegreeLattice

/-- Passage from the trace formula for a finite-type scheme action to
that for a represented lattice quotient, uniformly in the extension degree. -/
theorem degreeLattice : DegreeLatticeStatement.{u, v} := by
  intro ℓ _ k _ _ _ _ _ _ G Q _ _ _ _ L q hq X Y _ _ _ _ a π ha hπ
  let := geometricAction k G a
  obtain ⟨b, hb, -⟩ := latticeAction.{u, 0} k G Q L q hq X Y a π ha hπ
  let := geometricAction k Q b
  obtain ⟨-, -, hf, hk, ⟨i, -⟩, -⟩ := latticeGroup k G L Q q hq
  choose e he using DegreeLattice.compareTwists L q hf hk a b π ha hπ hb
  obtain ⟨hQ, htrace⟩ := degreeScheme ℓ k Q Y b
  refine ⟨b, fun n hn => (hQ n hn).of_equivalence (e n), hb, ?_⟩
  intro K _ eK χ hχ hL
  obtain ⟨ξ, hξ, hcomp⟩ := DegreeLattice.descend ℓ q hf eK χ hχ (by rw [hk]; exact hL)
  obtain ⟨F, hF, hpow⟩ := htrace ξ hξ
  refine ⟨ξ, hξ, hcomp, F, hF, fun n hn => ?_⟩
  rw [← hpow n hn]
  unfold degreeMass
  dsimp only
  rw [map_mul, map_natCast, DegreeLattice.fixedCard i n hn]
  refine congrArg (_ * ·) (DegreeLattice.transport eK (e n) _ _ _ _ ?_)
  intro z
  change eK (ξ (componentProjection k Q ((e n).functor.obj z).back.twist) : PadicAlgCl ℓ) =
    (χ z.back.twist : K)
  rw [he n z, hcomp]

end Langlands.Ngo.Counting
