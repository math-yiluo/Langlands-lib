import Langlands.Ngo.Counting.DegreeNeutral
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.Lie.BaseChange

/-! # Lang surjectivity and neutral points in every degree -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open AlgebraicGeometry.ProEtale.CondensedRing

universe u

namespace DegreeNeutral

variable (k : Type u) [Field k] (E : Type u) [Field E] [Algebra k E]

/-- The chosen isomorphism of closures restricts to the prescribed embedding. -/
private lemma extendEmbedding (j : E →ₐ[k] AlgebraicClosure k) :
    ∃ e : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k,
      e.toAlgHom.comp ((Algebra.ofId E (AlgebraicClosure E)).restrictScalars k) = j := by
  let : Algebra E (AlgebraicClosure k) := j.toAlgebra
  have : IsScalarTower k E (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : IsAlgClosure E (AlgebraicClosure k) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let e := IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure k)
  exact ⟨e.restrictScalars k, AlgHom.ext fun x => e.commutes x⟩

variable [Finite k] [Finite E]

/-- On coefficients the two inverse Frobenius maps agree after transport. -/
private lemma intertwine (n : ℕ) (hn : Module.finrank k E = n)
    (e : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k) :
    e.toAlgHom.comp
        ((FiniteField.geometricFrobenius E (AlgebraicClosure E)).toAlgHom.restrictScalars k) =
      ((FiniteField.geometricFrobenius k (AlgebraicClosure k)) ^ n).toAlgHom.comp e.toAlgHom := by
  have hc : Nat.card E = Nat.card k ^ n := by rw [Module.natCard_eq_pow_finrank (K := k), hn]
  apply AlgHom.ext
  intro x
  change e (FiniteField.geometricFrobenius E (AlgebraicClosure E) x) =
    (FiniteField.geometricFrobenius k (AlgebraicClosure k) ^ n) (e x)
  conv_rhs =>
    rw [← FiniteField.geometricFrobenius_pow_card E (AlgebraicClosure E) x,
      map_pow, hc, map_pow, geometricFrobenius_pow_apply_pow_card_pow]

private lemma frobenius_pow (G : GroupScheme (Spec (.of k))) (n : ℕ)
    (x : Lie.AffinePoints G (AlgebraicClosure k)) :
    (geometricFrobeniusOnPoints k G ^ n) x =
      Lie.affineMap G ((FiniteField.geometricFrobenius k (AlgebraicClosure k)) ^ n).toAlgHom x := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (Lie.affineMap_id G x).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, ih]
    exact (conjugate_mul k _ G _ _ x).symm

variable (H : GroupScheme (Spec (.of k)))

local notation "H_E" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k E)) H

/-- Change the base of the group and then identify the coefficient fields. -/
private noncomputable def comparePoints (e : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k) :
    Lie.AffinePoints H_E (AlgebraicClosure E) ≃* Lie.AffinePoints H (AlgebraicClosure k) :=
  (Lie.affineBaseChangeEquiv k E H (AlgebraicClosure E)).trans
    { toFun := Lie.affineMap H e.toAlgHom
      invFun := Lie.affineMap H e.symm.toAlgHom
      left_inv := fun x => by rw [← Lie.affineMap_comp, AlgEquiv.symm_comp, Lie.affineMap_id]
      right_inv := fun x => by rw [← Lie.affineMap_comp, AlgEquiv.comp_symm, Lie.affineMap_id]
      map_mul' := map_mul _ }

private lemma compare_frobenius (n : ℕ) (hn : Module.finrank k E = n)
    (e : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k)
    (x : Lie.AffinePoints H_E (AlgebraicClosure E)) :
    comparePoints k E H e (geometricFrobeniusOnPoints E H_E x) =
      (geometricFrobeniusOnPoints k H ^ n) (comparePoints k E H e x) := by
  rw [frobenius_pow]
  change Lie.affineMap H e.toAlgHom (Lie.affineBaseChangeEquiv k E H (AlgebraicClosure E)
    (Lie.affineMap H_E (FiniteField.geometricFrobenius E (AlgebraicClosure E)).toAlgHom x)) = _
  rw [Lie.affineBaseChangeEquiv_naturality, ← Lie.affineMap_comp, intertwine k E n hn e,
    Lie.affineMap_comp]
  rfl

omit [Finite k] [Finite E] in
private lemma compare_extend (j : E →ₐ[k] AlgebraicClosure k)
    (e : AlgebraicClosure E ≃ₐ[k] AlgebraicClosure k)
    (he : e.toAlgHom.comp ((Algebra.ofId E (AlgebraicClosure E)).restrictScalars k) = j)
    (x : Lie.AffinePoints H_E E) :
    comparePoints k E H e (extend E (AlgebraicClosure E) H_E x) =
      Lie.affineMap H j (Lie.affineBaseChangeEquiv k E H E x) := by
  change Lie.affineMap H e.toAlgHom (Lie.affineBaseChangeEquiv k E H (AlgebraicClosure E)
    (Lie.affineMap H_E (Algebra.ofId E (AlgebraicClosure E)) x)) = _
  rw [Lie.affineBaseChangeEquiv_naturality, ← Lie.affineMap_comp, he]

/-- Transport Lang surjectivity and unique descent along an equivariant
injection whose image is the kernel of the component projection. -/
private lemma transfer {A P B R : Type*} [Group A] [Group P] [Group B] [Finite R]
    (i : A →* P) (c : P →* B) (s : MulAut A) (σ : MulAut P) (f : R → A)
    (hi : Function.Injective i) (hc : ∀ x, c x = 1 ↔ ∃ a, i a = x)
    (he : ∀ a, σ (i a) = i (s a))
    (hl : Function.Surjective fun a => a * (s a)⁻¹)
    (hf : ∀ y, s (f y) = f y) (hd : ∀ a, s a = a → ∃! y, f y = a) :
    (∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = x) ∧
    Finite (FixedKernel c σ) ∧
    ∃ e : R ≃ FixedKernel c σ, ∀ y, (e y).val = i (f y) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := (hc x).mp hx
    obtain ⟨b, hb⟩ := hl a
    refine ⟨i b, (hc _).mpr ⟨b, rfl⟩, ?_⟩
    rw [he, ← map_inv, ← map_mul]
    exact congrArg i hb
  · let g : R → FixedKernel c σ := fun y =>
      ⟨i (f y), (hc _).mpr ⟨_, rfl⟩, (he _).trans (congrArg i (hf y))⟩
    have hg : Function.Bijective g := by
      constructor
      · intro y z h
        exact (hd _ (hf z)).unique (hi (congrArg Subtype.val h)) rfl
      · rintro ⟨x, hx, hσ⟩
        obtain ⟨a, rfl⟩ := (hc _).mp hx
        obtain ⟨y, hy, -⟩ := hd a (hi ((he a).symm.trans hσ))
        exact ⟨y, Subtype.ext (congrArg i hy)⟩
    let e := Equiv.ofBijective g hg
    exact ⟨Finite.of_equiv R e, e, fun _ => rfl⟩

/-- Lang and descent on a connected commutative group over the extension field,
transported to a given kernel. -/
private lemma transferGroup (J : CommGroupScheme (Spec (.of E)))
    [LocallyOfFiniteType J.X.hom] [QuasiCompact J.X.hom] [ConnectedSpace J.X.left]
    {P B : Type*} [Group P] [Group B]
    (i : geometricPoints E J →* P) (c : P →* B) (σ : MulAut P)
    (hi : Function.Injective i) (hc : ∀ x, c x = 1 ↔ ∃ a, i a = x)
    (he : ∀ a, σ (i a) = i (geometricFrobeniusOnPoints E J.toGrp a)) :
    (∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = x) ∧
    Finite (FixedKernel c σ) ∧
    ∃ e : Lie.AffinePoints J.toGrp E ≃ FixedKernel c σ,
      ∀ y, (e y).val = i (extend E (AlgebraicClosure E) J.toGrp y) := by
  have hJ := finiteFieldPoint E J.X
  have : Finite (Lie.AffinePoints J.toGrp E) := hJ.2.2.1
  exact transfer i c (geometricFrobeniusOnPoints E J.toGrp) σ
    (extend E (AlgebraicClosure E) J.toGrp) hi hc he (commutativeLang E J)
    (conjugate_extend E (AlgebraicClosure E) J.toGrp (FiniteField.geometricFrobenius E _))
    (fun a => (hJ.1 a).mp)

private lemma overExtension (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (n : ℕ) (hn : Module.finrank k E = n)
    (j : E →ₐ[k] AlgebraicClosure k) :
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let c := componentProjection k G
    let H := finiteTypeIdentityComponent G.toGrp
    (∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * ((σ ^ n) h)⁻¹ = x) ∧
    Finite (FixedKernel c (σ ^ n)) ∧
    ∃ e : Lie.AffinePoints H E ≃ FixedKernel c (σ ^ n),
      ∀ y, (e y).val = neutralInclusion k G (Lie.affineMap H j y) := by
  let H := finiteTypeIdentityComponent G.toGrp
  let b := algebraBaseMap k E
  have : QuasiCompact H.X.hom := (neutralPoint k G).1
  have : Mono (finiteTypeIdentityComponentι G.toGrp).hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj H.X := isCommMonObj_of_mono (finiteTypeIdentityComponentι G.toGrp)
  let J := (CommGroupScheme.baseChange b).obj { toGrp := H }
  have : LocallyOfFiniteType J.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd H.X.hom b))
  have : QuasiCompact J.X.hom :=
    inferInstanceAs (QuasiCompact (Limits.pullback.snd H.X.hom b))
  have : ConnectedSpace J.X.left :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      (GeometricallyConnected.geometrically_connectedSpace (f := H.X.hom))) E b
  obtain ⟨e, he⟩ := extendEmbedding k E j
  let t := comparePoints k E H e
  let u := neutralInclusion k G
  let i : geometricPoints E J →* geometricPoints k G := u.comp t.toMonoidHom
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  have hu : Function.Injective u := fun _ _ h =>
    (cancel_mono (finiteTypeIdentityComponentι G.toGrp).hom.hom).mp h
  have hi : Function.Injective i := hu.comp t.injective
  have hc : ∀ x, c x = 1 ↔ ∃ a, i a = x := by
    intro x
    rw [show c x = 1 ↔ ∃ a, u a = x from QuotientGroup.eq_one_iff (N := u.range) x]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨t.symm a, congrArg u (t.apply_symm_apply a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨t a, rfl⟩
  have hs : ∀ a, (σ ^ n) (i a) = i (geometricFrobeniusOnPoints E J.toGrp a) := by
    intro a
    change (geometricFrobeniusOnPoints k G.toGrp ^ n) (u (t a)) =
      u (comparePoints k E H e (geometricFrobeniusOnPoints E _ a))
    refine Eq.trans ?_ (congrArg u (compare_frobenius k E H n hn e a).symm)
    rw [frobenius_pow, frobenius_pow]
    exact DFunLike.congr_fun (affinePointsTarget_naturality H (finiteTypeIdentityComponentι G.toGrp)
      (CommAlgCat.ofHom ((FiniteField.geometricFrobenius k (AlgebraicClosure k)) ^ n).toAlgHom)) (t a)
  obtain ⟨hl, hfin, d, hd⟩ := transferGroup E J i c (σ ^ n) hi hc hs
  let r := Lie.affineBaseChangeEquiv k E H E
  refine ⟨hl, hfin, r.symm.toEquiv.trans d, fun y => ?_⟩
  change (d (r.symm y)).val = u (Lie.affineMap H j y)
  refine (hd (r.symm y)).trans (congrArg u ?_)
  exact (compare_extend k E H j e he (r.symm y)).trans
    (congrArg (Lie.affineMap H j) (r.apply_symm_apply y))

end DegreeNeutral

/-- In each positive degree the Lang map is onto the neutral kernel. The points
of this kernel fixed by that power of geometric Frobenius form a finite set
in bijection with the neutral points over any extension of that degree. -/
theorem degreeNeutral : DegreeNeutralStatement.{u} := by
  intro k _ _ G _ n hn
  let E := FiniteField.galoisExtension k n
  have : Finite E := Module.finite_of_finite k
  have h := DegreeNeutral.overExtension k E G n (FiniteField.finrank_galoisExtension k n hn.ne')
    (FiniteField.galoisExtension.liftAlgebraicClosure k n)
  exact ⟨h.1, h.2.1, fun L _ _ _ hL j => (DegreeNeutral.overExtension k L G n hL j).2.2⟩

end Langlands.Ngo.Counting
