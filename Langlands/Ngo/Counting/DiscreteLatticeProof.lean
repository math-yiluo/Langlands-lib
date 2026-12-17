import Langlands.Ngo.Counting.DiscreteLattice
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.CategoryTheory.GroupObjectDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Realizing discrete subgroups over a finite field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory
open Langlands.CategoryTheory.GroupObjectDescent

universe u

namespace DiscreteRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [Field k]

private abbrev test :=
  Over.mk (Spec.algebraMap k (AlgebraicClosure k))

/-- A locally finite type field point over a finite field has finite, separable coefficients. -/
private theorem field_data [Finite k] {E : Type u} [Field E]
    (r : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType r] :
    Finite E ∧ Etale r := by
  have hr : IsFinite r := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨φ, rfl⟩ : ∃ φ : CommRingCat.of k ⟶ CommRingCat.of E, Spec.map φ = r :=
    ⟨_, Spec.map_preimage _⟩
  let : Algebra k E := φ.hom.toAlgebra
  have : Module.Finite k E := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp hr)
  have : Algebra.FormallyEtale k E := Algebra.FormallyEtale.of_isSeparable _ _
  refine ⟨Module.finite_of_finite k, ?_⟩
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.etale_algebraMap.mpr (show Algebra.Etale k E from ⟨inferInstance, inferInstance⟩)

variable {k}

private theorem closed_point {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    (p : test k ⟶ X) : IsClosed {p.left (IsLocalRing.closedPoint (AlgebraicClosure k))} := by
  have : IsIntegralHom (p.left ≫ X.hom) := by
    rw [Over.w]
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have := IsIntegralHom.of_comp p.left X.hom
  rw [← Set.image_singleton]
  exact p.left.isClosedMap _ (IsLocalRing.isClosed_singleton_closedPoint _)

/-- The pullback of a monomorphism from an étale scheme, tested against
another étale scheme, is an open immersion onto the locus of factorization. -/
private theorem factor {X D T : Over (Spec (CommRingCat.of k))}
    [Etale D.hom] [Etale T.hom] (i : D ⟶ X) [Mono i] (f : T ⟶ X)
    (h : ∀ x : test k ⟶ T, ∃ y : test k ⟶ D, y ≫ i = x ≫ f) :
    ∃ g : T ⟶ D, g ≫ i = f := by
  let a := pullback.fst f.left i.left
  let b := pullback.snd f.left i.left
  have ha : a ≫ f.left = b ≫ i.left := pullback.condition
  have : Mono a := inferInstanceAs (Mono (pullback.fst f.left i.left))
  have : LocallyOfFiniteType (i.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType i.left := locallyOfFiniteType_of_comp i.left X.hom
  have : LocallyOfFiniteType a := inferInstanceAs (LocallyOfFiniteType (pullback.fst f.left i.left))
  have : FormallyUnramified (a ≫ T.hom) :=
    MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have : Etale (a ≫ T.hom) := Etale.of_formallyUnramified_of_flat _
  have : Etale a := Etale.of_comp a T.hom
  have hopen : IsOpenImmersion a := IsOpenImmersion.of_flat_of_mono _
  have hsur : Surjective a := by
    constructor
    intro t
    obtain ⟨x, hx, ht⟩ := Scheme.exists_fac_of_etale_of_isSepClosed T.hom
      (Spec.algebraMap k (AlgebraicClosure k)) t (Subsingleton.elim _ _)
    obtain ⟨y, hy⟩ := h (Over.homMk x hx)
    have eq : x ≫ f.left = y.left ≫ i.left := congrArg CommaMorphism.left hy.symm
    refine ⟨pullback.lift x y.left eq default, ?_⟩
    rw [← Scheme.Hom.comp_apply, show pullback.lift x y.left eq ≫ a = x from pullback.lift_fst ..]
    exact ht
  have : IsIso a := (isIso_iff_isOpenImmersion_and_surjective a).mpr ⟨hopen, hsur⟩
  have hfac : (inv a ≫ b) ≫ i.left = f.left := by rw [Category.assoc, ← ha, IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk (inv a ≫ b) ?_, Over.OverMorphism.ext hfac⟩
  rw [← Over.w i, ← Category.assoc, hfac, Over.w]

private abbrev support {X : Over (Spec (CommRingCat.of k))} (p : test k ⟶ X) :=
  p.left (IsLocalRing.closedPoint (AlgebraicClosure k))

private theorem factor_point {X : Over (Spec (CommRingCat.of k))}
    (p : test k ⟶ X) (x : X.left) (hx : support p = x) :
    ∃ e : X.left.residueField x ⟶ CommRingCat.of (AlgebraicClosure k),
      Spec.map e ≫ X.left.fromSpecResidueField x = p.left := by
  subst x
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ p.left⟩

variable [Finite k]

/-- Two embeddings over the ground field differ by a power of geometric Frobenius. -/
private theorem conjugate_embeddings {E : Type u} [Field E] [Finite E]
    (r : CommRingCat.of k ⟶ CommRingCat.of E)
    (a b : CommRingCat.of E ⟶ CommRingCat.of (AlgebraicClosure k)) (h : r ≫ a = r ≫ b) :
    ∃ n : ℕ, a ≫ CommRingCat.ofHom
      (FiniteField.geometricFrobenius k (AlgebraicClosure k) ^ n).toAlgHom.toRingHom = b := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hn⟩ := FiniteField.exists_apply_eq_pow_card_pow_of_comp_eq r.hom
    («ι» := b.hom) (ι' := a.hom) (congrArg CommRingCat.Hom.hom h.symm)
  let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have hpow (x : AlgebraicClosure k) (m : ℕ) : (σ ^ m) (x ^ (Fintype.card k ^ m)) = x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ σ, AlgEquiv.mul_apply, pow_succ, pow_mul]
      rw [(FiniteField.geometricFrobenius_eq_iff k (AlgebraicClosure k)).mpr
        (show (x ^ (Fintype.card k ^ m)) ^ Nat.card k = _ from by rw [Nat.card_eq_fintype_card])]
      exact ih
  refine ⟨n, ?_⟩
  ext x
  change (σ ^ n) (a.hom x) = b.hom x
  rw [hn, hpow]

variable {G : CommGroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.X.hom]

/-- The geometric points of a closed point form one Frobenius orbit. -/
private theorem orbit (p q : geometricPoints k G) (h : support q = support p) :
    ∃ n : ℕ, (FiniteField.geometricFrobenius k (AlgebraicClosure k) ^ n) • p = q := by
  have : IsSeparated G.X.hom := fieldSeparated k G.toGrp
  let x := support p
  have : IsClosedImmersion (G.X.left.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp (closed_point p)
  let f := G.X.left.fromSpecResidueField x ≫ G.X.hom
  have : Finite (G.X.left.residueField x) := (field_data k f).1
  obtain ⟨a, ha⟩ := factor_point p x rfl
  obtain ⟨b, hb⟩ := factor_point q x h
  have hab : Spec.preimage f ≫ a = Spec.preimage f ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage]
    dsimp only [f]
    rw [← Category.assoc, ha, Over.w, ← Category.assoc, hb, Over.w]
  obtain ⟨n, hn⟩ := conjugate_embeddings (E := G.X.left.residueField x) (Spec.preimage f) a b hab
  refine ⟨n, Over.OverMorphism.ext ?_⟩
  change Spec.map (CommRingCat.ofHom
    (FiniteField.geometricFrobenius k (AlgebraicClosure k) ^ n).toAlgHom.toRingHom) ≫ p.left = q.left
  rw [← ha, ← Category.assoc, ← Spec.map_comp, hn, hb]

/-- The disjoint union of the chosen residue spectra is étale, and its
map into the ambient scheme is a monomorphism with precisely the chosen support. -/
private theorem realize_set {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom]
    (S : Set X.left) (hc : ∀ x ∈ S, IsClosed {x}) :
    ∃ (D : Over (Spec (CommRingCat.of k))) (i : D ⟶ X), Etale D.hom ∧ Mono i ∧
      ∀ p : test k ⟶ X, (∃ y : test k ⟶ D, y ≫ i = p) ↔ support p ∈ S := by
  let F : S → Scheme.{u} := fun x => Spec (X.left.residueField x.val)
  let c : ∀ x, F x ⟶ X.left := fun x => X.left.fromSpecResidueField x.val
  let d := Sigma.desc c
  have hd (x : S) (t : F x) : d (Sigma.ι F x t) = x.val := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact Scheme.fromSpecResidueField_apply _ _
  have surj (z : ↥(∐ F : Scheme.{u})) : ∃ (x : S) (t : F x), Sigma.ι F x t = z := by
    obtain ⟨⟨x, t⟩, h⟩ := (sigmaMk F).surjective z
    exact ⟨x, t, (sigmaMk_mk F x t).symm.trans h⟩
  have cl (x : S) : IsClosedImmersion (c x) :=
    isClosed_singleton_iff_isClosedImmersion.mp (hc x x.property)
  have : SurjectiveOnStalks d :=
    IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) (f := c) fun x => by
      have := cl x
      infer_instance
  have : Mono d := by
    apply SurjectiveOnStalks.mono_of_injective
    intro z w h
    obtain ⟨x, t, rfl⟩ := surj z
    obtain ⟨y, u, rfl⟩ := surj w
    rw [hd, hd] at h
    obtain rfl : x = y := Subtype.ext h
    exact congrArg (Sigma.ι F x) (Subsingleton.elim _ _)
  have het : Etale (d ≫ X.hom) := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover F)).mpr
    intro x
    change Etale (Sigma.ι F x ≫ Sigma.desc c ≫ X.hom)
    rw [Sigma.ι_comp_desc_assoc]
    have := cl x
    exact (field_data k (c x ≫ X.hom)).2
  let D := Over.mk (d ≫ X.hom)
  let i : D ⟶ X := Over.homMk d rfl
  have : Mono i.left := ‹Mono d›
  refine ⟨D, i, het, Over.mono_of_mono_left i, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    change d (support y) ∈ S
    obtain ⟨x, t, ht⟩ := surj (support y)
    rw [← ht, hd]
    exact x.property
  · intro hp
    let x : S := ⟨support p, hp⟩
    obtain ⟨e, he⟩ := factor_point p x.val rfl
    let g := Spec.map e ≫ Sigma.ι F x
    have hg : g ≫ d = p.left := by
      dsimp only [g, d]
      rw [Category.assoc, Sigma.ι_comp_desc]
      exact he
    refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
    change g ≫ d ≫ X.hom = (test k).hom
    rw [← Category.assoc, hg, Over.w]

/-- A Frobenius-stable subgroup is saturated over its set of scheme points. -/
private theorem realize_points (A : Subgroup (geometricPoints k G))
    (hA : A.map (geometricFrobeniusOnPoints k G.toGrp).toMonoidHom = A) :
    ∃ (D : Over (Spec (CommRingCat.of k))) (i : D ⟶ G.X), Etale D.hom ∧ Mono i ∧
      ∀ p : geometricPoints k G, (∃ y : test k ⟶ D, y ≫ i = p) ↔ p ∈ A := by
  have : IsSeparated G.X.hom := fieldSeparated k G.toGrp
  let S : Set G.X.left := {x | ∃ p ∈ A, support p = x}
  have hc : ∀ x ∈ S, IsClosed {x} := by
    rintro _ ⟨p, _, rfl⟩
    exact closed_point p
  obtain ⟨D, i, hd, hm, hi⟩ := realize_set (X := G.X) S hc
  refine ⟨D, i, hd, hm, fun q => (hi q).trans ⟨?_, fun hq => ⟨q, hq, rfl⟩⟩⟩
  rintro ⟨p, hp, heq⟩
  obtain ⟨n, rfl⟩ := orbit p q heq.symm
  clear heq
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact hA.le ⟨_, ih, rfl⟩

/-- Lift the three operations to the étale scheme realizing the subgroup. -/
private theorem realize (A : Subgroup (geometricPoints k G))
    (ht : IsMulTorsionFree A)
    (hs : A.map (geometricFrobeniusOnPoints k G.toGrp).toMonoidHom = A) :
    ∃ L : DiscreteSubgroup k G, L.points = A := by
  obtain ⟨D, i, hd, hi, him⟩ := realize_points A hs
  have mem (x : test k ⟶ D) : x ≫ i ∈ A := (him _).mp ⟨x, rfl⟩
  have : Etale (𝟙_ (Over (Spec (CommRingCat.of k)))).hom := by
    change Etale (𝟙 (Spec (CommRingCat.of k)))
    infer_instance
  have : Etale (D ⊗ D).hom := by
    change Etale (pullback.fst D.hom D.hom ≫ D.hom)
    infer_instance
  obtain ⟨e, he⟩ := factor i η[G.X] (fun x => (him _).mpr (by
    rw [MonObj.one_eq_one, MonObj.comp_one]
    exact A.one_mem))
  obtain ⟨m, hm⟩ := factor i ((i ⊗ₘ i) ≫ μ[G.X]) (fun x => (him _).mpr (by
    rw [MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd, MonObj.comp_mul,
      ← Category.assoc, ← Category.assoc]
    exact A.mul_mem (mem _) (mem _)))
  obtain ⟨w, hw⟩ := factor i (i ≫ ι[G.X]) (fun x => (him _).mpr (by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id, GrpObj.comp_inv]
    exact A.inv_mem (mem x)))
  let : GrpObj D := grpObjOfMono i e m w he hm hw
  have : IsMonHom i := isMonHom_grpObjOfMono i e m w he hm hw
  let H : GroupScheme (Spec (CommRingCat.of k)) := Grp.mk D
  let j : H ⟶ G.toGrp := Grp.homMk i
  let φ := affinePointsTarget H j (CommAlgCat.of k (AlgebraicClosure k))
  have hr : φ.range = A := by
    ext p
    exact him p
  have : IsMulTorsionFree φ.range := hr.symm ▸ ht
  have hinj : Function.Injective φ.rangeRestrict := by
    intro x y h
    apply (cancel_mono i).mp
    exact congrArg Subtype.val h
  exact ⟨⟨H, hd, j, hi, hinj.isMulTorsionFree φ.rangeRestrict⟩, hr⟩

omit [LocallyOfFiniteType G.X.hom] [Finite k] in
/-- Inclusion of geometric images gives a unique homomorphic factorization. -/
private theorem refine_subgroup (L' L : DiscreteSubgroup k G) (h : L'.points ≤ L.points) :
    ∃! i : L'.D ⟶ L.D, i ≫ L.incl = L'.incl := by
  have := L'.étale
  have := L.étale
  have := L.mono
  obtain ⟨g, hg⟩ := factor L.incl.hom.hom L'.incl.hom.hom
    (fun p => h (show p ≫ L'.incl.hom.hom ∈ L'.points from ⟨p, rfl⟩))
  let j : L'.D ⟶ L.D := Grp.homMk'' g
    (by
      apply (cancel_mono L.incl.hom.hom).mp
      rw [Category.assoc, hg, IsMonHom.one_hom, IsMonHom.one_hom])
    (by
      apply (cancel_mono L.incl.hom.hom).mp
      rw [Category.assoc, hg, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc, hg])
  refine ⟨j, Grp.hom_ext _ _ hg, fun j' hj' => Grp.hom_ext _ _ ?_⟩
  apply (cancel_mono L.incl.hom.hom).mp
  exact (Grp.hom_ext_iff.mp hj').trans hg.symm

end DiscreteRealization

/-- Realization of Frobenius-stable lattices and detection of inclusions on geometric points. -/
theorem discreteLattice : DiscreteLatticeStatement.{u} := by
  intro k _ _ G _
  exact ⟨fun A h => DiscreteRealization.realize A h.1 h.2.1,
    DiscreteRealization.refine_subgroup⟩

end Langlands.Ngo.Counting
