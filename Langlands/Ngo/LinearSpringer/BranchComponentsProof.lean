import Langlands.Ngo.LinearSpringer.BranchComponents
import Langlands.Ngo.LinearSpringer.UnitsGenericIso
import Langlands.Ngo.LinearSpringer.BranchGrassmannianProof
import Langlands.Ngo.LinearSpringer.SpectralOrderProof
import Langlands.Ngo.LinearSpringer.SpectralNormalizationProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.DomainConstancy
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof
import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.TorsorTwistProof
import Mathlib.Topology.Connected.TotallyDisconnected
import Langlands.GroupScheme.Loop.GenericComparison
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.AlgebraicGeometry.IndSchemeTopologyProof
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Geometric connected components of the linear local Picard group -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.FiniteFreeAlgebraUnits
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Ngo.LinearSpringer
namespace BranchComponents

variable {k : Type u} [Field k] {D : Type u} [CommRing D] [Algebra (PowerSeries k) D]
  {n : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) D)

private abbrev tensor (k : Type u) [Field k] (D : Type u) [CommRing D]
    [Algebra (PowerSeries k) D] (A : CommAlgCat.{u} k) := PowerSeries A ⊗[PowerSeries k] D

private def change {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    tensor k D A →ₐ[PowerSeries k] tensor k D B :=
  Algebra.TensorProduct.map (Loop.discMap (k := CommRingCat.of k) f) (AlgHom.id _ _)

private lemma change_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (x : tensor k D A) : change g (change f x) = change (f ≫ g) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r d =>
    simp only [change, Algebra.TensorProduct.map_tmul]
    change PowerSeries.map g.hom.toRingHom (PowerSeries.map f.hom.toRingHom r) ⊗ₜ[_] d = _
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
    rfl

include b in
private lemma norm_unit {A : CommAlgCat.{u} k} (x : tensor k D A) :
    IsUnit (Algebra.norm (PowerSeries A) x) ↔ IsUnit x := by
  let := Module.Free.of_basis (b.baseChange (PowerSeries A))
  let := Module.Finite.of_basis (b.baseChange (PowerSeries A))
  exact (LinearMap.isUnit_iff_isUnit_det _).symm.trans (Algebra.lmul_isUnit_iff (R := PowerSeries A))

include b in
private lemma norm_specialize {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : tensor k D A) :
    IsUnit (change f x) ↔ IsUnit (f.hom (PowerSeries.constantCoeff (Algebra.norm (PowerSeries A) x))) := by
  rw [← norm_unit b, change, norm_map b, PowerSeries.isUnit_iff_constantCoeff]
  change IsUnit (PowerSeries.constantCoeff (PowerSeries.map f.hom.toRingHom _)) ↔ _
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  rfl

private lemma change_id {A : CommAlgCat.{u} k} (x : tensor k D A) : change (𝟙 A) x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r d =>
    change PowerSeries.map (RingHom.id A) r ⊗ₜ[PowerSeries k] d = _
    rw [PowerSeries.map_id]
    rfl

private lemma interpolate (u : (tensor k D (CommAlgCat.of k k))ˣ) :
    ∃ x : tensor k D (CommAlgCat.of k (Polynomial k)),
      change (CommAlgCat.ofHom (Polynomial.aeval (0 : k))) x = 1 ∧
      change (CommAlgCat.ofHom (Polynomial.aeval (1 : k))) x = u.val := by
  let A := CommAlgCat.of k (Polynomial k)
  let i : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k (Polynomial k))
  let z : tensor k D A := PowerSeries.C (Polynomial.X : Polynomial k) ⊗ₜ[PowerSeries k] (1 : D)
  have hz (a : k) : change (CommAlgCat.ofHom (Polynomial.aeval a)) z =
      PowerSeries.C a ⊗ₜ[PowerSeries k] (1 : D) := by
    change PowerSeries.map (Polynomial.aeval a).toRingHom (PowerSeries.C Polynomial.X) ⊗ₜ[_] _ = _
    simp
    rfl
  have hi (a : k) : i ≫ CommAlgCat.ofHom (Polynomial.aeval a) = 𝟙 _ := by
    ext
  have h0 : change (CommAlgCat.ofHom (Polynomial.aeval (0 : k))) z = 0 := by
    refine (hz 0).trans ?_
    rw [map_zero, TensorProduct.zero_tmul]
    rfl
  have h1 : change (CommAlgCat.ofHom (Polynomial.aeval (1 : k))) z = 1 := by
    refine (hz 1).trans ?_
    rw [map_one]
    rfl
  refine ⟨1 + z * (change i u.val - 1), ?_, ?_⟩
  · rw [map_add, map_mul, h0, zero_mul, add_zero, map_one]
  · rw [map_add, map_mul, h1, one_mul, map_sub, change_comp, hi, change_id, map_one]
    abel

include b in
private lemma unit_family (u : (tensor k D (CommAlgCat.of k k))ˣ) :
    ∃ (A : CommAlgCat.{u} k), IsDomain A ∧ Algebra.FiniteType k A ∧
      ∃ (x : (tensor k D A)ˣ) (f g : A ⟶ CommAlgCat.of k k),
        change f x.val = 1 ∧ change g x.val = u.val := by
  obtain ⟨x, hx, hy⟩ := interpolate u
  let h : Polynomial k := PowerSeries.constantCoeff (Algebra.norm (PowerSeries (Polynomial k)) x)
  have h0 : IsUnit (Polynomial.aeval (0 : k) h) :=
    (norm_specialize b (CommAlgCat.ofHom (Polynomial.aeval (0 : k))) x).mp (hx.symm ▸ isUnit_one)
  have h1 : IsUnit (Polynomial.aeval (1 : k) h) :=
    (norm_specialize b (CommAlgCat.ofHom (Polynomial.aeval (1 : k))) x).mp (hy.symm ▸ u.isUnit)
  have hn : h ≠ 0 := fun e => h0.ne_zero (by rw [e, map_zero])
  let A := CommAlgCat.of k (Localization.Away h)
  let j : CommAlgCat.of k (Polynomial k) ⟶ A :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Polynomial k) (Localization.Away h))
  have hu := (norm_specialize b j x).mpr (IsLocalization.Away.algebraMap_isUnit h)
  let ev (a : k) (ha : IsUnit (Polynomial.aeval a h)) : A ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom h ha)
  have hev (a : k) (ha : IsUnit (Polynomial.aeval a h)) :
      j ≫ ev a ha = CommAlgCat.ofHom (Polynomial.aeval a) := by
    ext
    exact IsLocalization.Away.lift_eq h (g := (Polynomial.aeval a).toRingHom) ha _
  refine ⟨A, Localization.Away.isDomain hn, inferInstanceAs (Algebra.FiniteType k
    (Localization.Away h)), hu.unit, ev 0 h0, ev 1 h1, ?_, ?_⟩
  · rw [IsUnit.unit_spec, change_comp, hev, hx]
  · rw [IsUnit.unit_spec, change_comp, hev, hy]

private abbrev pos (A : CommAlgCat.{u} k) :=
  (Loop.positive (k := CommRingCat.of k) (groupScheme b)).obj A

private def equiv (A : CommAlgCat.{u} k) : pos b A ≃* (tensor k D A)ˣ :=
  algebraPointsEquiv b (PowerSeries A)

private lemma equiv_map {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : pos b A) :
    (equiv b B ((Loop.positive (k := CommRingCat.of k) (groupScheme b)).map f x)).val =
      change f (equiv b A x).val :=
  congrArg Units.val (algebraPointsEquiv_affineMap b (Loop.discMap (k := CommRingCat.of k) f) x)

private lemma positive_family (u : pos b (CommAlgCat.of k k)) :
    ∃ (A : CommAlgCat.{u} k), IsDomain A ∧ Algebra.FiniteType k A ∧
      ∃ (x : pos b A) (f g : A ⟶ CommAlgCat.of k k),
        (Loop.positive (k := CommRingCat.of k) (groupScheme b)).map f x = 1 ∧
        (Loop.positive (k := CommRingCat.of k) (groupScheme b)).map g x = u := by
  obtain ⟨A, hA, ht, x, f, g, hf, hg⟩ := unit_family b (equiv b _ u)
  refine ⟨A, hA, ht, (equiv b A).symm x, f, g, (equiv b _).injective (Units.ext ?_),
    (equiv b _).injective (Units.ext ?_)⟩
  · rw [equiv_map, MulEquiv.apply_symm_apply, map_one, hf, Units.val_one]
  · rw [equiv_map, MulEquiv.apply_symm_apply, hg]

variable [IsAlgClosed k]

private lemma rational {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    {U : Set ((algSpec (CommRingCat.of k)).obj (op A)).left} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f : A ⟶ CommAlgCat.of k k,
      ((algSpec (CommRingCat.of k)).map f.op).left (IsLocalRing.closedPoint k) ∈ U := by
  let K := CommRingCat.of k
  let S := (algSpec K).obj (op A)
  have h : LocallyOfFiniteType S.hom := by
    unfold S
    erw [algSpec_obj_hom, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : JacobsonSpace S.left := LocallyOfFiniteType.jacobsonSpace S.hom
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  let y : (algSpec K).obj (op (CommAlgCat.of k k)) ⟶ S :=
    Over.homMk (pointOfClosedPoint S.hom z hc) (by
      erw [pointOfClosedPoint_comp, algSpec_obj_hom]
      change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k))
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])
  refine ⟨((algSpec.fullyFaithful (R := K)).preimage y).unop, ?_⟩
  erw [(algSpec.fullyFaithful (R := K)).map_preimage y]
  change pointOfClosedPoint S.hom z hc _ ∈ U
  erw [pointOfClosedPoint_apply]
  exact hz

private lemma family_connected {F : CommAlgCat.{u} k ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of k) F)
    {A : CommAlgCat.{u} k} [IsDomain A] [Algebra.FiniteType k A] (x : F.obj A)
    (f g : A ⟶ CommAlgCat.of k k) :
    letI := P.geometricTopology
    F.map g x ∈ connectedComponent (F.map f x) := by
  let _ := P.geometricTopology
  let S := (algSpec (CommRingCat.of k)).obj (op A)
  let ev (a : A ⟶ CommAlgCat.of k k) : S.left :=
    ((algSpec (CommRingCat.of k)).map a.op).left (IsLocalRing.closedPoint k)
  have ho (U : Set (F.obj (CommAlgCat.of k k))) (hu : IsOpen U) :
      ∃ V : Set S.left, IsOpen V ∧ ∀ a : A ⟶ CommAlgCat.of k k, ev a ∈ V ↔ F.map a x ∈ U := by
    obtain ⟨n, y, rfl⟩ := P.exhaustive A x
    obtain ⟨V, hv, h⟩ := (IndSchemePresentation.geometricTopology_spec P).1 U |>.mp hu n
    refine ⟨y.left ⁻¹' V, hv.preimage y.left.continuous, fun a => ?_⟩
    rw [P.natural]
    exact Set.ext_iff.mp h ((algSpec (CommRingCat.of k)).map a.op ≫ y)
  have hirr : IsPreirreducible (Set.range (fun a : A ⟶ CommAlgCat.of k k => F.map a x)) := by
    rintro U V hu hv ⟨_, ⟨a, rfl⟩, ha⟩ ⟨_, ⟨c, rfl⟩, hc⟩
    obtain ⟨U', hu', hU⟩ := ho U hu
    obtain ⟨V', hv', hV⟩ := ho V hv
    have : IrreducibleSpace S.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum A))
    obtain ⟨e, he, he'⟩ := rational (hu'.inter hv')
      (nonempty_preirreducible_inter hu' hv' ⟨ev a, (hU a).mpr ha⟩ ⟨ev c, (hV c).mpr hc⟩)
    exact ⟨_, ⟨e, rfl⟩, (hU e).mp he, (hV e).mp he'⟩
  exact hirr.isPreconnected.subset_connectedComponent ⟨f, rfl⟩ ⟨g, rfl⟩

open Loop

variable {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

private abbrev loops (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    (A : CommAlgCat.{u} k) := (loop (k := CommRingCat.of k) J).obj A

private def push (φ : J ⟶ H) {A : CommAlgCat.{u} k} (x : loops J A) : loops H A :=
  x ≫ φ.hom.hom

omit [IsAlgClosed k] in
private lemma push_map (φ : J ⟶ H) {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : loops J A) :
    push φ ((loop (k := CommRingCat.of k) J).map f x) =
      (loop (k := CommRingCat.of k) H).map f (push φ x) :=
  Category.assoc (puncturedSpecMap (k := CommRingCat.of k) f) x φ.hom.hom

omit [IsAlgClosed k] in
private lemma loop_family (φ : J ⟶ groupScheme b)
    (hφ : IsIso ((baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).map φ))
    (x y : loops J (CommAlgCat.of k k))
    (hxy : (push φ x)⁻¹ * push φ y ∈
      integral (k := CommRingCat.of k) (groupScheme b) (CommAlgCat.of k k)) :
    ∃ (A : CommAlgCat.{u} k), IsDomain A ∧ Algebra.FiniteType k A ∧
      ∃ (z : loops J A) (f g : A ⟶ CommAlgCat.of k k),
        (loop (k := CommRingCat.of k) J).map f z = x ∧
        (loop (k := CommRingCat.of k) J).map g z = y := by
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨A, hA, ht, w, f, g, hf, hg⟩ := positive_family b u
  let K := CommRingCat.of k
  let i : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  let L := loop (k := K) (groupScheme b)
  let I := inclusion (k := K) (groupScheme b)
  let t := L.map i (push φ x) * I.app A w
  obtain ⟨z, hz⟩ := (bijective_loops φ hφ A).surjective t
  change loops J A at z
  change push φ z = t at hz
  have he (a : A ⟶ CommAlgCat.of k k) :
      push φ ((loop (k := K) J).map a z) = push φ x *
        I.app (CommAlgCat.of k k) ((positive (k := K) (groupScheme b)).map a w) := by
    have hi : i ≫ a = 𝟙 _ := by ext
    have h : L.map a (L.map i (push φ x)) = push φ x := by
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, hi, L.map_id]
      rfl
    erw [push_map φ a z, hz]
    change L.map a (L.map i _ * I.app A w) = _
    rw [map_mul, h]
    exact congrArg (push φ x * ·) (ConcreteCategory.congr_hom (I.naturality a) w).symm
  have inj : Function.Injective (push (A := CommAlgCat.of k k) φ) :=
    (bijective_loops φ hφ _).injective
  refine ⟨A, hA, ht, z, f, g, inj ?_, inj ?_⟩
  · rw [he, hf, map_one, mul_one]
  · rw [he, hg]
    exact (eq_inv_mul_iff_mul_eq.mp hu)

variable [Smooth J.X.hom] [IsAffineHom J.X.hom]

private lemma representative (x : Loop.Grassmannian (k := CommRingCat.of k) J (CommAlgCat.of k k)) :
    ∃ g : loops J (CommAlgCat.of k k), x = Quotient.mk _ (ofLoop (k := CommRingCat.of k) J g) := by
  obtain ⟨c, rfl⟩ := (fieldCosetComparison (k := CommRingCat.of k) J k (.inl inferInstance)).surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨g, rfl⟩

private lemma connected_fiber [Smooth (groupScheme b).X.hom] (φ : J ⟶ groupScheme b)
    (hφ : IsIso ((baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).map φ))
    (p : grassmannian (k := CommRingCat.of k) J ⟶ grassmannian (k := CommRingCat.of k) (groupScheme b))
    (hp : IsLoopMap φ p) (P : IndSchemePresentation (k := CommRingCat.of k) (grassmannian J))
    (x y : Loop.Grassmannian (k := CommRingCat.of k) J (CommAlgCat.of k k))
    (h : p.app (CommAlgCat.of k k) x = p.app (CommAlgCat.of k k) y) :
    letI : TopologicalSpace (Loop.Grassmannian (k := CommRingCat.of k) J (CommAlgCat.of k k)) :=
      P.geometricTopology
    y ∈ connectedComponent x := by
  obtain ⟨x, rfl⟩ := representative x
  obtain ⟨y, rfl⟩ := representative y
  rw [hp _ x, hp _ y] at h
  have hxy := (ofLoop_rel_iff (k := CommRingCat.of k) (groupScheme b) (push φ x) (push φ y)).mp
    (Quotient.exact h)
  obtain ⟨A, hA, ht, z, f, g, hf, hg⟩ := loop_family b φ hφ x y hxy
  have hc := family_connected P (Quotient.mk _ (ofLoop (k := CommRingCat.of k) J z)) f g
  have he (a : A ⟶ CommAlgCat.of k k) :
      (grassmannian (k := CommRingCat.of k) J).map a
        (Quotient.mk _ (ofLoop (k := CommRingCat.of k) J z)) =
      Quotient.mk _ (ofLoop (k := CommRingCat.of k) J ((loop (k := CommRingCat.of k) J).map a z)) :=
    Quotient.sound (ofLoop_map_rel (k := CommRingCat.of k) J a z)
  rw [he, he, hg, hf] at hc
  exact hc

private lemma equivalence {X : Type*} {Y : Type*} {Z : Type*} (f : X → Y) (g : X → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ q : Y ≃ Z, ∀ x, q (f x) = g x := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have e (x : X) : g (s (f x)) = g x := (h _ _).mp (hs _)
  refine ⟨Equiv.ofBijective (g ∘ s) ⟨?_, ?_⟩, e⟩
  · intro x y he
    exact (hs x).symm.trans (((h _ _).mpr he).trans (hs y))
  · intro z
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨f x, e x⟩

variable {T : Type u} [CommRing T] [Algebra (PowerSeries k) T] [Algebra (LaurentSeries k) T]

private def generic (e : LaurentSeries k ⊗[PowerSeries k] D ≃ₐ[LaurentSeries k] T) :
    loops (groupScheme b) (CommAlgCat.of k k) ≃* Tˣ :=
  (algebraPointsEquiv b (LaurentSeries k)).trans (Units.mapEquiv e.toMulEquiv)

private def integralEquiv : pos b (CommAlgCat.of k k) ≃* Dˣ :=
  (algebraPointsEquiv b (PowerSeries k)).trans
    (Units.mapEquiv (Algebra.TensorProduct.lid (PowerSeries k) D).toMulEquiv)

omit [IsAlgClosed k] in
private lemma integral_image (e : LaurentSeries k ⊗[PowerSeries k] D ≃ₐ[LaurentSeries k] T)
    (i : D →ₐ[PowerSeries k] T) (he : ∀ a, e (1 ⊗ₜ[PowerSeries k] a) = i a)
    (x : pos b (CommAlgCat.of k k)) :
    generic b e ((inclusion (k := CommRingCat.of k) (groupScheme b)).app _ x) =
      Units.map i.toMonoidHom (integralEquiv b x) := by
  let a : PowerSeries k →ₐ[PowerSeries k] LaurentSeries k := Algebra.ofId _ _
  have hm (z : PowerSeries k ⊗[PowerSeries k] D) :
      e (Algebra.TensorProduct.map a (AlgHom.id _ D) z) =
      i (Algebra.TensorProduct.lid _ D z) := by
    obtain ⟨d, rfl⟩ := (Algebra.TensorProduct.lid (PowerSeries k) D).symm.surjective z
    rw [AlgEquiv.apply_symm_apply]
    change e (Algebra.TensorProduct.map a (AlgHom.id _ D) (1 ⊗ₜ[PowerSeries k] d)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, he]
    rfl
  apply Units.ext
  change e (algebraPointsEquiv b (LaurentSeries k)
    (Lie.affineMap (groupScheme b) a x)).val =
    i (Algebra.TensorProduct.lid (PowerSeries k) D (algebraPointsEquiv b (PowerSeries k) x).val)
  erw [algebraPointsEquiv_affineMap b a x]
  exact hm _

omit [IsAlgClosed k] in
private lemma integral_iff (e : LaurentSeries k ⊗[PowerSeries k] D ≃ₐ[LaurentSeries k] T)
    (i : D →ₐ[PowerSeries k] T) (he : ∀ a, e (1 ⊗ₜ[PowerSeries k] a) = i a)
    (x : loops (groupScheme b) (CommAlgCat.of k k)) :
    generic b e x ∈ (Units.map i.toMonoidHom).range ↔
      x ∈ integral (k := CommRingCat.of k) (groupScheme b) (CommAlgCat.of k k) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, rfl⟩ := (integralEquiv b).surjective d
    exact ⟨y, (generic b e).injective ((integral_image b e i he y).trans hd)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨integralEquiv b y, (integral_image b e i he y).symm⟩

private lemma classes (e : LaurentSeries k ⊗[PowerSeries k] D ≃ₐ[LaurentSeries k] T)
    (i : D →ₐ[PowerSeries k] T) (he : ∀ a, e (1 ⊗ₜ[PowerSeries k] a) = i a) :
    ∃ q : (Tˣ ⧸ (Units.map i.toMonoidHom).range) ≃
      Loop.Grassmannian (k := CommRingCat.of k) (groupScheme b) (CommAlgCat.of k k),
      ∀ x : loops (groupScheme b) (CommAlgCat.of k k),
        q (QuotientGroup.mk (generic b e x)) = Quotient.mk _ (ofLoop (k := CommRingCat.of k)
          (groupScheme b) x) := by
  refine equivalence (fun x => QuotientGroup.mk (generic b e x))
    (fun x => Quotient.mk _ (ofLoop (k := CommRingCat.of k) (groupScheme b) x))
    (QuotientGroup.mk_surjective.comp (generic b e).surjective) ?_ ?_
  · intro y
    obtain ⟨x, hx⟩ := representative y
    exact ⟨x, hx.symm⟩
  · intro x y
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, integral_iff b e i he,
      ← ofLoop_rel_iff, Quotient.eq]
    rfl

omit [IsAlgClosed k] in
private lemma normalized_generic (P : Polynomial (PowerSeries k)) (hP : P.Monic)
    (hd : 0 < P.natDegree) (hs : (genericPolynomial P).Separable)
    (e : LaurentSeries k ⊗[PowerSeries k] B P ≃ₐ[LaurentSeries k] E P)
    (he : ∀ a, e (1 ⊗ₜ[PowerSeries k] a) = orderMap P a) :
    ∃ f : LaurentSeries k ⊗[PowerSeries k] normalization P ≃ₐ[LaurentSeries k] E P,
      (∀ a, f (1 ⊗ₜ[PowerSeries k] a) = (normalization P).val a) ∧
      ∀ x, f (Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
        (orderToNormalization P hP) x) = e x := by
  let f : LaurentSeries k ⊗[PowerSeries k] normalization P →ₐ[LaurentSeries k] E P :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (normalization P).val (fun _ _ => Commute.all _ _)
  let j := Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
    (orderToNormalization P hP)
  have h (x : LaurentSeries k ⊗[PowerSeries k] B P) : f (j x) = e x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      have h : a ⊗ₜ[PowerSeries k] b = a • ((1 : LaurentSeries k) ⊗ₜ[PowerSeries k] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, map_smul, map_smul, he]
      simp [f, j, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, orderToNormalization]
      rfl
  have hj : Function.Bijective j :=
    laurent_map_orderToNormalization_bijective spectralOrder spectralNormalization P hP hd hs
  have hf : Function.Bijective f := by
    rw [← Function.Bijective.of_comp_iff f hj, show f ∘ j = e from funext h]
    exact e.bijective
  refine ⟨AlgEquiv.ofBijective f hf, ?_, h⟩
  intro a
  change f (1 ⊗ₜ[PowerSeries k] a) = _
  simp [f, Algebra.TensorProduct.lift_tmul]

omit [IsAlgClosed k] in
private lemma generic_map (P : Polynomial (PowerSeries k)) (hP : P.Monic) {m : ℕ}
    (c : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
    (d : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P))
    (e : LaurentSeries k ⊗[PowerSeries k] B P ≃ₐ[LaurentSeries k] E P)
    (f : LaurentSeries k ⊗[PowerSeries k] normalization P ≃ₐ[LaurentSeries k] E P)
    (h : ∀ x, f (Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
        (orderToNormalization P hP) x) = e x)
    (x : loops (groupScheme c) (CommAlgCat.of k k)) :
    generic d f (push (FiniteFreeAlgebraUnits.map c d (orderToNormalization P hP)) x) =
      generic c e x := by
  apply Units.ext
  change f (algebraPointsEquiv d (LaurentSeries k)
    (x ≫ (FiniteFreeAlgebraUnits.map c d (orderToNormalization P hP)).hom.hom)).val =
    e (algebraPointsEquiv c (LaurentSeries k) x).val
  erw [algebraPointsEquiv_map c d (orderToNormalization P hP) (S := LaurentSeries k) x]
  exact h _

open IndSchemePresentation

private lemma discrete (P : Polynomial (PowerSeries k)) (hP : P.Monic)
    (hd : 0 < P.natDegree) (hs : (genericPolynomial P).Separable)
    (d : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (normalization P))
    (Y : IndSchemePresentation (k := CommRingCat.of k)
      (grassmannian (k := CommRingCat.of k) (groupScheme d))) (hY : Y.FiniteType) :
    letI := Y.geometricTopology
    DiscreteTopology ((grassmannian (k := CommRingCat.of k) (groupScheme d)).obj
      (CommAlgCat.of k k)) := by
  have hc := constantOnDomains_of_fields Y (fun L _ _ _ =>
    ((branchGrassmannian P hP hd hs).2 d L (fromGround (CommAlgCat.of k L))).2)
  exact ((geometricTopology_spec Y).2 hY (hc.finite_stagePoints Y hY)).1

omit [IsAlgClosed k] in
private lemma components {F G : CommAlgCat.{u} k ⥤ Type v}
    (X : IndSchemePresentation (k := CommRingCat.of k) F)
    (Y : IndSchemePresentation (k := CommRingCat.of k) G) (p : F ⟶ G)
    (hd : letI := Y.geometricTopology
          DiscreteTopology (G.obj (CommAlgCat.of k k)))
    (hs : Function.Surjective (p.app (CommAlgCat.of k k)))
    (hc : letI := X.geometricTopology
          ∀ x y, p.app (CommAlgCat.of k k) x = p.app (CommAlgCat.of k k) y →
            y ∈ connectedComponent x) :
    letI := X.geometricTopology
    ∃ v : ConnectedComponents (F.obj (CommAlgCat.of k k)) ≃ G.obj (CommAlgCat.of k k),
      ∀ x, v (ConnectedComponents.mk x) = p.app (CommAlgCat.of k k) x := by
  let _ := X.geometricTopology
  let _ := Y.geometricTopology
  have : DiscreteTopology (G.obj (CommAlgCat.of k k)) := hd
  have ht := (geometricContinuity X).1 Y p
  refine equivalence ConnectedComponents.mk (p.app (CommAlgCat.of k k))
    ConnectedComponents.surjective_coe hs ?_
  exact fun x y => ConnectedComponents.coe_eq_coe.trans
    ⟨ht.image_eq_of_connectedComponent_eq x y, fun h => connectedComponent_eq (hc x y h)⟩

end BranchComponents
open BranchComponents Loop

set_option maxHeartbeats 1000000 in
/-- The geometric component projection for the linear local Picard functor. -/
theorem branchComponents : BranchComponentsStatement.{u} := by
  intro k _ _ P hP hd hs n m b d
  let K := CommRingCat.of k
  let A := CommAlgCat.of k k
  let J := groupScheme b
  let H := groupScheme d
  let φ := FiniteFreeAlgebraUnits.map b d (orderToNormalization P hP)
  let F := grassmannian (k := K) J
  let G := grassmannian (k := K) H
  let p : F ⟶ G := mapGroupOfTwists (k := K) FppfTorsor.twistedTorsorStatement φ
  have hp : IsLoopMap φ p := fun A g =>
    extendClass_ofLoop (k := K) FppfTorsor.twistedTorsorStatement φ g
  obtain ⟨_, _, _, _, ⟨e, he⟩, _⟩ := spectralOrder P hP hd hs
  obtain ⟨f, hf, hfe⟩ := normalized_generic P hP hd hs e he
  obtain ⟨q, hq⟩ := classes b e (orderMap P) he
  obtain ⟨r, hr⟩ := classes d f (normalization P).val hf
  have hmap (a : F ⟶ G) (ha : IsLoopMap φ a) (x : (E P)ˣ) :
      a.app A (q (QuotientGroup.mk x)) = r (QuotientGroup.mk x) := by
    obtain ⟨g, rfl⟩ := (generic b e).surjective x
    rw [hq, ha _ g, ← generic_map P hP b d e f hfe g, hr]
    rfl
  refine ⟨⟨p, hp⟩, e, q, r, he, hq, hmap, ?_⟩
  intro X Y hY
  have hφ := isIso_baseChange_unitsMap spectralOrder spectralNormalization P hP hd hs b d
  have hd' := discrete P hP hd hs d Y hY
  have hsur := hp.surjective hφ fieldCosetComparison k
  obtain ⟨v, hv⟩ := components X Y p hd' hsur (connected_fiber d φ hφ p hp X)
  refine ⟨hd', v.trans r.symm, fun x => ?_⟩
  exact r.symm_apply_eq.mpr ((hv _).trans (hmap p hp x))

end Langlands.Ngo.LinearSpringer
