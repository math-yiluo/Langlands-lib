import Langlands.Ngo.Counting.Localization
import Langlands.Ngo.Counting.CompactTranslationProof
import Langlands.Ngo.Counting.DegreeGeometricProof
import Langlands.Ngo.Counting.EquivariantInductionProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.SmoothReductionProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import WeilConjectures.LinearAlgebra.TraceLongExactSequenceFinsum

/-! # The geometric twist formula from equivariant localization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u v

namespace LocalizationProof

/-! ## Linear algebra -/

section Respects

variable {K : Type*} [Field K] {A B C : ℤ → ModuleCat.{v} K}
  {f : ∀ n, A n →ₗ[K] B n} {g : ∀ n, B n →ₗ[K] C n}
  {δ : ∀ n m : ℤ, n + 1 = m → C n →ₗ[K] A m}

theorem respects_one :
    RespectsLocalization f g δ (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n m h => ?_⟩ <;>
    simp only [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]

theorem respects_mul {a a' : ∀ n, Module.End K (A n)} {b b' : ∀ n, Module.End K (B n)}
    {c c' : ∀ n, Module.End K (C n)}
    (h : RespectsLocalization f g δ a b c) (h' : RespectsLocalization f g δ a' b' c') :
    RespectsLocalization f g δ (fun n => a n * a' n) (fun n => b n * b' n)
      (fun n => c n * c' n) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  refine ⟨fun n => ?_, fun n => ?_, fun n m e => ?_⟩ <;> dsimp only
  · rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, h₁',
      ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc]
  · rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, h₂',
      ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]
  · rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, h₃',
      ← LinearMap.comp_assoc, h₃, LinearMap.comp_assoc]

theorem respects_pow {a : ∀ n, Module.End K (A n)} {b : ∀ n, Module.End K (B n)}
    {c : ∀ n, Module.End K (C n)} (h : RespectsLocalization f g δ a b c) (m : ℕ) :
    RespectsLocalization f g δ (fun n => a n ^ m) (fun n => b n ^ m) (fun n => c n ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using respects_one
  | succ m ih => simpa only [pow_succ] using respects_mul ih h

end Respects

/-- An endomorphism compatible with an exact pair of maps, and trivial on both
outer terms, satisfies `(T - 1)² = 0`. -/
theorem sub_one_mul_sub_one_eq_zero {K M N P : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    {f : M →ₗ[K] N} {g : N →ₗ[K] P} (hfg : Function.Exact f g)
    {S : Module.End K M} {T : Module.End K N} {R : Module.End K P}
    (hf : T ∘ₗ f = f ∘ₗ S) (hg : R ∘ₗ g = g ∘ₗ T) (hS : S = 1) (hR : R = 1) :
    (T - 1) * (T - 1) = 0 := by
  ext x
  have hx : g ((T - 1) x) = 0 := by
    have e := LinearMap.congr_fun hg x
    simp only [hR, LinearMap.comp_apply, Module.End.one_apply] at e
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← e, sub_self]
  obtain ⟨y, hy⟩ := (hfg ((T - 1) x)).mp hx
  have e := LinearMap.congr_fun hf y
  simp only [hS, LinearMap.comp_apply, Module.End.one_apply] at e
  simp only [Module.End.mul_apply, ← hy, LinearMap.sub_apply, Module.End.one_apply, e,
    sub_self, LinearMap.zero_apply]

/-- A unipotent endomorphism of finite order over a field of characteristic
zero is the identity. -/
theorem eq_one_of_sub_one_sq {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] {T : Module.End K M} (hT : (T - 1) * (T - 1) = 0) {m : ℕ} (hm : 0 < m)
    (hTm : T ^ m = 1) : T = 1 := by
  set N := T - 1 with hN
  have hT' : T = 1 + N := by rw [hN, add_sub_cancel]
  have key : ∀ j : ℕ, T ^ j = 1 + (j : Module.End K M) * N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, hT', mul_add, mul_one, add_mul, one_mul, mul_assoc, hT, mul_zero,
        add_zero, Nat.cast_succ, add_mul, one_mul, add_assoc]
  have h0 : (m : K) • N = 0 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have := (key m).symm.trans hTm
    rwa [add_eq_left] at this
  have hN0 : N = 0 := (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  rw [hT', hN0, add_zero]

/-! ## Translations -/

/-- Relative translations commute with the base change of an equivariant map. -/
theorem relativeTranslation_equivariant {S T : Scheme.{u}} {G : GroupScheme S} {X Y : Over S}
    (a : SchemeAction G X) (b : SchemeAction G Y) (j : Y ⟶ X)
    (hj : ∀ (W : Over S) (g : W ⟶ G.X) (x : W ⟶ Y), b.act g x ≫ j = a.act g (x ≫ j))
    (f : T ⟶ S) (p : Over.mk f ⟶ G.X) :
    b.relativeTranslation f p ≫ (Over.pullback f).map j =
      (Over.pullback f).map j ≫ a.relativeTranslation f p := by
  apply ((Over.mapPullbackAdj f).homEquiv _ X).symm.injective
  have h1 := b.relativeTranslation_apply f p (𝟙 _)
  rw [Category.id_comp] at h1
  have h2 := (Over.mapPullbackAdj f).homEquiv_naturality_right_symm
    (𝟙 ((Over.pullback f).obj Y)) j
  rw [Category.id_comp] at h2
  rw [Adjunction.homEquiv_naturality_right_symm, h1, hj, a.relativeTranslation_apply, h2]

variable {k : Type u} [Field k]

/-- Geometric translations commute with the base change of an equivariant map. -/
theorem geometricTranslation_equivariant (G : CommGroupScheme (Spec (.of k)))
    {X Y : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (b : SchemeAction G.toGrp Y)
    (j : Y ⟶ X)
    (hj : ∀ (W : Over (Spec (.of k))) (g : W ⟶ G.X) (x : W ⟶ Y),
      b.act g x ≫ j = a.act g (x ≫ j))
    (p : geometricPoints k G) :
    (geometricTranslation k G b p).hom ≫ (geometricBaseChange k (AlgebraicClosure k)).map j =
      (geometricBaseChange k (AlgebraicClosure k)).map j ≫ (geometricTranslation k G a p).hom :=
  relativeTranslation_equivariant a b j hj _ p

/-- Translation by a point of a subgroup is translation by its image. -/
theorem geometricTranslation_restrict {H G : CommGroupScheme (Spec (.of k))}
    (j : H.toGrp ⟶ G.toGrp) {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    (p : geometricPoints k H) :
    geometricTranslation k H (a.restrict j) p = geometricTranslation k G a (p ≫ j.hom.hom) := by
  apply Iso.ext
  change (a.restrict j).relativeTranslation _ p = a.relativeTranslation _ (p ≫ j.hom.hom)
  rw [SchemeAction.relativeTranslation, SchemeAction.relativeTranslation,
    SchemeAction.restrict_act, Category.assoc]

/-- Fixed points of a twist for a restricted action. -/
def twistRestrict [Finite k] {H G : CommGroupScheme (Spec (.of k))}
    (j : H.toGrp ⟶ G.toGrp) {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    (p : geometricPoints k H) (n : ℕ) :
    DegreeFixedTwist k H (a.restrict j) p n ≃ DegreeFixedTwist k G a (p ≫ j.hom.hom) n :=
  Equiv.subtypeEquivRight fun m => by
    exact Iff.of_eq (congrArg (· = m) (SchemeAction.restrict_act a j p _))

section Frobenius

variable [Finite k]

/-- The model Frobenius of the test scheme cancels the geometric action on points. -/
theorem frobenius_point (G : CommGroupScheme (Spec (.of k))) (p : geometricPoints k G) :
    overFrobenius _ ≫ geometricFrobeniusOnPoints k G.toGrp p = p := by
  rw [← comp_overFrobenius]
  apply Over.OverMorphism.ext
  let σ := geometricFrobeniusField k
  change (σ.hom ≫ p.left) ≫ (overFrobenius G.X).left = p.left
  have hσ : σ.inv = Spec.map (powCardPowRingHom k (AlgebraicClosure k) 1) := by
    simpa only [Nat.zero_add, Iso.pow_one] using geometricFrobeniusField_pow_inv (k := k) 0
  have h := isFrobenius_overFrobenius_left G.X (σ.hom ≫ p.left)
    (powCardPowRingHom k (AlgebraicClosure k) 1) (fun y => by rw [powCardPowRingHom_apply, pow_one])
  rw [h, ← hσ]
  exact σ.inv_hom_id_assoc (show Spec (.of (AlgebraicClosure k)) ⟶ G.X.left from p.left)

/-- On the adjoint test over the ground field, the Frobenius acts by
precomposition. It cancels the twist of the translation parameter. -/
theorem frobenius_translation {G : GroupScheme (Spec (.of k))} {X : Over (Spec (.of k))}
    (a : SchemeAction G X) {B : Scheme.{u}} (f : B ⟶ Spec (.of k))
    (p q : Over.mk f ⟶ G.X) (hp : overFrobenius _ ≫ q = p) :
    (Over.pullback f).map (overFrobenius X) ≫ a.relativeTranslation f p =
      a.relativeTranslation f q ≫ (Over.pullback f).map (overFrobenius X) := by
  let Y := (Over.pullback f).obj X
  apply ((Over.mapPullbackAdj f).homEquiv Y X).symm.injective
  have h := a.relativeTranslation_apply f q (𝟙 Y)
  rw [Category.id_comp] at h
  rw [a.relativeTranslation_apply, Adjunction.homEquiv_naturality_right_symm, h,
    comp_overFrobenius, a.naturality, ← Category.assoc, ← comp_overFrobenius, Category.assoc, hp]
  have e := (Over.mapPullbackAdj f).homEquiv_naturality_right_symm (𝟙 Y) (overFrobenius X)
  rw [Category.id_comp, comp_overFrobenius] at e
  rw [e]

/-- The model Frobenius conjugates translation by a point into translation by
its Frobenius image. -/
theorem geometricTranslation_frobenius (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (p : geometricPoints k G) :
    let Φ := baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X)
    Φ ≫ (geometricTranslation k G a p).hom =
      (geometricTranslation k G a (geometricFrobeniusOnPoints k G.toGrp p)).hom ≫ Φ := by
  dsimp only [baseChangeModelFrobenius]
  rw [Category.id_comp, AlgebraicGeometry.ProEtale.CondensedRing.frobeniusIterate_one]
  exact frobenius_translation a (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    p _ (frobenius_point G p)

end Frobenius

section Extension

variable {ℓ : ℕ} [Fact ℓ.Prime] [Finite k] (D : CompactExtension ℓ k)

/-- The Frobenius conjugates the translation pullback by a point into the
translation pullback by its Frobenius image. -/
theorem translation_frobenius (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G.toGrp X) (i : ℤ)
    (p : geometricPoints k G) :
    D.F X i * D.translation G a i p =
      D.translation G a i (geometricFrobeniusOnPoints k G.toGrp p) * D.F X i :=
  D.conjugate X _ _ (geometricTranslation_frobenius G a p) i

/-- Translation pullbacks form a representation of the geometric points. -/
def translationHom (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G.toGrp X) (i : ℤ) :
    geometricPoints k G →* Module.End (PadicAlgCl ℓ) (D.H X i) where
  toFun := D.translation G a i
  map_one' := by
    have e : geometricTranslation k G a 1 = Iso.refl _ := Iso.ext (a.relativeTranslation_one _)
    rw [CompactExtension.translation, e, D.pull_refl]
  map_mul' p q := by
    have e : geometricTranslation k G a (q * p) =
        geometricTranslation k G a p ≪≫ geometricTranslation k G a q :=
      Iso.ext (a.relativeTranslation_comp _ p q).symm
    rw [mul_comm p q, CompactExtension.translation, e, D.pull_trans]
    rfl

theorem translationHom_apply (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G.toGrp X) (i : ℤ)
    (p : geometricPoints k G) : translationHom D G a i p = D.translation G a i p := rfl

/-- Translation pullbacks for a restricted action are those of the image points. -/
theorem translation_restrict {H G : CommGroupScheme (Spec (.of k))} (j : H.toGrp ⟶ G.toGrp)
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (a : SchemeAction G.toGrp X) (i : ℤ) (p : geometricPoints k H) :
    D.translation H (a.restrict j) i p = D.translation G a i (p ≫ j.hom.hom) := by
  rw [CompactExtension.translation, CompactExtension.translation, geometricTranslation_restrict]

end Extension

section Intertwine

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (e : M ≃ₗ[K] N)

theorem intertwine_mul {g g' : Module.End K M} {c c' : Module.End K N}
    (h : ∀ x, e (g x) = c (e x)) (h' : ∀ x, e (g' x) = c' (e x)) (x : M) :
    e ((g * g') x) = (c * c') (e x) := by
  rw [Module.End.mul_apply, Module.End.mul_apply, h, h']

theorem intertwine_pow {g : Module.End K M} {c : Module.End K N}
    (h : ∀ x, e (g x) = c (e x)) (n : ℕ) (x : M) : e ((g ^ n) x) = (c ^ n) (e x) := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ n ih => rw [pow_succ, pow_succ]; exact intertwine_mul e ih h x

/-- Intertwined endomorphisms have equal traces. -/
theorem trace_eq_of_intertwine {g : Module.End K M} {c : Module.End K N}
    (h : ∀ x, e (g x) = c (e x)) : LinearMap.trace K N c = LinearMap.trace K M g := by
  have hc : c = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, h, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

end Intertwine

section Induction

variable {ℓ : ℕ} [Fact ℓ.Prime] [Finite k] (D : CompactExtension ℓ k)

/-- The property proved by equivariant induction: translations by points of the
identity component act trivially, and the twist formula holds. -/
def Good (H : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType H.X.hom]
    (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (b : SchemeAction H.toGrp X) : Prop :=
  (∀ i p, componentProjection k H p = 1 → D.translation H b i p = 1) ∧
  ∀ (p : geometricPoints k H) (n : ℕ), 0 < n →
    Finite (DegreeFixedTwist k H b p n) ∧
    (Nat.card (DegreeFixedTwist k H b p n) : PadicAlgCl ℓ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
        (D.translation H b i p⁻¹ * D.F X i ^ n)

/-- The induction step: localization for a separated open and its reduced
closed complement. -/
theorem good_step (hL : D.HasLocalization) (H : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType H.X.hom] (X U Z : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsReduced Z.left]
    (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion i.left]
    (a : SchemeAction H.toGrp X) (b : SchemeAction H.toGrp U) (c : SchemeAction H.toGrp Z)
    (hr : Set.range i.left = (Set.range j.left)ᶜ)
    (hj : ∀ (T : Over (Spec (.of k))) (g : T ⟶ H.X) (x : T ⟶ U),
      b.act g x ≫ j = a.act g (x ≫ j))
    (hi : ∀ (T : Over (Spec (.of k))) (g : T ⟶ H.X) (z : T ⟶ Z),
      c.act g z ≫ i = a.act g (z ≫ i))
    (hs : ∀ (p : geometricPoints k H) (n : ℕ),
      Nonempty (DegreeFixedTwist k H b p n ⊕ DegreeFixedTwist k H c p n ≃
        DegreeFixedTwist k H a p n))
    (hU : Good D H U b) (hZ : Good D H Z c) : Good D H X a := by
  obtain ⟨f, g, δ, ex1, ex2, ex3, hF, hT⟩ := hL X U Z j i hr
  have hTp (p : geometricPoints k H) : RespectsLocalization f g δ
      (fun n => D.translation H b n p) (fun n => D.translation H a n p)
      (fun n => D.translation H c n p) :=
    hT _ _ _ (geometricTranslation_equivariant H a b j hj p)
      (geometricTranslation_equivariant H a c i hi p)
  refine ⟨fun n p hp => ?_, fun p m hm => ?_⟩
  · have h2 := sub_one_mul_sub_one_eq_zero (ex1 n) ((hTp p).1 n) ((hTp p).2.1 n)
      (hU.1 n p hp) (hZ.1 n p hp)
    obtain ⟨r, hr0, hpr⟩ := isOfFinOrder_iff_pow_eq_one.mp ((neutralPoint k H).2.2.1 p hp)
    refine eq_one_of_sub_one_sq h2 hr0 ?_
    rw [← translationHom_apply D H a n p, ← map_pow, hpr, map_one]
  · obtain ⟨e⟩ := hs p m
    obtain ⟨hfU, hcU⟩ := hU.2 p m hm
    obtain ⟨hfZ, hcZ⟩ := hZ.2 p m hm
    refine ⟨Finite.of_equiv _ e, ?_⟩
    rw [← Nat.card_congr e, Nat.card_sum, Nat.cast_add, hcU, hcZ]
    have := D.finite U
    have := D.finite X
    have := D.finite Z
    obtain ⟨sU, hsU⟩ := D.bounded U
    obtain ⟨sX, hsX⟩ := D.bounded X
    obtain ⟨sZ, hsZ⟩ := D.bounded Z
    have hR := respects_mul (hTp p⁻¹) (respects_pow hF m)
    exact (LinearMap.finsum_negOnePow_smul_trace_eq_add_of_exact (fun n => D.H U n)
      (fun n => D.H X n) (fun n => D.H Z n) f g δ ex1 ex2 ex3 _ _ _ hR.1 hR.2.1 hR.2.2
      (sU ∪ sX ∪ sZ)
      (fun n hn => hsU n fun h => hn (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      (fun n hn => hsX n fun h => hn (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      (fun n hn => hsZ n fun h => hn (Finset.mem_union_right _ h))).symm


variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

/-- The base case: separated schemes, by comparison with lower shriek of the unit. -/
theorem good_of_separated (hA : D.AgreesOnSeparated) (H : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (b : SchemeAction H.toGrp X) : Good D H X b := by
  refine ⟨fun i p hp => ?_, fun p n hn => ?_⟩
  · obtain ⟨e, -, he⟩ := hA X i
    obtain ⟨-, ρ, hρ⟩ := compactTranslationAction ℓ k H X b i
    have h1 : compactTranslation ℓ k H b i p = 1 := by rw [← (hρ p).1, hp, map_one]
    ext x
    apply e.injective
    rw [CompactExtension.translation, he, Module.End.one_apply]
    exact LinearMap.congr_fun h1 (e x)
  · obtain ⟨hfin, hcard⟩ := degreeGeometric ℓ k H X b p n hn
    refine ⟨hfin, hcard.trans (finsum_congr fun i => ?_)⟩
    obtain ⟨e, hF, he⟩ := hA X i
    congr 1
    exact trace_eq_of_intertwine e (intertwine_mul e (c := compactTranslation ℓ k H b i p⁻¹)
      (fun x => he (geometricTranslation k H b p⁻¹) x) (intertwine_pow e hF n))

end Induction

end LocalizationProof

open LocalizationProof in
/-- Equivariant localization gives the representation of the component group
and the twist formula for every finite type scheme with an action. -/
theorem localization : LocalizationStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ D hA hL G _ _ X _ _ a c σ
  obtain ⟨H, j, hH, hsm, -, -, hqc, hbij, e, he⟩ := GaloisPoint.smoothReduction k G
  have := hH
  have : QuasiCompact H.X.hom := hqc inferInstance
  have := hsm
  have hgood : Good D H X (a.restrict j) :=
    equivariantInduction k H (fun X _ _ b => Good D H X b)
      (fun X _ _ _ b => good_of_separated D hA H X b)
      (by
        intro X U Z _ _ _ _ _ _ _ _ j i _ _ a b c hr hj hi hs hU hZ
        exact good_step D hL H X U Z j i a b c hr hj hi
          (fun p n => (hs p n).elim fun e _ => ⟨e⟩) hU hZ) X (a.restrict j)
  let f := affinePointsTarget H.toGrp j (CommAlgCat.of k (AlgebraicClosure k))
  have hf (p : geometricPoints k H) : f p = p ≫ j.hom.hom := rfl
  refine ⟨fun i => ?_, fun q n hn => ?_⟩
  · have hk : (neutralInclusion k G).range ≤ (translationHom D G a i).ker := by
      intro q hq
      have hcq : componentProjection k G q = 1 := (QuotientGroup.eq_one_iff q).mpr hq
      obtain ⟨p, rfl⟩ := hbij.2 q
      have hcp : componentProjection k H p = 1 := by
        rw [← map_eq_one_iff e e.injective, he]
        exact hcq
      rw [MonoidHom.mem_ker, translationHom_apply, hf, ← translation_restrict]
      exact hgood.1 i p hcp
    refine ⟨QuotientGroup.lift _ (translationHom D G a i) hk, fun q => ⟨rfl, ?_⟩⟩
    exact translation_frobenius D G a i q
  · obtain ⟨p, rfl⟩ := hbij.2 q
    obtain ⟨hfin, hcard⟩ := hgood.2 p n hn
    have eq := twistRestrict j a p n
    have hinv : p⁻¹ ≫ j.hom.hom = (p ≫ j.hom.hom)⁻¹ := map_inv f p
    rw [affinePointsTarget_apply]
    refine ⟨Finite.of_equiv _ eq, ?_⟩
    rw [← Nat.card_congr eq, hcard]
    refine finsum_congr fun i => ?_
    rw [translation_restrict, hinv]

end Langlands.Ngo.Counting
