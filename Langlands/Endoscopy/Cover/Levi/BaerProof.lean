import Langlands.Endoscopy.Cover.Levi.Baer
import Langlands.Endoscopy.Cover.Levi.BaerCoordinatesProof
import Mathlib.Topology.LocalAtTarget

/-! # The Baer sum of the covers of two summands -/

noncomputable section
open Topology AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v

namespace CoverDatum.BaerPartition

section Algebra

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  {A : CoverDatum F K T I} {B : CoverDatum F K T J} {D : CoverDatum F K T R}
  {e : (I ⊕ J) ≃ R}

/-- Properties common to the two inclusions. -/
private structure Piece (A : CoverDatum F K T I) (D : CoverDatum F K T R) (f : I → R) : Prop where
  inj : Function.Injective f
  act : ∀ σ i, D.act σ (f i) = f (A.act σ i)
  neg : ∀ i, D.neg (f i) = f (A.neg i)
  label : ∀ i, D.label (f i) = A.label i

private theorem left (h : A.IsPartition B D e) : Piece A D (fun i => e (.inl i)) :=
  ⟨e.injective.comp Sum.inl_injective, h.1, h.2.2.1, h.2.2.2.2.1⟩

private theorem right (h : A.IsPartition B D e) : Piece B D (fun j => e (.inr j)) :=
  ⟨e.injective.comp Sum.inr_injective, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

namespace Piece
variable {f : I → R} (hf : Piece A D f)
include hf

private theorem symm_iff (i : I) : D.Symmetric (f i) ↔ A.Symmetric i := by
  simp only [AdmissibleSet.Symmetric, hf.act, hf.neg, hf.inj.eq_iff]

private theorem eval (i : I) (t : Lie.AffinePoints T.toGrp F) : D.value (f i) t = A.value i t := by
  simp only [value, MonoidHom.coe_mk, OneHom.coe_mk, hf.label]

private theorem norm (i : I) (x : Kˣ) : D.normSign (f i) x = A.normSign i x := by
  have units : D.fieldUnits (f i) = A.fieldUnits i := by
    ext y
    change (∀ σ, D.act σ (f i) = f i → σ (y : K) = y) ↔ _
    simp only [hf.act, hf.inj.eq_iff]
    rfl
  have hn : D.IsNorm (f i) x ↔ A.IsNorm i x := by
    simp only [IsNorm, units, hf.act, hf.neg, hf.inj.eq_iff]
  simp only [normSign, hf.symm_iff, hn]

private theorem class_eq (i j : I) :
    Quotient.mk D.signedRel (f i) = Quotient.mk D.signedRel (f j) ↔
    Quotient.mk A.signedRel i = Quotient.mk A.signedRel j := by
  simp only [Quotient.eq, AdmissibleSet.signedRel, hf.act, hf.neg, hf.inj.eq_iff]

private theorem on_classes (o p : A.Orbit)
    (h : Quotient.mk D.signedRel (f o.out) = Quotient.mk D.signedRel (f p.out)) : o = p :=
  o.out_eq.symm.trans (((hf.class_eq _ _).mp h).trans p.out_eq)

private theorem image (i : I) : Quotient.mk D.signedRel (f (Quotient.mk A.signedRel i).out) =
    Quotient.mk D.signedRel (f i) :=
  (hf.class_eq _ _).mpr (Quotient.out_eq _)

end Piece

private theorem orbit_bijective (h : A.IsPartition B D e) :
    Function.Bijective (Sum.elim (fun o : A.Orbit => Quotient.mk D.signedRel (e (.inl o.out)))
      (fun o : B.Orbit => Quotient.mk D.signedRel (e (.inr o.out)))) := by
  have disj (i : I) (j : J) : Quotient.mk D.signedRel (e (.inl i)) ≠
      Quotient.mk D.signedRel (e (.inr j)) := by
    simp [Quotient.eq, AdmissibleSet.signedRel, h.1, h.2.2.2.1]
  constructor
  · rintro (o | o) (p | p) heq
    · exact congrArg Sum.inl ((left h).on_classes o p heq)
    · exact (disj _ _ heq).elim
    · exact (disj _ _ heq.symm).elim
    · exact congrArg Sum.inr ((right h).on_classes o p heq)
  · intro o
    obtain ⟨i | j, hi⟩ := e.surjective o.out
    · exact ⟨.inl (Quotient.mk A.signedRel i), ((left h).image i).trans
        ((congrArg (Quotient.mk D.signedRel) hi).trans o.out_eq)⟩
    · exact ⟨.inr (Quotient.mk B.signedRel j), ((right h).image j).trans
        ((congrArg (Quotient.mk D.signedRel) hi).trans o.out_eq)⟩

private theorem orbit_univ (D : CoverDatum F K T R) [Fintype D.Orbit] :
    D.orbitFinset = Finset.univ := by
  ext
  simp [orbitFinset]

private theorem split_product (h : A.IsPartition B D e) (g : R → ℂˣ) (hg : D.ConstantOnOrbits g) :
    (∏ o ∈ D.orbitFinset, g o.out) = (∏ i ∈ A.orbitFinset, g (e (.inl i.out))) *
      ∏ j ∈ B.orbitFinset, g (e (.inr j.out)) := by
  let := Fintype.ofFinite A.Orbit
  let := Fintype.ofFinite B.Orbit
  let := Fintype.ofFinite D.Orbit
  rw [orbit_univ D, orbit_univ A, orbit_univ B]
  let w := Equiv.ofBijective _ (orbit_bijective h)
  have he (a : R) : g (Quotient.mk D.signedRel a).out = g a :=
    hg _ _ (Quotient.exact (Quotient.out_eq _))
  rw [← Fintype.prod_equiv w (fun o => g (w o).out) (fun o => g o.out) (fun _ => rfl),
    Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => he (e (.inl i.out)))
    (Finset.prod_congr rfl fun j _ => he (e (.inr j.out)))

private theorem products (h : A.IsPartition B D e) (p : A.FullTuple) (q : B.FullTuple)
    (z : D.FullTuple) (hz : A.Joined B D e p q z)
    (hc : D.ConstantOnOrbits (fun a => D.normSign a (z.2.val.2 a)) ∧
      ∀ χ, D.IsCharacterFamily χ → D.ConstantOnOrbits (fun a => χ a (z.2.val.2 a))) :
    D.orbitProduct D.normSign (D.sampleLift z.2) =
      A.orbitProduct A.normSign (A.sampleLift p.2) * B.orbitProduct B.normSign (B.sampleLift q.2) ∧
    ∀ χ, D.IsCharacterFamily χ → D.orbitProduct χ (D.sampleLift z.2) =
      A.orbitProduct (fun i => χ (e (.inl i))) (A.sampleLift p.2) *
      B.orbitProduct (fun j => χ (e (.inr j))) (B.sampleLift q.2) := by
  constructor
  · refine (split_product h _ hc.1).trans ?_
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun j _ => ?_)
    · rw [hz.2.2.2.1]
      exact (left h).norm _ _
    · rw [hz.2.2.2.2]
      exact (right h).norm _ _
  · intro χ hχ
    refine (split_product h _ (hc.2 χ hχ)).trans ?_
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => congrArg (χ _) (hz.2.2.2.1 i.out))
      (Finset.prod_congr rfl fun j _ => congrArg (χ _) (hz.2.2.2.2 j.out))

omit [Finite I] [Finite J] [Finite R] in
private theorem all_indices (e : (I ⊕ J) ≃ R) (P : R → Prop) :
    (∀ a, P a) ↔ (∀ i, P (e (.inl i))) ∧ ∀ j, P (e (.inr j)) := by
  rw [← e.forall_congr_right]
  exact Sum.forall

private theorem full_iff (h : A.IsPartition B D e) (t : Lie.AffinePoints T.toGrp F) (x : R → Kˣ) :
    (t, x) ∈ D.fullLifts ↔ (t, fun i => x (e (.inl i))) ∈ A.fullLifts ∧
      (t, fun j => x (e (.inr j))) ∈ B.fullLifts := by
  change ((∀ σ : K ≃ₐ[F] K, ∀ a, x (D.act σ a) = Units.map (σ : K →* K) (x a)) ∧
    (∀ a, D.Symmetric a → x a / x (D.neg a) = D.value a t) ∧
    (∀ a, ¬ D.Symmetric a → x a = D.value a t)) ↔ _
  simp only [all_indices e, h.1, h.2.1, h.2.2.1, h.2.2.2.1, (left h).symm_iff,
    (right h).symm_iff, (left h).eval, (right h).eval]
  constructor
  · rintro ⟨g, ⟨s, s'⟩, a, a'⟩
    exact ⟨⟨fun σ => (g σ).1, s, a⟩, fun σ => (g σ).2, s', a'⟩
  · rintro ⟨⟨g, s, a⟩, g', s', a'⟩
    exact ⟨fun σ => ⟨g σ, g' σ⟩, ⟨s, s'⟩, a, a'⟩

private abbrev Reps (A : CoverDatum F K T I) (B : CoverDatum F K T J) :=
  Pullback (A.projection.comp A.present) (B.projection.comp B.present)

private def pairs (A : CoverDatum F K T I) (B : CoverDatum F K T J) : Reps A B →* A.Pairs B :=
  pullbackMap _ _ _ _ A.present B.present (.id _) (fun _ => rfl) (fun _ => rfl)

private def combine (e : (I ⊕ J) ≃ R) (x : I → Kˣ) (y : J → Kˣ) (a : R) : Kˣ :=
  Sum.elim x y (e.symm a)

omit [Finite I] [Finite J] [Finite R] in
private theorem combine_left (e : (I ⊕ J) ≃ R) (x : I → Kˣ) (y : J → Kˣ) (i : I) :
    combine e x y (e (.inl i)) = x i := by simp [combine]

omit [Finite I] [Finite J] [Finite R] in
private theorem combine_right (e : (I ⊕ J) ≃ R) (x : I → Kˣ) (y : J → Kˣ) (j : J) :
    combine e x y (e (.inr j)) = y j := by simp [combine]

private def glue (h : A.IsPartition B D e) (w : Reps A B) : D.FullTuple :=
  (w.val.1.1 * w.val.2.1,
    ⟨(w.val.1.2.val.1, combine e w.val.1.2.val.2 w.val.2.2.val.2), by
      have hw : w.val.1.2.val.1 = w.val.2.2.val.1 := w.property
      rw [full_iff h]
      simp only [combine_left, combine_right]
      exact ⟨w.val.1.2.property, hw.symm ▸ w.val.2.2.property⟩⟩)

private theorem joined (h : A.IsPartition B D e) (w : Reps A B) :
    A.Joined B D e w.val.1 w.val.2 (glue h w) :=
  ⟨rfl, rfl, w.property, combine_left _ _ _, combine_right _ _ _⟩

private theorem joined_unique (p : A.FullTuple) (q : B.FullTuple) {z z' : D.FullTuple}
    (h : A.Joined B D e p q z) (h' : A.Joined B D e p q z') : z = z' := by
  refine Prod.ext (h.1.trans h'.1.symm) (Subtype.ext (Prod.ext (h.2.1.trans h'.2.1.symm) ?_))
  funext a
  obtain ⟨i | j, rfl⟩ := e.surjective a
  · exact (h.2.2.2.1 i).trans (h'.2.2.2.1 i).symm
  · exact (h.2.2.2.2 j).trans (h'.2.2.2.2 j).symm

private def assemble (h : A.IsPartition B D e) : Reps A B →* D.FullTuple where
  toFun := glue h
  map_one' := by
    apply joined_unique (e := e) _ _ (joined h 1)
    exact ⟨(one_mul _).symm, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  map_mul' x y := by
    apply joined_unique (e := e) _ _ (joined h (x * y))
    refine ⟨mul_mul_mul_comm _ _ _ _, rfl, ?_, fun i => ?_, fun j => ?_⟩
    · exact congrArg₂ (· * ·) (joined h x).2.2.1 (joined h y).2.2.1
    · exact congrArg₂ (· * ·) ((joined h x).2.2.2.1 i) ((joined h y).2.2.2.1 i)
    · exact congrArg₂ (· * ·) ((joined h x).2.2.2.2 j) ((joined h y).2.2.2.2 j)

/-- Restrict coordinates, assigning the whole sign to the first summand. -/
private def separate (h : A.IsPartition B D e) (z : D.FullTuple) : Reps A B :=
  ⟨((z.1, ⟨_, ((full_iff h _ _).mp z.2.property).1⟩),
    (1, ⟨_, ((full_iff h _ _).mp z.2.property).2⟩)), rfl⟩

private theorem assemble_separate (h : A.IsPartition B D e) (z : D.FullTuple) :
    assemble h (separate h z) = z :=
  joined_unique _ _ (joined h _) ⟨(mul_one _).symm, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

variable [TopologicalSpace F] [TopologicalSpace K]

private theorem pairs_quotient (ha : IsOpenQuotientMap A.present) (hb : IsOpenQuotientMap B.present) :
    IsOpenQuotientMap (pairs A B) :=
  (ha.prodMap hb).restrictPreimage (pullbackSubgroup A.projection B.projection :
    Set (A.DoubleCover × B.DoubleCover))

private theorem continuous_assemble (h : A.IsPartition B D e) : Continuous (assemble h) := by
  have ca : Continuous (fun w : Reps A B => w.val.1) := continuous_fst.comp continuous_subtype_val
  have cb : Continuous (fun w : Reps A B => w.val.2) := continuous_snd.comp continuous_subtype_val
  have ha := continuous_subtype_val.comp ca.snd
  have hb := continuous_subtype_val.comp cb.snd
  refine (ca.fst.mul cb.fst).prodMk (IsInducing.subtypeVal.continuous_iff.mpr
    (ha.fst.prodMk (continuous_pi fun i => ?_)))
  change Continuous fun w : Reps A B => combine e w.val.1.2.val.2 w.val.2.2.val.2 i
  obtain ⟨a | b, rfl⟩ := e.surjective i
  · simp only [combine_left]
    exact (continuous_apply a).comp ha.snd
  · simp only [combine_right]
    exact (continuous_apply b).comp hb.snd

private theorem continuous_separate (h : A.IsPartition B D e) : Continuous (separate h) := by
  have hc : Continuous (fun z : D.FullTuple => z.2.val) := continuous_subtype_val.comp continuous_snd
  refine IsInducing.subtypeVal.continuous_iff.mpr (Continuous.prodMk
    (continuous_fst.prodMk (IsInducing.subtypeVal.continuous_iff.mpr
      (hc.fst.prodMk (continuous_pi fun i => ?_))))
    (continuous_const.prodMk (IsInducing.subtypeVal.continuous_iff.mpr
      (hc.fst.prodMk (continuous_pi fun j => ?_)))))
  · exact (continuous_apply (e (.inl i))).comp hc.snd
  · exact (continuous_apply (e (.inr j))).comp hc.snd

private theorem present_one (hD : D.IsDoubleCover) (z : D.FullTuple) :
    D.present z = 1 ↔ z.2.val.1 = 1 ∧
      (z.1 : ℂˣ) * D.orbitProduct D.normSign (D.sampleLift z.2) = 1 :=
  hD.2.1 (z.1, D.sampleLift z.2)

/-- Changes of either representative vanish after assembly. -/
private theorem descends (h : A.IsPartition B D e) (hA : A.IsDoubleCover) (hB : B.IsDoubleCover)
    (hD : D.IsDoubleCover)
    (hn : ∀ w : Reps A B, D.orbitProduct D.normSign (D.sampleLift (assemble h w).2) =
      A.orbitProduct A.normSign (A.sampleLift w.val.1.2) *
      B.orbitProduct B.normSign (B.sampleLift w.val.2.2)) :
    (pairs A B).ker ≤ (D.present.comp (assemble h)).ker := by
  intro w hw
  have ha := (present_one hA w.val.1).mp (congrArg (fun x : A.Pairs B => x.val.1)
    (MonoidHom.mem_ker.mp hw))
  have hb := (present_one hB w.val.2).mp (congrArg (fun x : A.Pairs B => x.val.2)
    (MonoidHom.mem_ker.mp hw))
  apply (present_one hD (assemble h w)).mpr
  refine ⟨ha.1, ?_⟩
  rw [hn]
  change ((w.val.1.1 : ℂˣ) * (w.val.2.1 : ℂˣ)) * _ = 1
  rw [mul_mul_mul_comm, ha.2, hb.2, one_mul]

private theorem continuous_descent {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X →* Y} {g : X →* Z} (hf : IsOpenQuotientMap f) (hg : Continuous g)
    (hk : f.ker ≤ g.ker) : ∃ m : Y →* Z, Continuous m ∧ ∀ x, m (f x) = g x := by
  let m := f.liftOfSurjective hf.surjective ⟨g, hk⟩
  have hm : ∀ x, m (f x) = g x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf.surjective) ⟨g, hk⟩
  refine ⟨m, hf.isQuotientMap.continuous_iff.mpr ?_, hm⟩
  rwa [show m ∘ f = g from funext hm]

omit [TopologicalSpace F] [TopologicalSpace K] in
private theorem on_signs (h : A.IsPartition B D e) (m : A.Pairs B →* D.DoubleCover)
    (hm : ∀ w, m (pairs A B w) = D.present (assemble h w)) (a b : rootsOfUnity 2 ℂ) :
    m (A.pairSigns B a b) = D.inl (a * b) := by
  let w : Reps A B := ⟨((a, 1), (b, 1)), rfl⟩
  have hw : assemble h w = (a * b, 1) :=
    joined_unique _ _ (joined h w) ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  exact (hm w).trans (congrArg D.present hw)

private theorem on_base (h : A.IsPartition B D e) (m : A.Pairs B →* D.DoubleCover)
    (hm : ∀ w, m (pairs A B w) = D.present (assemble h w))
    (hp : IsOpenQuotientMap (pairs A B)) (x : A.Pairs B) :
    D.projection (m x) = A.projection x.val.1 ∧ D.projection (m x) = B.projection x.val.2 := by
  obtain ⟨w, rfl⟩ := hp.surjective x
  rw [hm]
  exact ⟨rfl, w.property⟩

private theorem sign_inverse (a : rootsOfUnity 2 ℂ) : a⁻¹ = a := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (a : ℂˣ) * (a : ℂˣ) = 1
  rw [← sq]
  exact (mem_rootsOfUnity _ _).mp a.property

private theorem kernel (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover)
    (m : A.Pairs B →* D.DoubleCover)
    (hb : ∀ x, D.projection (m x) = A.projection x.val.1 ∧ D.projection (m x) = B.projection x.val.2)
    (hs : ∀ a b, m (A.pairSigns B a b) = D.inl (a * b)) :
    m.ker = baerSumRelation (A.extension hA) (B.extension hB)
      (A.extension_central hA) (B.extension_central hB) ∧
    ∀ x, x ∈ m.ker ↔ ∃ a, A.pairSigns B a a = x := by
  have diag (x : A.Pairs B) : x ∈ m.ker ↔ ∃ a, A.pairSigns B a a = x := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro hx
      have hp : D.projection (m x) = 1 := by rw [hx, map_one]
      obtain ⟨a, ha⟩ : x.val.1 ∈ (A.extension hA).inl.range := by
        rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        exact (hb x).1.symm.trans hp
      obtain ⟨b, hb'⟩ : x.val.2 ∈ (B.extension hB).inl.range := by
        rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        exact (hb x).2.symm.trans hp
      have he : A.pairSigns B a b = x := Subtype.ext (Prod.ext ha hb')
      have hab : a * b = 1 := (D.extension hD).inl_injective
        ((hs a b).symm.trans ((congrArg m he).trans (hx.trans (map_one D.inl).symm)))
      have heq := (sign_inverse a).symm.trans (inv_eq_of_mul_eq_one_right hab)
      exact ⟨a, (congrArg (A.pairSigns B a) heq).trans he⟩
    · rintro ⟨a, rfl⟩
      rw [hs, inv_eq_iff_mul_eq_one.mp (sign_inverse a), map_one]
  refine ⟨Subgroup.ext fun x => ?_, diag⟩
  refine (diag x).trans (Iff.trans ?_ (mem_baerSumRelation (A.extension hA) (B.extension hB)
    (A.extension_central hA) (B.extension_central hB) x).symm)
  change (∃ a, A.pairSigns B a a = x) ↔ ∃ a, (A.inl a, (B.inl a)⁻¹) = x.val
  apply exists_congr
  intro a
  rw [← map_inv, sign_inverse]
  exact ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩

/-- A continuous lift of a quotient presentation along a surjective map gives
continuity of the inverse on the quotient by its kernel. -/
private theorem quotient_equiv {P H X : Type*} [Group P] [Group H]
    [TopologicalSpace P] [TopologicalSpace H] [TopologicalSpace X]
    (N : Subgroup P) [N.Normal] (hq : IsOpenQuotientMap (QuotientGroup.mk' N))
    (m : P →* H) (hm : Continuous m) (hk : m.ker = N)
    {p : X → H} (hp : IsOpenQuotientMap p) {s : X → P} (hs : Continuous s)
    (he : ∀ x, m (s x) = p x) :
    ∃ E : P ⧸ N ≃ₜ* H, ∀ x, E (QuotientGroup.mk' N x) = m x := by
  have surj : Function.Surjective m := by
    intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨s x, he x⟩
  let E := QuotientGroup.liftEquiv N surj hk.symm
  have hc : Continuous E := hq.isQuotientMap.continuous_iff.mpr hm
  have hi : Continuous E.symm := by
    apply hp.isQuotientMap.continuous_iff.mpr
    have eq : E.symm ∘ p = (QuotientGroup.mk' N) ∘ s := by
      funext x
      exact E.symm_apply_eq.mpr (he x).symm
    rw [eq]
    exact hq.continuous.comp hs
  exact ⟨{ E with continuous_toFun := hc, continuous_invFun := hi }, fun _ => rfl⟩

private theorem unique {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}
    (hp : IsOpenQuotientMap (pairs A B)) (hq : IsOpenQuotientMap (A.sumQuotient B hA hB))
    (c d : A.BaerComparison B D e hA hB hD) : c = d := by
  have he : c.equiv = d.equiv := by
    apply ContinuousMulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := hq.surjective x
    obtain ⟨w, rfl⟩ := hp.surjective y
    obtain ⟨z, hz, hc⟩ := c.join w.val.1 w.val.2 w.property
    obtain ⟨z', hz', hd⟩ := d.join w.val.1 w.val.2 w.property
    exact hc.trans ((congrArg D.present (joined_unique _ _ hz hz')).trans hd.symm)
  cases c
  cases d
  cases he
  rfl

end Algebra
end CoverDatum.BaerPartition

open CoverDatum.BaerPartition

/-- The signed union identifies the Baer sum with the union cover, uniquely
on the indicated representatives, as an extension of topological groups. -/
theorem baerDecomposition : BaerDecompositionStatement.{u,r,s,v} := by
  intro F K _ _ _ _ _ _ T hT I J R _ _ _ A B D e h hA hB hD
  have hp := pairs_quotient (baerCoordinates hT A).2.1 (baerCoordinates hT B).2.1
  obtain ⟨hd, hc⟩ := (baerCoordinates hT D).2
  have hprod := fun p q z hz => products h p q z hz (hc z.2)
  have hk := descends h hA hB hD (fun w => (hprod _ _ (assemble h w) (joined h w)).1)
  obtain ⟨m, hm, he⟩ := continuous_descent hp
    (show Continuous (D.present.comp (assemble h)) from hd.continuous.comp (continuous_assemble h)) hk
  have hb := on_base h m he hp
  have hs := on_signs h m he
  obtain ⟨hker, hdiag⟩ := kernel hA hB hD m hb hs
  have : IsTopologicalGroup A.DoubleCover := hA.2.2.1
  have : IsTopologicalGroup B.DoubleCover := hB.2.2.1
  have hq : IsOpenQuotientMap (A.sumQuotient B hA hB) :=
    QuotientGroup.isOpenQuotientMap_mk (N := baerSumRelation (A.extension hA) (B.extension hB)
      (A.extension_central hA) (B.extension_central hB))
  let N : Subgroup (A.Pairs B) := baerSumRelation (A.extension hA) (B.extension hB)
    (A.extension_central hA) (B.extension_central hB)
  have : N.Normal := baerSumRelation_normal (A.extension hA) (B.extension hB)
    (A.extension_central hA) (B.extension_central hB)
  obtain ⟨E, hE⟩ : ∃ E : A.SumCover B hA hB ≃ₜ* D.DoubleCover,
      ∀ x, E (A.sumQuotient B hA hB x) = m x :=
    quotient_equiv N hq m hm hker hd (hp.continuous.comp (continuous_separate h))
      (fun z => (he (separate h z)).trans (congrArg D.present (assemble_separate h z)))
  let c : A.BaerComparison B D e hA hB hD := {
    equiv := E
    base := by
      intro x
      obtain ⟨y, rfl⟩ := hq.surjective x
      rw [hE]
      exact (hb y).1
    sign := by
      intro a
      have eq : (A.sumExtension B hA hB).inl a =
          A.sumQuotient B hA hB (A.pairSigns B a 1) :=
        congrArg (A.sumQuotient B hA hB) (Subtype.ext (Prod.ext rfl (map_one B.inl).symm))
      rw [eq, hE, hs, mul_one]
    join := fun p q hpq =>
      let w : Reps A B := ⟨(p, q), hpq⟩
      ⟨assemble h w, joined h w, (hE (pairs A B w)).trans (he w)⟩
    products := hprod }
  refine ⟨c, ?_, fun d _ => unique hp hq d c⟩
  have eq : c.merge = m := MonoidHom.ext hE
  refine ⟨E.toHomeomorph.isOpenQuotientMap.comp hq, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact hb
  · rw [eq]
    exact hs
  · exact (congrArg MonoidHom.ker eq).trans hker
  · rw [eq]
    exact hdiag

end Langlands.Endoscopy.Cover
