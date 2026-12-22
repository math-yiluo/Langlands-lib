import Langlands.Endoscopy.Cover.CanonicalEmbedding

/-! # Kaletha's canonical L-embedding: construction and uniqueness

Formula (4.1.1) of Kaletha, *On L-embeddings and double covers of tori over local fields*,
§4.1, in the pinned matrix model of `Langlands.Endoscopy.Cover.CanonicalEmbedding`: the base
gauge, the twist by a parameter, and the canonical embedding with its uniqueness, given the
pinned product law `PinnedProductLaw`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

namespace CanonicalEmbedding

/-- A vector of the monoid cone of a linearly independent finite family whose negative also lies
in the cone vanishes. -/
theorem eq_zero_of_mem_closure_of_neg_mem {ι N : Type*} [AddCommGroup N] {f : ι → N}
    {s : Finset ι} (hf : LinearIndepOn ℤ f (s : Set ι)) {x : N}
    (hx : x ∈ AddSubmonoid.closure (f '' s)) (hn : -x ∈ AddSubmonoid.closure (f '' s)) :
    x = 0 := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Fintype.mem_span_image_iff_exists_fun] at hx hn
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hn
  have hsum : ∑ i, ((c i : ℤ) + (d i : ℤ)) • f i = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, natCast_zsmul]
    rw [hc, hd, add_neg_cancel]
  have hz := Fintype.linearIndependent_iff.mp hf _ hsum
  rw [← hc]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : c i + d i = 0 := by have := hz i; omega
  rw [show c i = 0 by omega, zero_smul]

section Gauge

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G}

/-- For a root, exactly one of it and its negative has its coroot in the positive cone. -/
theorem basePositive_neg_iff (P : SplitPairing F K T I) (b : P.Base) (k : I) :
    basePositive P b (-P.root k) ↔ ¬ basePositive P b (P.root k) := by
  have hpos : ∀ l, P.root l = P.root k → l = k := fun l h => P.root.injective h
  have hneg : ∀ l, P.root l = -P.root k → P.coroot l = -P.coroot k := fun l h => by
    rw [P.coroot_eq_neg_iff]; exact (P.root_eq_neg_iff).mp h
  constructor
  · rintro ⟨l, hl, hc⟩ ⟨l', hl', hc'⟩
    rw [hpos l' hl'] at hc'
    rw [hneg l hl] at hc
    exact P.ne_zero' k (eq_zero_of_mem_closure_of_neg_mem b.linearIndepOn_coroot hc' hc)
  · intro h
    rcases b.coroot_mem_or_neg_mem k with hk | hk
    · exact absurd ⟨k, rfl, hk⟩ h
    · refine ⟨P.reflectionPerm k k, ?_, ?_⟩
      · rw [P.root_reflectionPerm, P.reflection_apply_self]
      · rw [P.coroot_reflectionPerm, P.coreflection_apply_self]; exact hk

/-- The roots of the cover datum are roots of a split pairing of the inclusion. -/
theorem mem_range_root {P : SplitPairing F K T I} (hP : IsSplitPairingOf i P) (a : ↥(rootFinset K i)) :
    a.val ∈ Set.range P.root := by
  have ha := a.property
  have hfin : (rootSet K i).Finite := by
    by_contra h
    simp [rootFinset, h] at ha
  rw [mem_rootFinset hfin] at ha
  rw [hP.2.1]
  exact ha

/-- Kaletha §4.1: the base `b` determines a unique gauge on the roots. -/
theorem existsUnique_isBaseGauge (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (P : SplitPairing F K T I) (hP : IsSplitPairingOf i P) (b : P.Base) :
    ∃! p, IsBaseGauge (CoverDatum.ofRoots hG hi hT) P b p := by
  refine ⟨⟨{a | basePositive P b a.val}, fun a => ?_⟩, fun a => Iff.rfl, ?_⟩
  · obtain ⟨k, hk⟩ := mem_range_root hP a
    change basePositive P b (-a.val) ↔ ¬ basePositive P b a.val
    rw [← hk]
    exact basePositive_neg_iff P b k
  · intro p hp
    cases p with
    | mk pos flip =>
      congr
      ext a
      exact hp a

end Gauge

section Weil

open NormalizedTwoCocycle

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} (t : TwoCocycle ρ)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

@[simp] theorem weilPoint_left (z : AnalyticDual ρ) (w : W) :
    (weilPoint t q z w).val.1.left = z := rfl

@[simp] theorem weilPoint_snd (z : AnalyticDual ρ) (w : W) :
    (weilPoint t q z w).val.2 = w := rfl

/-- Every point of the pullback is the point of its dual component over its Weil component. -/
theorem eq_weilPoint (y : weilPullback t q) : y = weilPoint t q y.val.1.left y.val.2 :=
  Subtype.ext (Prod.ext (Extension.ext rfl y.property) rfl)

theorem exists_weilPoint (y : weilPullback t q) : ∃ z w, y = weilPoint t q z w :=
  ⟨_, _, eq_weilPoint t q y⟩

/-- The group law of the pullback in the coordinates `(z, w)`. -/
theorem weilPoint_mul (z z' : AnalyticDual ρ) (w w' : W) :
    weilPoint t q z w * weilPoint t q z' w' =
      weilPoint t q (z * (q w • z') * lCocycle t (q w, q w')) (w * w') :=
  Subtype.ext (Prod.ext (Extension.ext rfl (map_mul q w w').symm) rfl)

theorem weilPoint_inj {z z' : AnalyticDual ρ} {w w' : W}
    (h : weilPoint t q z w = weilPoint t q z' w') : z = z' ∧ w = w' :=
  ⟨congrArg (fun y : weilPullback t q => y.val.1.left) h,
    congrArg (fun y : weilPullback t q => y.val.2) h⟩

/-- Continuity of a map into the pullback given in the coordinates `(z, w)`. -/
theorem continuous_weilPoint {X : Type*} [TopologicalSpace X] {f : X → AnalyticDual ρ}
    {g : X → W} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => weilPoint t q (f y) (g y) :=
  Continuous.subtype_mk ((continuous_induced_rng.mpr
    (hf.prodMk (q.continuous.comp hg))).prodMk hg) _

theorem continuous_left_val : Continuous fun y : weilPullback t q => y.val.1.left :=
  (Extension.continuous_left _).comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_snd_val : Continuous fun y : weilPullback t q => y.val.2 :=
  continuous_snd.comp continuous_subtype_val

/-- The trivial cocycle gives the trivial factor set. -/
theorem lCocycle_one (σ τ : Γ) : lCocycle (1 : TwoCocycle ρ) (σ, τ) = 1 := by
  change (AnalyticDual.character ρ).symm (TwoCocycle.eval ρ 1 (σ, τ)) = 1
  rw [map_one, Pi.one_apply, map_one]

/-- The dual component of a parameter is a cochain for the factor set. -/
theorem parameter_left_mul (φ : ParameterLift t q) (w w' : W) :
    (φ.val (w * w')).left =
      (φ.val w).left * (q w • (φ.val w').left) * lCocycle t (q w, q w') := by
  have hφ : ∀ v, (φ.val v).right = q v := φ.property
  rw [map_mul, Extension.mul_left, hφ w, hφ w']

/-- The coordinate change `(z, w) ↦ (z · r(w), w)`, where `r` is the dual component of a
parameter. -/
def twistEquiv (φ : ParameterLift t q) :
    weilPullback (1 : TwoCocycle ρ) q ≃ₜ* weilPullback t q where
  toFun y := weilPoint t q (y.val.1.left * (φ.val y.val.2).left) y.val.2
  invFun y := weilPoint 1 q (y.val.1.left * ((φ.val y.val.2).left)⁻¹) y.val.2
  left_inv y := by
    obtain ⟨z, w, rfl⟩ := exists_weilPoint 1 q y
    simp only [weilPoint_left, weilPoint_snd, mul_inv_cancel_right]
  right_inv y := by
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q y
    simp only [weilPoint_left, weilPoint_snd, inv_mul_cancel_right]
  map_mul' y y' := by
    obtain ⟨z, w, rfl⟩ := exists_weilPoint 1 q y
    obtain ⟨z', w', rfl⟩ := exists_weilPoint 1 q y'
    simp only [weilPoint_mul, weilPoint_left, weilPoint_snd, lCocycle_one, mul_one,
      parameter_left_mul t q φ, smul_mul']
    congr 1
    simp only [mul_comm, mul_assoc, mul_left_comm]
  continuous_toFun := continuous_weilPoint t q
    ((continuous_left_val 1 q).mul
      ((Extension.continuous_left _).comp (φ.val.continuous.comp (continuous_snd_val 1 q))))
    (continuous_snd_val 1 q)
  continuous_invFun := continuous_weilPoint 1 q
    ((continuous_left_val t q).mul
      ((Extension.continuous_left _).comp
        (φ.val.continuous.comp (continuous_snd_val t q))).inv)
    (continuous_snd_val t q)

/-- Twisting by a parameter is a unique topological isomorphism of the pulled-back forms. -/
theorem existsUnique_parameterTwist (φ : ParameterLift t q) :
    ∃! e, ParameterTwist t q φ e := by
  refine ⟨twistEquiv t q φ, fun z w => rfl, fun e he => ContinuousMulEquiv.ext fun y => ?_⟩
  obtain ⟨z, w, rfl⟩ := exists_weilPoint 1 q y
  rw [he z w]
  rfl

end Weil

section Embedding

open NormalizedTwoCocycle

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} {D : CoverDatum F K T ↥(rootFinset K i)} (C : D.TitsSystem)
  (P : SplitPairing F K T I) (b : P.Base)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
  (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
  (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n)

/-- The factor set of the Tits system evaluates to the Tits product. -/
theorem character_lCocycle (p : D.Gauge) (σ τ : K ≃ₐ[F] K) :
    AnalyticDual.character _ (lCocycle (C.cocycle p) (σ, τ)) = D.titsValue p (σ, τ) := by
  change AnalyticDual.character _ ((AnalyticDual.character _).symm
    (TwoCocycle.eval _ (C.cocycle p) (σ, τ))) = _
  rw [MulEquiv.apply_symm_apply, C.eval p]

/-- Conjugation by `a(w) s(w)` acts on the dual torus through the Galois action of `q w`. -/
theorem pinnedLift_mul_torus {a : W → ComplexGL L.n} (ha : IsPinnedLift P b q L j x s a)
    (w : W) (z : AnalyticDual (torusAction F K T)) :
    (a w * s w) * j (AnalyticDual.character _ z) =
      j (AnalyticDual.character _ (q w • z)) * (a w * s w) := by
  obtain ⟨ω, -, h⟩ := ha w
  refine mul_inv_eq_iff_eq_mul.mp (Eq.trans ?_ (h (AnalyticDual.character _ z)))
  simp only [mul_inv_rev, mul_assoc]

variable {C P b q L j x s} in
/-- The map of formula (4.1.1) as a group homomorphism, for a pinned lift `a` satisfying the
product law in the gauge `p`. -/
def canonicalMonoidHom (hR : IsPinnedRealization P b q L j x s) {a : W → ComplexGL L.n}
    (ha : IsPinnedLift P b q L j x s a)
    (hamem : ∀ w, (a w, (1 : W)) ∈ L.group) (p : D.Gauge)
    (hprod : ∀ u v, (a u * s u) * (a v * s v) =
      j (D.titsValue p (q u, q v)) * (a (u * v) * s (u * v))) :
    weilPullback (C.cocycle p) q →* L.group :=
  MonoidHom.mk' (fun y : weilPullback (C.cocycle p) q =>
      (⟨(j (AnalyticDual.character _ y.val.1.left) * a y.val.2 * s y.val.2, y.val.2), by
        have h := L.group.mul_mem (L.group.mul_mem
          (hR.splitting.torus_mem (AnalyticDual.character _ y.val.1.left)) (hamem y.val.2))
          (hR.splitting.section_mem y.val.2)
        simpa using h⟩ : L.group)) (by
    intro y y'
    obtain ⟨z, w, rfl⟩ := exists_weilPoint _ q y
    obtain ⟨z', w', rfl⟩ := exists_weilPoint _ q y'
    rw [weilPoint_mul]
    apply Subtype.ext
    apply Prod.ext
    · show j (AnalyticDual.character _
          (z * (q w • z') * lCocycle (C.cocycle p) (q w, q w'))) * a (w * w') * s (w * w') =
        (j (AnalyticDual.character _ z) * a w * s w) *
          (j (AnalyticDual.character _ z') * a w' * s w')
      rw [map_mul, map_mul, map_mul, map_mul, character_lCocycle]
      have e1 := pinnedLift_mul_torus P b q L j x s ha w z'
      have e2 := hprod w w'
      calc _ = j (AnalyticDual.character _ z) * j (AnalyticDual.character _ (q w • z')) *
            (j (D.titsValue p (q w, q w')) * (a (w * w') * s (w * w'))) := by
            simp only [mul_assoc]
        _ = j (AnalyticDual.character _ z) * (j (AnalyticDual.character _ (q w • z')) *
            (a w * s w)) * (a w' * s w') := by rw [← e2]; simp only [mul_assoc]
        _ = _ := by rw [← e1]; simp only [mul_assoc]
    · rfl)

variable {C P b q L j x s} in
/-- Formula (4.1.1) for a pinned lift `a` satisfying the product law in the gauge `p`. -/
def canonicalHom (hR : IsPinnedRealization P b q L j x s) {a : W → ComplexGL L.n}
    (ha : IsPinnedLift P b q L j x s a) (hac : IsLocallyConstant a)
    (hamem : ∀ w, (a w, (1 : W)) ∈ L.group) (p : D.Gauge)
    (hprod : ∀ u v, (a u * s u) * (a v * s v) =
      j (D.titsValue p (q u, q v)) * (a (u * v) * s (u * v))) :
    weilPullback (C.cocycle p) q →ₜ* L.group :=
  ⟨canonicalMonoidHom (C := C) hR ha hamem p hprod, Continuous.subtype_mk
    ((((hR.continuous.comp (continuous_left_val _ q)).mul
      (hac.continuous.comp (continuous_snd_val _ q))).mul
        (hR.locallyConstant.continuous.comp (continuous_snd_val _ q))).prodMk
      (continuous_snd_val _ q)) _⟩

variable {C P b q L j x s} in
@[simp] theorem canonicalHom_weilPoint (hR : IsPinnedRealization P b q L j x s)
    {a : W → ComplexGL L.n} (ha : IsPinnedLift P b q L j x s a) (hac : IsLocallyConstant a)
    (hamem : ∀ w, (a w, (1 : W)) ∈ L.group) (p : D.Gauge)
    (hprod : ∀ u v, (a u * s u) * (a v * s v) =
      j (D.titsValue p (q u, q v)) * (a (u * v) * s (u * v)))
    (z : AnalyticDual (torusAction F K T)) (w : W) :
    (canonicalHom (C := C) hR ha hac hamem p hprod (weilPoint (C.cocycle p) q z w)).val =
      (j (AnalyticDual.character _ z) * a w * s w, w) := rfl

variable {C P b q L j x s} in
theorem canonicalHom_injective (hR : IsPinnedRealization P b q L j x s)
    {a : W → ComplexGL L.n} (ha : IsPinnedLift P b q L j x s a) (hac : IsLocallyConstant a)
    (hamem : ∀ w, (a w, (1 : W)) ∈ L.group) (p : D.Gauge)
    (hprod : ∀ u v, (a u * s u) * (a v * s v) =
      j (D.titsValue p (q u, q v)) * (a (u * v) * s (u * v))) :
    Function.Injective (canonicalHom (C := C) hR ha hac hamem p hprod) := by
  intro y y' h
  obtain ⟨z, w, rfl⟩ := exists_weilPoint _ q y
  obtain ⟨z', w', rfl⟩ := exists_weilPoint _ q y'
  have h1 := congrArg (fun g : L.group => g.val) h
  simp only [canonicalHom_weilPoint, Prod.mk.injEq] at h1
  obtain ⟨h1, rfl⟩ := h1
  have h3 := hR.splitting.injective (mul_right_cancel (mul_right_cancel h1))
  rw [(AnalyticDual.character _).injective h3]

/-- Clause (4.1.1): the canonical embedding exists and is unique, given the product law. -/
theorem existsUnique_canonicalEmbedding (hR : IsPinnedRealization P b q L j x s)
    (hL : PinnedProductLaw P b q L j x s D) (p : D.Gauge) (hp : IsBaseGauge D P b p) :
    ∃! η, IsCanonicalEmbedding C P b q L j x s p η := by
  obtain ⟨-, ⟨a, ha, huniq⟩, hlaw⟩ := hL
  obtain ⟨hac, hamem, hprod⟩ := hlaw a ha
  refine ⟨canonicalHom hR ha hac hamem p (hprod p hp),
    ⟨hp, canonicalHom_injective hR ha hac hamem p (hprod p hp), a, ha, fun z w => rfl⟩, ?_⟩
  rintro η ⟨-, -, a', ha', hη⟩
  obtain rfl : a' = a := huniq a' ha'
  refine ContinuousMonoidHom.ext fun y => ?_
  obtain ⟨z, w, rfl⟩ := exists_weilPoint _ q y
  exact Subtype.ext ((hη z w).trans rfl)

end Embedding

end CanonicalEmbedding

end Langlands.Endoscopy.Cover
