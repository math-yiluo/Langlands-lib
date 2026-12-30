import Langlands.Stabilization.Elliptic.RegularExpansion
import Langlands.Stabilization.Elliptic.RegularOrbitFinitenessProof
import Langlands.Stabilization.Elliptic.AdelicRegroupingProof
import Langlands.Stabilization.Elliptic.SL2.NormalizationPointwise

/-! # Reduction of the regular κ-expansion to the inner form, fibre count and obstruction -/

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme Global TraceFormula
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- A finitely supported sum over a dependent pair type is the iterated sum. -/
private theorem finsum_sigma_of_finite {I : Type*} {W : I → Type*} (f : (Σ i, W i) → ℂ)
    (hf : (Function.support f).Finite) :
    (∑ᶠ x, f x) = ∑ᶠ i, ∑ᶠ w, f ⟨i, w⟩ := by
  have hr (i : I) : (Function.support fun w => f ⟨i, w⟩).Finite :=
    hf.preimage sigma_mk_injective.injOn
  have hs : (Function.support fun i => ∑ᶠ w, f ⟨i, w⟩).Finite := by
    refine (hf.image Sigma.fst).subset ?_
    intro i hi
    by_contra hn
    apply hi
    exact finsum_eq_zero_of_forall_eq_zero fun w => by
      by_contra hw
      exact hn ⟨⟨i, w⟩, hw, rfl⟩
  have ht : Summable f := summable_of_hasFiniteSupport hf
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hf, ht.tsum_sigma,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) hs]
  exact tsum_congr fun i => tsum_eq_finsum (hr i)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (S : RegularSetting F G) (m : RegularOrbitalData S.e)
  (f : AdelicGroupPoints F G → ℂ)

omit [IsAffine G.X.left] in
/-- Every localization fibre above a reference stable class is finite. -/
private theorem finite_fibre (hi : RegularInnerFormStatement) (hc : RegularFibreCountStatement)
    (hs : TorusShaDualityStatement) (z : StrongClass F S.J)
    (a : AdelicClasses F G (S.e.image z)) :
    Finite (S.Fibre z a) := by
  classical
  by_cases h : Nonempty (S.Fibre z a)
  · obtain ⟨⟨c, he⟩⟩ := h
    obtain ⟨x, hx⟩ := c.val.exists_rep
    have hx' : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = S.e.image z :=
      (congrArg (ConjClasses.map (extendSection F G (AlgebraicClosure F))) hx).trans c.property
    obtain ⟨r, hr, _⟩ := (((hi (F := F) (G := G)).2 S).2.2.2.2 z).2 x hx'
    refine ((hc hs S z).2.2.2 a r ?_).1
    rw [hr]
    exact (congrArg (ConjClasses.map (extendSection F G (Adeles F))) hx).trans
      (congrArg Subtype.val he)
  · let : IsEmpty (S.Fibre z a) := not_nonempty_iff.mp h
    infer_instance

omit [IsAffine G.X.left] in
/-- The centralizer count of `adelicRegrouping` with scalars `1` and `|Cok| / |𝔎|`. -/
private theorem centralizerCount (hi : RegularInnerFormStatement)
    (hc : RegularFibreCountStatement) (hs : TorusShaDualityStatement) (z : StrongClass F S.J)
    [Fintype (kottwitzGroup z.rep.a)] :
    CentralizerCount F G (S.e.image z) 1
      ((Nat.card (S.Cokernel z) : ℝ) / Nat.card (kottwitzGroup z.rep.a))
      (Fintype.card (kottwitzGroup z.rep.a)) := by
  intro x hx
  obtain ⟨r, hr, _⟩ := (((hi (F := F) (G := G)).2 S).2.2.2.2 z).2 x hx
  subst x
  let c : RationalClasses F G (S.e.image z) := ⟨ConjClasses.mk r.element, hx⟩
  let a := localize F G (S.e.image z) c
  obtain ⟨hfin, ⟨e⟩, hcard⟩ := (hc hs S z).2.2.2 a r rfl
  refine ⟨r.a.torus.toGrp, r.a.inclusion, r.centralizer, r.a.isMaximal.1.smooth,
    r.a.isMaximal.1.isRelativeTorus.geometricallyConnected, Finite.of_equiv _ e, ?_⟩
  rw [one_mul, ← Nat.card_congr e, hcard, ← Nat.card_eq_fintype_card]
  have hn : (Nat.card (kottwitzGroup z.rep.a) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [div_mul_cancel₀ _ hn]

/-- A nonzero orbital integral forces a conjugate into the support of the test function;
hence finitely many orbits contribute, and the rational pairs with nonzero value localize
into orbits meeting the support. -/
private theorem orbit_support (hc : HasCompactSupport f) :
    {q : S.e.Orbits | m.orbital f q.1 q.2 ≠ 0}.Finite ∧
    {q : Σ z : StrongClass F S.J, RationalClasses F G (S.e.image z) |
      m.rationalValue f q.1 q.2 ≠ 0} ⊆
      (fun q => (⟨q.1, localize F G (S.e.image q.1) q.2⟩ : S.e.Orbits)) ⁻¹'
        {a : S.e.Orbits | ∃ x ∈ tsupport f, ConjClasses.mk x = a.2.val} := by
  let := m.finiteType
  have hfin := ((regularOrbitFiniteness S.e S.quasi.isConnectedReductive
    S.reductive).2.1 (tsupport f) hc).1
  have aux (z : StrongClass F S.J) (x : adelicLocus F G (S.e.image z))
      (hx : orbitalValue (m.measures z) f x ≠ 0) :
      ∃ y ∈ tsupport f, ConjClasses.mk y = ConjClasses.mk x.val := by
    obtain ⟨g, hg⟩ := SL2.NormalizationProof.exists_conj_mem_support _ f _ hx
    exact ⟨_, subset_tsupport f hg,
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, by group⟩)⟩
  constructor
  · refine hfin.subset ?_
    rintro ⟨z, a⟩ h
    obtain ⟨x, hx, he⟩ := aux z (adelicPoint F G _ (m.adelic z) a) h
    exact ⟨x, hx, he.trans (m.adelic z a).property⟩
  · rintro ⟨z, c⟩ h
    have hv : orbitalValue (m.measures z) f (diagonalPoint F G _ (m.rational z) c) ≠ 0 :=
      fun e => h (mul_eq_zero_of_right _ e)
    obtain ⟨x, hx, he⟩ := aux z _ hv
    exact ⟨x, hx, he.trans (congrArg (ConjClasses.map (extendSection F G (Adeles F)))
      (m.rational z c).property)⟩

/-- Finite support of the rational and weighted summands before summation. -/
private theorem finite_support (hi : RegularInnerFormStatement)
    (hc : RegularFibreCountStatement) (hs : TorusShaDualityStatement)
    (hf : HasCompactSupport f) :
    {q : Σ z : StrongClass F S.J, RationalClasses F G (S.e.image z) |
      m.rationalValue f q.1 q.2 ≠ 0}.Finite ∧
    {q : Σ p : RegularPair F S.J, AdelicClasses F G (S.e.image p.1) |
      S.weighted m f q.1 q.2 ≠ 0}.Finite := by
  let := m.finiteType
  obtain ⟨hO, hR⟩ := orbit_support S m f hf
  have hfin := ((regularOrbitFiniteness S.e S.quasi.isConnectedReductive
    S.reductive).2.1 (tsupport f) hf).1
  constructor
  · let p := fun q : Σ z : StrongClass F S.J, RationalClasses F G (S.e.image z) =>
      (⟨q.1, localize F G _ q.2⟩ : S.e.Orbits)
    refine (hfin.preimage' (f := p) ?_).subset hR
    rintro ⟨z, a⟩ _
    let := finite_fibre S hi hc hs z a
    refine (Set.finite_range (fun c : S.Fibre z a => Sigma.mk z c.val)).subset ?_
    rintro ⟨w, c⟩ (h : p ⟨w, c⟩ = ⟨z, a⟩)
    have hw : w = z := congrArg Sigma.fst h
    subst w
    exact ⟨⟨c, eq_of_heq (Sigma.mk.inj h).2⟩, rfl⟩
  · let p := fun q : Σ i : RegularPair F S.J, AdelicClasses F G (S.e.image i.1) =>
      (⟨q.1.1, q.2⟩ : S.e.Orbits)
    refine (hO.preimage' (f := p) ?_).subset ?_
    · rintro ⟨z, a⟩ _
      let := (hc hs S z).2.1
      refine (Set.finite_range (fun k : kottwitzGroup z.rep.a =>
        (⟨⟨z, k⟩, a⟩ : Σ i : RegularPair F S.J, AdelicClasses F G (S.e.image i.1)))).subset ?_
      rintro ⟨⟨w, k⟩, b⟩ (h : p ⟨⟨w, k⟩, b⟩ = ⟨z, a⟩)
      have hw : w = z := congrArg Sigma.fst h
      subst w
      have hb : b = a := eq_of_heq (Sigma.mk.inj h).2
      subst b
      exact ⟨k, rfl⟩
    · rintro ⟨i, a⟩ h (he : m.orbital f i.1 a = 0)
      apply h
      simp only [RegularSetting.weighted, RegularOrbitalData.normalized, he, mul_zero, zero_div]

/-- Scaling the regrouped identity by a covolume `v` and exchanging the finite sum over
characters with the finitely supported sum over adelic classes. -/
private theorem scale_regrouped {C A K : Type*} [Fintype K] (R : C → ℂ) (O : A → ℂ)
    (χ : A → K → ℂ) (g t v : ℂ) (hO : (Function.support O).Finite)
    (h : (∑ᶠ c, R c) = g / t * (∑ᶠ a, ∑ k, χ a k * O a)) :
    (∑ᶠ c, v * R c) = g * ∑ᶠ k, ∑ᶠ a, χ a k * (v * O a / t) := by
  have hfin (k : K) : (Function.support fun a => χ a k * O a).Finite :=
    hO.subset fun _ hn hzero => hn (mul_eq_zero_of_right _ hzero)
  rw [← mul_finsum, h, finsum_sum_comm Finset.univ (fun a k => χ a k * O a)
    (fun k _ => hfin k), finsum_eq_sum_of_fintype (α := K)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_finsum, mul_finsum, mul_finsum]
  refine finsum_congr fun a => ?_
  ring

/-- The classwise expansion above one reference stable class. -/
private theorem class_expansion (hi : RegularInnerFormStatement)
    (hc : RegularFibreCountStatement) (hs : TorusShaDualityStatement) (z : StrongClass F S.J)
    (hf : Continuous f) (hcomp : HasCompactSupport f)
    (hobs : ∀ a, S.obs z a = 1 ↔ a ∈ Set.range (localize F G (S.e.image z))) :
    (∑ᶠ c, m.rationalValue f z c) =
      (groupTau S.a : ℂ) * ∑ᶠ κ, S.kappaOrbital m f ⟨z, κ⟩ := by
  let := m.finiteType
  let := S.reductive.isAffineHom
  let := m.dg.haar
  let := (hc hs S z).2.1
  let := Fintype.ofFinite (kottwitzGroup z.rep.a)
  have hfin : (Function.support (m.orbital f z)).Finite :=
    (orbit_support S m f hcomp).1.preimage sigma_mk_injective.injOn
  have hint := (regularOrbitFiniteness S.e S.quasi.isConnectedReductive S.reductive).2.2
    z m.dg.full m.dg.haar (m.measures z) f hf hcomp
  have he := (adelicRegrouping F G (S.e.image z) m.dg.full (m.measures z) (m.conjugate z)
    f hint (m.rational z) (m.adelic z) hfin (kottwitzGroup z.rep.a) (S.obs z) hobs
    (fun _ => 1) (fun _ => rfl) _ _ (centralizerCount S hi hc hs z)).2.2.2
  let τ := Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a)
  have hratio : (Nat.card (S.Cokernel z) : ℝ) / Nat.card (kottwitzGroup z.rep.a) =
      (groupTau S.a : ℝ) / (τ : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun q : ℚ => (q : ℝ)) (hc hs S z).2.2.1
  rw [hratio] at he
  simp only [Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_ratCast]
    at he
  exact scale_regrouped (orbitalValue (m.measures z) f ∘ diagonalPoint F G _ (m.rational z))
    (m.orbital f z) (fun a k => (S.obs z a k : ℂ)) (groupTau S.a) τ
    (m.dt z).covolume hfin he

omit [IsAffine G.X.left] in
/-- `RegularExpansionStatement` follows from the inner form statement, the fibre count
and the global obstruction statement. -/
theorem regularExpansion_of_inputs (hi : RegularInnerFormStatement)
    (hc : RegularFibreCountStatement) (ho : GlobalObstructionStatement) :
    RegularExpansionStatement := by
  intro ht hs F _ _ G _ S m f hf hcomp
  have hg (z : StrongClass F S.J) :=
    ho ht (S.datum z) ((((hi (F := F) (G := G)).2 S).2.2.2.2 z).1)
  have hgraph (z : StrongClass F S.J) (a : AdelicClasses F G (S.e.image z)) :
      (S.datum z).HasObstruction a (S.obs z a) :=
    Classical.epsilon_spec (((hg z).2 a).1.exists)
  obtain ⟨hR, hW⟩ := finite_support S m f hi hc hs hcomp
  have hclass (z : StrongClass F S.J) :=
    class_expansion S m f hi hc hs z hf hcomp fun a =>
      (((hg z).2 a).2 _ (hgraph z a)).2.1
  refine ⟨hgraph, hR, hW, hclass, ?_⟩
  have hfin : (Function.support (S.kappaOrbital m f)).Finite := by
    refine (hW.image Sigma.fst).subset ?_
    intro p hp
    by_contra hn
    apply hp
    exact finsum_eq_zero_of_forall_eq_zero fun a => by
      by_contra ha
      exact hn ⟨⟨p, a⟩, ha, rfl⟩
  unfold RegularOrbitalData.regularTerm
  rw [finsum_sigma_of_finite (S.kappaOrbital m f) hfin, mul_finsum]
  exact finsum_congr hclass

end Langlands.Stabilization.Elliptic
