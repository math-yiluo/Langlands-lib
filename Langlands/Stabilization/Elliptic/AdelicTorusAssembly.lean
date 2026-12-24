import Langlands.Stabilization.Elliptic.AdelicTorusLift
import Mathlib.Algebra.BigOperators.Pi

/-! Reassembling the normalized value from single-place cocycles. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality

section Classes

variable {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [CommGroup M] [MulDistribMulAction Γ M]

theorem lcClass_congr {z t : TwistedConjugacy.Cocycle Γ M}
    {hz : IsLocallyConstant z.val} {ht : IsLocallyConstant t.val}
    (h : ∀ s, z.val s = t.val s) : lcClass z hz = lcClass t ht := by
  cases (Subtype.ext (funext h) : z = t)
  rfl

theorem lcClass_mul {z t u : TwistedConjugacy.Cocycle Γ M}
    {hz : IsLocallyConstant z.val} {ht : IsLocallyConstant t.val} {hu : IsLocallyConstant u.val}
    (h : ∀ s, u.val s = z.val s * t.val s) :
    lcClass u hu = lcClass z hz * lcClass t ht :=
  lcClass_congr (t := mulCocycle z t) (ht := hz.mul ht) h

theorem lcClass_inv {z u : TwistedConjugacy.Cocycle Γ M}
    {hz : IsLocallyConstant z.val} {hu : IsLocallyConstant u.val}
    (h : ∀ s, u.val s = (z.val s)⁻¹) : lcClass u hu = (lcClass z hz)⁻¹ :=
  lcClass_congr (t := invCocycle z) (ht := hz.inv) h

theorem lcClass_one {z : TwistedConjugacy.Cocycle Γ M} {hz : IsLocallyConstant z.val}
    (a : M) (h : ∀ s, z.val s = a * (s • a)⁻¹) : lcClass z hz = 1 := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨a, fun s => ?_⟩
  change 1 = a⁻¹ * z.val s * s • a
  rw [h, inv_mul_cancel_left, inv_mul_cancel]

end Classes

variable (F : Type) [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

section Local

variable (L : Type) [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
  {b b' : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} {c c' : LocalTorusH1 F L T}

theorem local_unique (h : IsLocalComponent F L T p j b c)
    (h' : IsLocalComponent F L T p j b c') : c = c' := by
  obtain ⟨z, hz, rfl, he⟩ := h
  obtain ⟨t, ht, rfl, he'⟩ := h'
  exact lcClass_congr fun s => (he s).trans (he' s).symm

theorem local_one (h : ∀ s, localPoint F L T p j (b (decompositionMonoidHom L j s)) = 1) :
    IsLocalComponent F L T p j b 1 :=
  ⟨⟨1, by intros; simp⟩, IsLocallyConstant.one, rfl, fun s => (h s).symm⟩

theorem local_mul (h : IsLocalComponent F L T p j b c)
    (h' : IsLocalComponent F L T p j b' c') : IsLocalComponent F L T p j (b * b') (c * c') := by
  obtain ⟨z, hz, rfl, he⟩ := h
  obtain ⟨t, ht, rfl, he'⟩ := h'
  refine ⟨mulCocycle z t, hz.mul ht, rfl, fun s => ?_⟩
  simp only [mulCocycle, Pi.mul_apply, map_mul, he, he']

theorem local_inv (h : IsLocalComponent F L T p j b c) :
    IsLocalComponent F L T p j b⁻¹ c⁻¹ := by
  obtain ⟨z, hz, rfl, he⟩ := h
  refine ⟨invCocycle z, hz.inv, rfl, fun s => ?_⟩
  simp only [invCocycle, Pi.inv_apply, map_inv, he]

end Local

theorem adelic_one : IsAdelicCocycle F T 1 :=
  ⟨IsLocallyConstant.one, fun _ _ => by simp⟩

theorem adelic_mul {b b' : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (h : IsAdelicCocycle F T b) (h' : IsAdelicCocycle F T b') :
    IsAdelicCocycle F T (b * b') := by
  refine ⟨h.1.mul h'.1, fun s t => ?_⟩
  simp only [Pi.mul_apply, h.2, h'.2, map_mul]
  ac_rfl

theorem adelic_inv {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (h : IsAdelicCocycle F T b) : IsAdelicCocycle F T b⁻¹ := by
  refine ⟨h.1.inv, fun s t => ?_⟩
  simp only [Pi.inv_apply, h.2, mul_inv, map_inv]

theorem reduction_one_of_coboundary {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (h : IsAdelicCocycle F T b)
    (a : OverAdeles F T.toGrp) (ha : ∀ s, b s = a * (TensorGaloisPoint.conjugate F (AlgebraicClosure F)
      (Adeles F) T.toGrp s a)⁻¹) : reduction F T b h = 1 := by
  unfold reduction
  apply lcClass_one (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range a)
  intro s
  rw [reduceCocycle_apply, ha, map_mul, map_inv]
  rfl

theorem reduction_mul {b b' : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (h : IsAdelicCocycle F T b) (h' : IsAdelicCocycle F T b') :
    reduction F T (b * b') (adelic_mul F T h h') = reduction F T b h * reduction F T b' h' := by
  unfold reduction
  apply lcClass_mul
  intro s
  simp only [reduceCocycle_apply, Pi.mul_apply, map_mul]

theorem reduction_inv {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (h : IsAdelicCocycle F T b) :
    reduction F T b⁻¹ (adelic_inv F T h) = (reduction F T b h)⁻¹ := by
  unfold reduction
  apply lcClass_inv
  intro s
  simp only [reduceCocycle_apply, Pi.inv_apply, map_inv]

abbrev FiniteFamily := ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T
abbrev RealFamily := ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T

/-- The three images of a single cocycle, in the finite components, real components,
and cohomology modulo diagonal points. -/
def graph : Subgroup (FiniteFamily F T × RealFamily F T × TorusAdeleH1 F T) where
  carrier := {x | ∃ b, ∃ h : IsAdelicCocycle F T b, (∀ v, IsFiniteComponent F T v b (x.1 v)) ∧
    (∀ w, IsRealComponent F T w b (x.2.1 w)) ∧ reduction F T b h = x.2.2}
  one_mem' := by
    refine ⟨1, adelic_one F T, fun v => local_one F T _ _ _ (fun _ => map_one _),
      fun w => local_one F T _ _ _ (fun _ => map_one _), ?_⟩
    exact reduction_one_of_coboundary F T _ 1 (by simp)
  mul_mem' := by
    rintro x y ⟨b, h, hf, hr, ha⟩ ⟨b', h', hf', hr', ha'⟩
    refine ⟨_, adelic_mul F T h h', fun v => local_mul F T _ _ _ (hf v) (hf' v),
      fun w => local_mul F T _ _ _ (hr w) (hr' w), ?_⟩
    rw [reduction_mul F T h h', ha, ha']
    rfl
  inv_mem' := by
    rintro x ⟨b, h, hf, hr, ha⟩
    refine ⟨_, adelic_inv F T h, fun v => local_inv F T _ _ _ (hf v),
      fun w => local_inv F T _ _ _ (hr w), ?_⟩
    rw [reduction_inv F T h, ha]
    rfl

theorem graph_trivial (hl : AdelicTorusLocalizationStatement) (hT : IsTorus T.toGrp)
    {a : TorusAdeleH1 F T} (h : (1, 1, a) ∈ graph F T) : a = 1 := by
  obtain ⟨b, hb, hf, hr, he⟩ := h
  obtain ⟨t, ht⟩ := (hl F T hT).2.1 b hb
    (fun v _ hv => local_unique F T _ _ _ hv (hf v))
    (fun w _ hw => local_unique F T _ _ _ hw (hr w))
  exact he.symm.trans (reduction_one_of_coboundary F T hb t ht)

theorem graph_unique (hl : AdelicTorusLocalizationStatement) (hT : IsTorus T.toGrp)
    {f : FiniteFamily F T} {r : RealFamily F T} {a a' : TorusAdeleH1 F T}
    (h : (f, r, a) ∈ graph F T) (h' : (f, r, a') ∈ graph F T) : a = a' := by
  apply mul_inv_eq_one.mp
  apply graph_trivial F T hl hT
  have t := (graph F T).mul_mem h ((graph F T).inv_mem h')
  change (f * f⁻¹, r * r⁻¹, a * a'⁻¹) ∈ graph F T at t
  rwa [mul_inv_cancel, mul_inv_cancel] at t

theorem graph_of_projection
    {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp} (hb : IsAdelicCocycle F T b)
    {f : FiniteFamily F T} {r : RealFamily F T}
    (hf : ∀ v, IsFiniteComponent F T v b (f v)) (hr : ∀ w, IsRealComponent F T w b (r w))
    {z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T)}
    {hz : IsLocallyConstant z.val}
    (he : ∀ s, QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (b s) = z.val s) :
    (f, r, lcClass z hz) ∈ graph F T :=
  ⟨b, hb, hf, hr, lcClass_congr (z := reduceCocycle F T b hb) (ht := hz)
    (hz := hb.1.comp (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range)) he⟩

private theorem prod_single_of_support {I : Type} [DecidableEq I] {M : I → Type}
    [∀ i, CommGroup (M i)] (S : Finset I) (f : ∀ i, M i) (hf : ∀ i ∉ S, f i = 1) :
    (∏ i ∈ S, Pi.mulSingle i (f i)) = f := by
  funext i
  rw [Finset.prod_apply]
  by_cases hi : i ∈ S
  · rw [Finset.prod_eq_single_of_mem i hi, Pi.mulSingle_eq_same]
    intro j _ hji
    exact Pi.mulSingle_eq_of_ne hji.symm _
  · rw [hf i hi]
    exact Finset.prod_eq_one fun j hj => Pi.mulSingle_eq_of_ne (by rintro rfl; contradiction) _

open scoped Classical in
theorem graph_product
    (S : Finset (HeightOneSpectrum (𝓞 F))) (f : FiniteFamily F T) (r : RealFamily F T)
    (hf : ∀ v ∉ S, f v = 1)
    (a : HeightOneSpectrum (𝓞 F) → TorusAdeleH1 F T)
    (b : {w : NumberField.InfinitePlace F // w.IsReal} → TorusAdeleH1 F T)
    (ha : ∀ v, (Pi.mulSingle v (f v), 1, a v) ∈ graph F T)
    (hb : ∀ w, (1, Pi.mulSingle w (r w), b w) ∈ graph F T) :
    (f, r, (∏ v ∈ S, a v) * ∏ᶠ w, b w) ∈ graph F T := by
  let _ := Fintype.ofFinite {w : NumberField.InfinitePlace F // w.IsReal}
  have h₁ := prod_mem (S := graph F T) (t := S) (f := fun v =>
    (Pi.mulSingle v (f v), (1 : RealFamily F T), a v)) (fun v _ => ha v)
  have h₂ := prod_mem (S := graph F T) (t := Finset.univ) (f := fun w =>
    ((1 : FiniteFamily F T), Pi.mulSingle w (r w), b w)) (fun w _ => hb w)
  rw [← prod_mk_prod, ← prod_mk_prod, Finset.prod_const_one, prod_single_of_support S f hf] at h₁
  rw [← prod_mk_prod, ← prod_mk_prod, Finset.prod_const_one, Finset.univ_prod_mulSingle] at h₂
  have h := (graph F T).mul_mem h₁ h₂
  change (f * 1, 1 * r, (∏ v ∈ S, a v) * ∏ w, b w) ∈ graph F T at h
  rw [mul_one, one_mul] at h
  rwa [finprod_eq_prod_of_fintype]

open scoped Classical in
/-- For a fixed character it suffices to realize each local value by a normalized
global witness supported at that place. -/
theorem assemble (hl : AdelicTorusLocalizationStatement) (hT : IsTorus T.toGrp)
    (e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ))
    (he : ∀ y κ v, e y (component (geometricAction F T) κ) = v ↔
      HasAdelicTorusValue F T y κ v)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (f : FiniteFamily F T) (r : RealFamily F T)
    (hf : ∀ v ∉ S, f v = 1)
    {y : TorusAdeleH1 F T} (hy : (f, r, y) ∈ graph F T) (κ : fixedDual (geometricAction F T))
    (u : HeightOneSpectrum (𝓞 F) → ℂˣ) (v : {w : NumberField.InfinitePlace F // w.IsReal} → ℂˣ)
    (hu : ∀ p, ∃ a, (Pi.mulSingle p (f p), 1, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ (u p))
    (hv : ∀ w, ∃ b, (1, Pi.mulSingle w (r w), b) ∈ graph F T ∧ HasAdelicTorusValue F T b κ (v w)) :
    e y (component (geometricAction F T) κ) = (∏ p ∈ S, u p) * ∏ᶠ w, v w := by
  choose a ha ea using hu
  choose b hb eb using hv
  let _ := Fintype.ofFinite {w : NumberField.InfinitePlace F // w.IsReal}
  have ha' (p) := (he (a p) κ (u p)).2 (ea p)
  have hb' (w) := (he (b w) κ (v w)).2 (eb w)
  rw [graph_unique F T hl hT hy (graph_product F T S f r hf a b ha hb)]
  simp only [finprod_eq_prod_of_fintype, map_mul, map_prod, MonoidHom.mul_apply,
    MonoidHom.finsetProd_apply, ha', hb']

end Langlands.Stabilization.Elliptic.TorusTransfer
