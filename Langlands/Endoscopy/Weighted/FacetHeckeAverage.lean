import Langlands.HarmonicAnalysis.HarishChandraSchwartz.DoubleCosetMeasure
import Langlands.Representation.Hecke.DoubleCoset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Averaging three Hecke operators over a single orbit

A normalized double-coset integral can be computed on a compact open subgroup if
it acts transitively on the relevant right cosets. We apply this to the last of
three operators, moving the factors from the first two into the last integral.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.HeckeAverage

open MeasureTheory DoubleCoset Langlands.HarishChandraSchwartz Langlands.Hecke.TestFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {A K L : Subgroup G}

private theorem shift (hL : IsOpen (L : Set G)) (c i : G) (hi : i ∈ L) (f : G → ℝ) :
    (∫ z in doubleCoset c L L, f (i * z) ∂μ) = ∫ z in doubleCoset c L L, f z ∂μ := by
  let U : OpenSubgroup G := ⟨L, hL⟩
  have hm : MeasurableSet (doubleCoset c L L) := (isOpen_doubleCosetSet U c).measurableSet
  have e : (i * ·) ⁻¹' doubleCoset c L L = doubleCoset c L L :=
    Set.ext (mul_mem_doubleCosetSet_left U c ⟨i, hi⟩)
  have h := (measurePreserving_mul_left μ i).restrict_preimage hm
  rw [e] at h
  exact h.integral_comp (measurableEmbedding_mulLeft i) f

private theorem mass (hL : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) (g : G)
    {q : ℝ} (hq : ((L.map (MulAut.conj g).toMonoidHom).relIndex L : ℝ) = q) :
    q ≠ 0 ∧ μ.real (doubleCoset g L L) = q * μ.real L := by
  rw [Subgroup.map_equiv_eq_comap_symm'] at hq
  change (doubleCosetIndex L g : ℝ) = q at hq
  have ho : IsOpen (conjSubgroup g L : Set G) := by
    change IsOpen ((fun x => (MulAut.conj g).symm x) ⁻¹' (L : Set G))
    apply hL.preimage
    simp only [MulAut.conj_symm_apply]
    fun_prop
  let : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  have := Subgroup.quotient_finite_of_isOpen ((conjSubgroup g L).subgroupOf L)
    (Subgroup.subgroupOf_isOpen L _ ho)
  have hn : doubleCosetIndex L g ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← hq]
  refine ⟨Nat.cast_ne_zero.mpr hn, ?_⟩
  rw [measureReal_def, measure_doubleCoset μ L hL.measurableSet g hn,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]

variable [T2Space G] [SecondCountableTopology G] [SFinite μ] [μ.IsMulRightInvariant]

/-- The image of probability measure on `L c L` modulo `K` is the image of
probability measure on `A` by `k ↦ c k K` provided `c A c⁻¹ ≤ L` and `L c ⊆ c A K`. -/
private theorem orbit (hA : IsOpen (A : Set G)) (hAc : IsCompact (A : Set G))
    (hL : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) (hLK : L ≤ K) (c : G)
    (hsub : ∀ k ∈ A, c * k * c⁻¹ ∈ L) (horb : ∀ i ∈ L, ∃ k ∈ A, ∃ z ∈ K, i * c = c * k * z)
    (f : G → ℝ) (hf : Continuous f) (hK : ∀ g, ∀ k ∈ K, f (g * k) = f g) :
    (∫ z in doubleCoset c L L, f z ∂μ) =
      μ.real (doubleCoset c L L) * ((∫ k in (A : Set G), f (c * k) ∂μ) / μ.real A) := by
  let U : OpenSubgroup G := ⟨L, hL⟩
  let D := doubleCoset c L L
  have hm : MeasurableSet D := (isOpen_doubleCosetSet U c).measurableSet
  have hc : IsCompact D := isCompact_doubleCosetSet U hLc c
  have hpos : μ.real A ≠ 0 := (ENNReal.toReal_pos
    (hA.measure_pos μ ⟨1, A.one_mem⟩).ne' hAc.measure_ne_top).ne'
  let F (k z : G) := f (c * k * c⁻¹ * z)
  have hF : Integrable (Function.uncurry F) ((μ.restrict A).prod (μ.restrict D)) := by
    rw [Measure.prod_restrict]
    have h : Continuous (Function.uncurry F) := by
      change Continuous (fun p : G × G => f (c * p.1 * c⁻¹ * p.2))
      fun_prop
    exact h.continuousOn.integrableOn_compact (hAc.prod hc)
  have hleft (k) (hk : k ∈ A) : (∫ z in D, F k z ∂μ) = ∫ z in D, f z ∂μ :=
    shift μ hL c _ (hsub k hk) f
  have hright (z) (hz : z ∈ D) :
      (∫ k in (A : Set G), F k z ∂μ) = ∫ k in (A : Set G), f (c * k) ∂μ := by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_doubleCoset.mp hz
    obtain ⟨k₀, hk₀, v, hv, he⟩ := horb i hi
    have heq : (fun k => F k (i * c * j)) = fun k => f (c * (k * k₀)) := by
      funext k
      unfold F
      rw [he, show c * k * c⁻¹ * (c * k₀ * v * j) = c * (k * k₀) * (v * j) by
        simp only [mul_assoc, inv_mul_cancel_left],
        hK _ _ (K.mul_mem hv (hLK hj))]
    have hp : (· * k₀) ⁻¹' (A : Set G) = A := Set.ext fun _ => A.mul_mem_cancel_right hk₀
    have h := (measurePreserving_mul_right μ k₀).restrict_preimage hA.measurableSet
    rw [hp] at h
    rw [heq]
    exact h.integral_comp (measurableEmbedding_mulRight k₀) (fun k => f (c * k))
  have he : μ.real A * (∫ z in D, f z ∂μ) = μ.real D * (∫ k in (A : Set G), f (c * k) ∂μ) := by
    have e := integral_integral_swap (f := F) hF
    rw [setIntegral_congr_fun (g := fun _ => ∫ z in D, f z ∂μ) hA.measurableSet
          (fun k hk => hleft k hk),
        setIntegral_congr_fun (g := fun _ => ∫ k in (A : Set G), f (c * k) ∂μ) hm
          (fun z hz => hright z hz), setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul] at e
    exact e
  rw [← mul_div_assoc, eq_div_iff hpos, mul_comm]
  exact he

omit [T2Space G] [SecondCountableTopology G] [SFinite μ] [μ.IsMulRightInvariant] in
/-- Moving both outside factors into `L c L` makes its integral constant on
`L a L × L b L`. This also allows a prescribed pair of intermediate factors. -/
private theorem inner (hL : IsOpen (L : Set G)) (a b c : G) (f : G → ℝ)
    (ha : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (i * (a * x)) = f (a * (j * x)))
    (hb : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (a * (i * (b * x))) = f (a * (b * (j * x))))
    {x y : G} (hx : x ∈ doubleCoset a L L) (hy : y ∈ doubleCoset b L L) :
    (∫ z in doubleCoset c L L, f (x * (y * z)) ∂μ) =
      ∫ z in doubleCoset c L L, f (a * (b * z)) ∂μ := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_doubleCoset.mp hy
  obtain ⟨r, hr, er⟩ := ha i hi
  obtain ⟨s, hs, es⟩ := hb (r * (j * p)) (L.mul_mem hr (L.mul_mem hj hp))
  have he (z : G) : f (i * a * j * (p * b * q * z)) = f (a * (b * (s * q * z))) := by
    simp only [mul_assoc, er]
    simpa only [mul_assoc] using es (q * z)
  simp_rw [he]
  exact shift μ hL c (s * q) (L.mul_mem hs hq) (fun z => f (a * (b * z)))

/-- The normalized action of a product of three Hecke operators on a right
`K`-invariant test, evaluated at one. The three scalars are the indices
`[L : L ∩ g L g⁻¹]` in the order of the product. -/
theorem triple (hA : IsOpen (A : Set G)) (hAc : IsCompact (A : Set G))
    (hKc : IsCompact (K : Set G)) (hLK : L ≤ K) (a b c : G)
    {u v w : ℝ}
    (hu : ((L.map (MulAut.conj a).toMonoidHom).relIndex L : ℝ) = u)
    (hv : ((L.map (MulAut.conj b).toMonoidHom).relIndex L : ℝ) = v)
    (hw : ((L.map (MulAut.conj c).toMonoidHom).relIndex L : ℝ) = w)
    (f : G → ℝ) (hf : Continuous f) (hK : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (ha : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (i * (a * x)) = f (a * (j * x)))
    (hb : ∀ i ∈ L, ∃ j ∈ L, ∀ x, f (a * (i * (b * x))) = f (a * (b * (j * x))))
    (hsub : ∀ k ∈ A, c * k * c⁻¹ ∈ L) (horb : ∀ i ∈ L, ∃ k ∈ A, ∃ z ∈ K, i * c = c * k * z)
    {y₀ z₀ : G} (hy₀ : y₀ ∈ L) (hz₀ : z₀ ∈ L) :
    (∫ k in (A : Set G), f (a * (y₀ * (b * (z₀ * (c * k))))) ∂μ) / μ.real A =
      (u * v * w)⁻¹ * ((μ.real L)⁻¹ * ∫ x in doubleCoset a L L,
        (μ.real L)⁻¹ * ∫ y in doubleCoset b L L,
          (μ.real L)⁻¹ * ∫ z in doubleCoset c L L, f (x * (y * z)) ∂μ ∂μ ∂μ) := by
  have hL : IsOpen (L : Set G) := by
    have e : A.map (MulAut.conj c).toMonoidHom ≤ L := by
      rintro _ ⟨k, hk, rfl⟩
      exact hsub k hk
    apply Subgroup.isOpen_mono e
    rw [Subgroup.map_equiv_eq_comap_symm']
    change IsOpen ((fun x => (MulAut.conj c).symm x) ⁻¹' (A : Set G))
    apply hA.preimage
    simp only [MulAut.conj_symm_apply]
    fun_prop
  have hLc := hKc.of_isClosed_subset (L.isClosed_of_isOpen hL) hLK
  have hn : μ.real L ≠ 0 := (ENNReal.toReal_pos
    (hL.measure_pos μ ⟨1, L.one_mem⟩).ne' hLc.measure_ne_top).ne'
  obtain ⟨nu, eu⟩ := mass μ hL hLc a hu
  obtain ⟨nv, ev⟩ := mass μ hL hLc b hv
  obtain ⟨nw, ew⟩ := mass μ hL hLc c hw
  have hm (g : G) : MeasurableSet (doubleCoset g L L) :=
    (isOpen_doubleCosetSet (⟨L, hL⟩ : OpenSubgroup G) g).measurableSet
  let F (z : G) := f (a * (y₀ * (b * (z₀ * z))))
  let P := (∫ k in (A : Set G), F (c * k) ∂μ) / μ.real A
  have eF : (∫ z in doubleCoset c L L, F z ∂μ) = μ.real (doubleCoset c L L) * P := by
    refine orbit μ hA hAc hL hLc hLK c hsub horb F ?_ ?_
    · unfold F
      fun_prop
    · intro g k hk
      simpa only [F, mul_assoc] using hK (a * (y₀ * (b * (z₀ * g)))) k hk
  have h₀ : a * y₀ ∈ doubleCoset a L L := mem_doubleCoset.mpr ⟨1, L.one_mem, y₀, hy₀, by simp⟩
  have h₁ : b * z₀ ∈ doubleCoset b L L := mem_doubleCoset.mpr ⟨1, L.one_mem, z₀, hz₀, by simp⟩
  have e₀ := inner μ hL a b c f ha hb h₀ h₁
  simp only [mul_assoc] at e₀
  have hc (x) (hx : x ∈ doubleCoset a L L) (y) (hy : y ∈ doubleCoset b L L) :
      (μ.real L)⁻¹ * (∫ z in doubleCoset c L L, f (x * (y * z)) ∂μ) = w * P := by
    rw [inner μ hL a b c f ha hb hx hy, ← e₀]
    change (μ.real L)⁻¹ * (∫ z in doubleCoset c L L, F z ∂μ) = _
    rw [eF, ew, mul_comm w, mul_assoc, inv_mul_cancel_left₀ hn]
  have hb' (x) (hx : x ∈ doubleCoset a L L) :
      (μ.real L)⁻¹ * (∫ y in doubleCoset b L L,
        (μ.real L)⁻¹ * (∫ z in doubleCoset c L L, f (x * (y * z)) ∂μ) ∂μ) = v * (w * P) := by
    rw [setIntegral_congr_fun (g := fun _ => w * P) (hm b) (fun y hy => hc x hx y hy),
      setIntegral_const, smul_eq_mul, ev, mul_comm v, mul_assoc, inv_mul_cancel_left₀ hn]
  rw [setIntegral_congr_fun (g := fun _ => v * (w * P)) (hm a) (fun x hx => hb' x hx),
    setIntegral_const, smul_eq_mul, eu]
  change P = _
  rw [show u * μ.real L * (v * (w * P)) = μ.real L * (u * v * w * P) by ring,
    inv_mul_cancel_left₀ hn, inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero nu nv) nw)]

end Langlands.Endoscopy.Weighted.Facet.HeckeAverage
