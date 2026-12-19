import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonStatement
import Langlands.Endoscopy.GenericIntertwining.JacquetComparisonProof
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Proof of the open-cell comparison of Jacquet functionals

A section of the induced representation of `π' 0` supported on
`P long⁻¹ N₀`, for a compact open subgroup `N₀` of the integration domain on
which `χ` is trivial, takes the value `v'` at `long⁻¹`. Its flat lifts along
both lines have the constant Jacquet integral `vol(N₀) ω'(v')`, and the
single-section comparison `jacquetComparison` concludes.
-/

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory Topology Pointwise

universe u v v'

namespace OpenCell

section Flat

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Covariance of a section of a normalized induced representation. -/
theorem eval_mul (D : Parabolic G) (π : Representation ℂ D.M V) (f : D.sections π)
    (p : D.P) (x : G) :
    D.eval π f (p * x) =
      twist D.half.toMonoidHom (π.comp D.split.projection) p (D.eval π f x) :=
  f.1.2 p x

/-- Along a flat family, a value that vanishes at parameter zero vanishes for
every parameter. -/
theorem flat_eval_eq_zero {D : Parabolic G} {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {f : ∀ z, D.sections (π z)} (hf : Flat D K π f)
    (hiw : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {x : G} (hx : D.eval (π 0) (f 0) x = 0) (z : ℂ) : D.eval (π z) (f z) x = 0 := by
  obtain ⟨p, k, rfl⟩ := hiw x
  have h1 : D.eval (π 0) (f 0) k = 0 := by
    have := eval_mul D (π 0) (f 0) p⁻¹ (p.val * k.val)
    rw [hx, map_zero] at this
    rw [← this]
    congr 1
    simp
  rw [eval_mul D (π z) (f z) p k, hf z k k.2, h1, map_zero]

end Flat

section Cell

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (P N : Subgroup G) (long : G)

/-- The cell map `(p, n) ↦ p * long⁻¹ * n`. -/
def cellMap (q : P × N) : G := (q.1 : G) * long⁻¹ * (q.2 : G)

variable (σ : Representation ℂ P V) (v : V) (N₀ : Set N)

open Classical in
/-- The function on `G` supported on `P long⁻¹ N₀` with value `σ p v` at
`p * long⁻¹ * n`. -/
noncomputable def cellFun (x : G) : V :=
  if h : ∃ q : P × N, cellMap P N long q = x ∧ q.2 ∈ N₀ then σ h.choose.1 v else 0

variable {P N long σ v N₀}

open Classical in
theorem cellFun_cellMap (hinj : Function.Injective (cellMap P N long)) (p : P) (n : N) :
    cellFun P N long σ v N₀ (cellMap P N long (p, n)) = if n ∈ N₀ then σ p v else 0 := by
  classical
  unfold cellFun
  by_cases hn : n ∈ N₀
  · have h : ∃ q : P × N, cellMap P N long q = cellMap P N long (p, n) ∧ q.2 ∈ N₀ :=
      ⟨(p, n), rfl, hn⟩
    rw [dite_eq_left h, ite_eq_left hn, hinj h.choose_spec.1]
  · rw [ite_eq_right hn, dite_eq_right]
    rintro ⟨q, hq, hq2⟩
    rw [hinj hq] at hq2
    exact hn hq2

theorem cellFun_of_not_mem {x : G} (hx : x ∉ cellMap P N long '' (Set.univ ×ˢ N₀)) :
    cellFun P N long σ v N₀ x = 0 := by
  classical
  unfold cellFun
  rw [dite_eq_right]
  rintro ⟨q, hq, hq2⟩
  exact hx ⟨q, ⟨trivial, hq2⟩, hq⟩

theorem cellFun_mul (hinj : Function.Injective (cellMap P N long)) (p' : P) (x : G) :
    cellFun P N long σ v N₀ ((p' : G) * x) = σ p' (cellFun P N long σ v N₀ x) := by
  classical
  by_cases h : ∃ q : P × N, cellMap P N long q = x ∧ q.2 ∈ N₀
  · obtain ⟨⟨p, n⟩, rfl, hn⟩ := h
    have hx : (p' : G) * cellMap P N long (p, n) = cellMap P N long (p' * p, n) := by
      simp [cellMap, mul_assoc]
    rw [hx, cellFun_cellMap hinj, cellFun_cellMap hinj, ite_eq_left hn, ite_eq_left hn, map_mul,
      Module.End.mul_apply]
  · have h' : ¬ ∃ q : P × N, cellMap P N long q = (p' : G) * x ∧ q.2 ∈ N₀ := by
      rintro ⟨⟨p, n⟩, hq, hn⟩
      refine h ⟨(p'⁻¹ * p, n), ?_, hn⟩
      have hx : x = ((p'⁻¹ : P) : G) * ((p' : G) * x) := by simp
      rw [hx, ← hq]
      simp [cellMap, mul_assoc]
    unfold cellFun
    rw [dite_eq_right h, dite_eq_right h', map_zero]

variable [TopologicalSpace G] [NonarchimedeanGroup G]

/-- An open neighbourhood of `x` contains `x * O` for an open subgroup `O`. -/
theorem exists_openSubgroup_mul_subset {W : Set G} (hW : IsOpen W) {x : G} (hx : x ∈ W) :
    ∃ O : OpenSubgroup G, ∀ k ∈ O, x * k ∈ W := by
  have hpre : ((fun k => x * k) ⁻¹' W) ∈ 𝓝 (1 : G) :=
    (hW.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hx)
  obtain ⟨O, hO⟩ := NonarchimedeanGroup.is_nonarchimedean _ hpre
  exact ⟨O, fun k hk => hO hk⟩

theorem cellFun_locally_constant (hemb : IsOpenEmbedding (cellMap P N long))
    (hT : IsClosed (cellMap P N long '' (Set.univ ×ˢ N₀))) (hN₀ : IsOpen N₀)
    (hv : ∃ H : OpenSubgroup P, ∀ h : H, σ h v = v) (x : G) :
    ∃ O : OpenSubgroup G, ∀ k ∈ O,
      cellFun P N long σ v N₀ (x * k) = cellFun P N long σ v N₀ x := by
  by_cases hx : x ∈ cellMap P N long '' (Set.univ ×ˢ N₀)
  · obtain ⟨⟨p, n⟩, ⟨-, hn⟩, rfl⟩ := hx
    obtain ⟨H, hH⟩ := hv
    let W : Set G := cellMap P N long '' ({p' : P | p⁻¹ * p' ∈ (H : Set P)} ×ˢ N₀)
    have hWo : IsOpen W := by
      refine hemb.isOpenMap _ (IsOpen.prod ?_ hN₀)
      exact H.isOpen.preimage (continuous_const.mul continuous_id)
    have hxW : cellMap P N long (p, n) ∈ W :=
      ⟨(p, n), ⟨by simp, hn⟩, rfl⟩
    obtain ⟨O, hO⟩ := exists_openSubgroup_mul_subset hWo hxW
    refine ⟨O, fun k hk => ?_⟩
    obtain ⟨⟨p', n'⟩, ⟨hp', hn'⟩, hq⟩ := hO k hk
    rw [← hq, cellFun_cellMap hemb.injective, cellFun_cellMap hemb.injective, ite_eq_left hn',
      ite_eq_left hn]
    have hp'' : p' = p * (p⁻¹ * p') := by group
    rw [hp'', map_mul, Module.End.mul_apply, hH ⟨_, hp'⟩]
  · obtain ⟨O, hO⟩ := exists_openSubgroup_mul_subset hT.isOpen_compl hx
    exact ⟨O, fun k hk => by rw [cellFun_of_not_mem (hO k hk), cellFun_of_not_mem hx]⟩

end Cell

section Uniform

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A covariant function that is locally constant on the right is uniformly
so when `G = P K` with `K` compact. -/
theorem exists_uniform {P K : Subgroup G} (σ : Representation ℂ P V) {F : G → V}
    (hcov : ∀ (p : P) (x : G), F ((p : G) * x) = σ p (F x))
    (hK : IsCompact (K : Set G)) (hiw : ∀ g : G, ∃ (p : P) (k : K), g = p.val * k.val)
    (hloc : ∀ x, ∃ O : OpenSubgroup G, ∀ k ∈ O, F (x * k) = F x) :
    ∃ O : OpenSubgroup G, ∀ (k : O) (x : G), F (x * k) = F x := by
  classical
  choose O hO using hloc
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun g => {y | g⁻¹ * y ∈ (O g : Set G)})
    (fun g _ => ((O g).isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp))
  refine ⟨t.inf O, fun k x => ?_⟩
  obtain ⟨p, k', rfl⟩ := hiw x
  rw [mul_assoc, hcov, hcov]
  congr 1
  obtain ⟨g, hg, hk'⟩ := Set.mem_iUnion₂.mp (ht k'.2)
  have hkO : (k : G) ∈ O g := IsConcreteLE.le_iff.1 (Finset.inf_le (f := O) hg) k.2
  have hk'O : g⁻¹ * (k' : G) ∈ O g := hk'
  have e1 : F ((k' : G) * k) = F g := by
    have := hO g (g⁻¹ * (k' : G) * k) (mul_mem hk'O hkO)
    rw [← this]
    congr 1
    group
  have e2 : F (k' : G) = F g := by
    have := hO g (g⁻¹ * (k' : G)) hk'O
    rw [← this]
    congr 1
    group
  rw [e1, e2]

end Uniform

section Integral

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ} {D : Parabolic G}
  {K : Subgroup G} {π : ℂ → Representation ℂ D.M V} {f : ∀ z, D.sections (π z)}

open Classical in
/-- The Jacquet integrand of a flat lift of a section supported in the open
cell is the indicator of `N₀` times `ω w`. -/
theorem integrand_eq (hf : Flat D K π f)
    (hiw : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {N₀ : Set c.domain} (hN₀K : ∀ n ∈ N₀, c.long⁻¹ * (n : G) ∈ K)
    (hN₀χ : ∀ n ∈ N₀, χ (Subgroup.inclusion c.le n) = 1) (w : V)
    (h0 : ∀ n : c.domain,
      D.eval (π 0) (f 0) (c.long⁻¹ * n) = if n ∈ N₀ then w else 0)
    (ω : Module.Dual ℂ V) (z : ℂ) :
    c.integrand χ D (π z) ω (f z) = N₀.indicator (fun _ => ω w) := by
  classical
  funext n
  simp only [JacquetCell.integrand, Set.indicator]
  by_cases hn : n ∈ N₀
  · rw [hf z _ (hN₀K n hn), h0, ite_eq_left hn, ite_eq_left hn, hN₀χ n hn]
    simp
  · rw [flat_eval_eq_zero hf hiw (by rw [h0, ite_eq_right hn]) z, ite_eq_right hn]
    simp

open Classical in
theorem hasIntegral (hf : Flat D K π f)
    (hiw : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {N₀ : Set c.domain} (hN₀K : ∀ n ∈ N₀, c.long⁻¹ * (n : G) ∈ K)
    (hN₀χ : ∀ n ∈ N₀, χ (Subgroup.inclusion c.le n) = 1) (w : V)
    (h0 : ∀ n : c.domain,
      D.eval (π 0) (f 0) (c.long⁻¹ * n) = if n ∈ N₀ then w else 0)
    (hmeas : MeasurableSet N₀) (hfin : c.μ N₀ ≠ ⊤)
    (ω : Module.Dual ℂ V) (z : ℂ) :
    c.HasIntegral χ D (π z) ω (f z) (c.μ.real N₀ • ω w) := by
  rw [JacquetCell.HasIntegral, integrand_eq hf hiw hN₀K hN₀χ w h0 ω z]
  exact ⟨(integrable_indicator_iff hmeas).2 (integrableOn_const hfin),
    integral_indicator_const _ hmeas⟩

end Integral

end OpenCell

open OpenCell in
/-- Jacquet functionals at zero correspond under a Levi equivalence matching
the Levi functionals, given the open-cell geometry. -/
theorem openCellComparison : OpenCellComparisonStatement.{u, v, v'} := by
  intro G _ _ _ _ _ _ V _ _ V' _ _ U c χ D K K' π π' ω ω' Ω Ω' S A S' A' e
    h h' hdim hP hdom hcell hlong hlong' hχ hsm hω hω'
  classical
  have := c.haar
  -- The compact open subgroup `N₀` of the integration domain.
  let N₀ : Subgroup c.domain :=
    ((K ⊓ K').subgroupOf c.domain) ⊓ (χ.comp (Subgroup.inclusion c.le)).ker
  have hKK' : IsOpen ((K ⊓ K' : Subgroup G) : Set G) := h.isOpen.inter h'.isOpen
  have hN₀open : IsOpen (N₀ : Set c.domain) :=
    (hKK'.preimage continuous_subtype_val).inter hχ
  have hN₀cpt : IsCompact (N₀ : Set c.domain) := by
    have hcl : IsClosed (N₀ : Set c.domain) :=
      (⟨N₀, hN₀open⟩ : OpenSubgroup c.domain).isClosed
    have hKc : IsCompact (((↑) : c.domain → G) ⁻¹' (K : Set G)) :=
      hdom.isClosedEmbedding_subtypeVal.isCompact_preimage h.compact
    exact hKc.of_isClosed_subset hcl (fun n hn => hn.1.1)
  have hN₀K : ∀ n ∈ (N₀ : Set c.domain), c.long⁻¹ * (n : G) ∈ K :=
    fun n hn => mul_mem (inv_mem hlong) hn.1.1
  have hN₀K' : ∀ n ∈ (N₀ : Set c.domain), c.long⁻¹ * (n : G) ∈ K' :=
    fun n hn => mul_mem (inv_mem hlong') hn.1.2
  have hN₀χ : ∀ n ∈ (N₀ : Set c.domain), χ (Subgroup.inclusion c.le n) = 1 :=
    fun n hn => hn.2
  have hmeas : MeasurableSet (N₀ : Set c.domain) := hN₀open.measurableSet
  have hfin : c.μ (N₀ : Set c.domain) ≠ ⊤ := hN₀cpt.measure_lt_top.ne
  have hpos : c.μ.real (N₀ : Set c.domain) ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hN₀open.measure_ne_zero c.μ ⟨1, N₀.one_mem⟩, hfin⟩
  -- A vector with nonzero functional value, fixed by an open subgroup of `P`.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V', ω' v₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hω' (LinearMap.ext hcon)
  let σ' := twist D.half.toMonoidHom ((π' 0).comp D.split.projection)
  have hfix : ∃ H : OpenSubgroup D.P, ∀ p : H, σ' p v₀ = v₀ := by
    obtain ⟨H₁, hH₁⟩ := hsm v₀
    let H₂ : OpenSubgroup D.P := ⟨D.half.toMonoidHom.ker, D.half.isOpen_ker⟩
    refine ⟨H₁ ⊓ H₂, fun p => ?_⟩
    have hp1 : ((π' 0).comp D.split.projection) p v₀ = v₀ :=
      (Representation.mem_invariants _ _).mp hH₁ ⟨p, p.2.1⟩
    have hp2 : D.half.toMonoidHom p = 1 := p.2.2
    change ((D.half.toMonoidHom p : ℂˣ) : ℂ) • ((π' 0).comp D.split.projection) p v₀ = v₀
    rw [hp2, hp1, Units.val_one, one_smul]
  -- The cell section of the induced representation of `π' 0`.
  have hT : IsClosed (cellMap D.P c.domain c.long '' (Set.univ ×ˢ (N₀ : Set c.domain))) := by
    have heq : cellMap D.P c.domain c.long '' (Set.univ ×ˢ (N₀ : Set c.domain)) =
        (D.P : Set G) * ((fun n : c.domain => c.long⁻¹ * (n : G)) '' (N₀ : Set c.domain)) := by
      ext y
      constructor
      · rintro ⟨⟨p, n⟩, ⟨-, hn⟩, rfl⟩
        exact ⟨p, p.2, _, ⟨n, hn, rfl⟩, by simp [cellMap, mul_assoc]⟩
      · rintro ⟨a, ha, b, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨(⟨a, ha⟩, n), ⟨trivial, hn⟩, by simp [cellMap, mul_assoc]⟩
    rw [heq]
    exact hP.mul_right_of_isCompact
      (hN₀cpt.image (continuous_const.mul continuous_subtype_val))
  have hemb : IsOpenEmbedding (cellMap D.P c.domain c.long) := hcell
  obtain ⟨O, hO⟩ := exists_uniform σ' (F := cellFun D.P c.domain c.long σ' v₀ N₀)
    (cellFun_mul hemb.injective) h'.compact h'.iwasawa
    (cellFun_locally_constant hemb hT hN₀open hfix)
  let f₀ : D.sections (π' 0) :=
    Induction.smoothFunctionOf D.P σ' (cellFun D.P c.domain c.long σ' v₀ N₀)
      (cellFun_mul hemb.injective) O hO
  have hf₀ : ∀ n : c.domain, D.eval (π' 0) f₀ (c.long⁻¹ * n) =
      if n ∈ (N₀ : Set c.domain) then v₀ else 0 := by
    intro n
    have := cellFun_cellMap (σ := σ') (v := v₀) (N₀ := (N₀ : Set c.domain))
      hemb.injective 1 n
    simp only [cellMap, OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at this
    exact this
  -- Flat lifts along both lines.
  obtain ⟨f', hf', hf'0⟩ := h'.lifts f₀
  obtain ⟨f, hf, hf0⟩ := h.lifts (D.map e f₀)
  have h0' : ∀ n : c.domain, D.eval (π' 0) (f' 0) (c.long⁻¹ * n) =
      if n ∈ (N₀ : Set c.domain) then v₀ else 0 := by
    rw [hf'0]; exact hf₀
  have h0 : ∀ n : c.domain, D.eval (π 0) (f 0) (c.long⁻¹ * n) =
      if n ∈ (N₀ : Set c.domain) then e v₀ else 0 := by
    intro n
    rw [hf0, Parabolic.map_eval, hf₀]
    split_ifs <;> simp
  have hωe : ω (e v₀) = ω' v₀ := by
    have := congrArg (fun φ : Module.Dual ℂ V' => φ v₀) hω
    simpa using this
  exact jacquetComparison c χ D K K' π π' ω ω' Ω Ω' S A S' A' e f f'
    (fun _ => c.μ.real (N₀ : Set c.domain) • ω (e v₀))
    (fun _ => c.μ.real (N₀ : Set c.domain) • ω' v₀) h h' hdim hf hf'
    (by rw [hf0, hf'0]) analyticOnNhd_const analyticOnNhd_const
    (fun z _ => hasIntegral hf h.iwasawa hN₀K hN₀χ (e v₀) h0 hmeas hfin ω z)
    (fun z _ => hasIntegral hf' h'.iwasawa hN₀K' hN₀χ v₀ h0' hmeas hfin ω' z)
    (by rw [hωe]) (smul_ne_zero hpos hv₀)

end Langlands.Endoscopy.GenericIntertwining
