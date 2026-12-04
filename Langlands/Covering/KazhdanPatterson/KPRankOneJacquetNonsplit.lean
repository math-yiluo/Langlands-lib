import Langlands.Covering.KazhdanPatterson.KPRankOneCell
import Langlands.Covering.KazhdanPatterson.KPLeviHaar
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Group.GL.MirabolicTailConullProof
import Langlands.AllField.HarmonicAnalysis.PadicLatticeTopology
import Langlands.Representation.Induction.CompactLocalSection
import Langlands.AllField.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.AllField.Group.GL.NormalizedCharacter
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.Representation.Induction.OpenCellCentralDifference
import Mathlib.LinearAlgebra.Trace

/-! # Non-split rank-one Jacquet modules of genuine principal series

For the covered Levi `M̃_t` of a simple root `t` in a cover of `GL_r` with a Kazhdan–Patterson
torus cocycle, the Jacquet module along the covered Borel subgroup of a principal series
`i^{t}_∅ τ` is not semisimple for the centre of the covered torus when the root character of `τ`
at `t` is trivial: a power section with a uniformizer ratio does not act by a scalar. The proof
instantiates `Langlands.Induction.OpenCell.exists_centralDifference_not_mem_ker` along the big
cell `w u(x) = u(-1/x) h(x) ū(1/x)`, and evaluates the trace of the torus factor `h(x)` by the
Heisenberg vanishing of traces off the centre. -/

noncomputable section

open scoped NNReal
open Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u uW

section Trace

variable {G : Type*} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- If conjugation by `g` multiplies `h` by an element acting by a scalar `c ≠ 1`, the trace
of `h` vanishes. -/
theorem trace_eq_zero_of_conj_eq_mul (ρ : Representation ℂ G W) (g h z : G) (c : ℂ)
    (hz : ρ z = c • LinearMap.id) (hc : c ≠ 1) (hconj : g * h * g⁻¹ = z * h) :
    LinearMap.trace ℂ W (ρ h) = 0 := by
  have h1 : LinearMap.trace ℂ W (ρ (g * h * g⁻¹)) = LinearMap.trace ℂ W (ρ h) := by
    have e1 : ρ (g * h * g⁻¹) = ρ (g * h) * ρ g⁻¹ := ρ.map_mul _ _
    have e2 : ρ g⁻¹ * ρ (g * h) = ρ h := by
      rw [← ρ.map_mul, inv_mul_cancel_left]
    rw [e1, LinearMap.trace_mul_comm, e2]
  have h2 : LinearMap.trace ℂ W (ρ (z * h)) = c * LinearMap.trace ℂ W (ρ h) := by
    rw [ρ.map_mul, hz, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.map_smul, smul_eq_mul]
  rw [hconj, h2] at h1
  have h3 : (c - 1) * LinearMap.trace ℂ W (ρ h) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hc)

end Trace

section TestVectors

open Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] (P : Subgroup G)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  (ψ : Representation ℂ P W)

/-- A smooth finite-dimensional representation of `P` is trivial on `P ∩ K` for some compact
open subgroup `K` of the ambient group. -/
theorem exists_compactOpen_trivial (hψ : IsSmooth ψ) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ p : P, (p : G) ∈ K → ψ p = LinearMap.id := by
  classical
  let b := Module.finBasis ℂ W
  choose H hH using fun i => hψ (b i)
  let H0 : OpenSubgroup P := Finset.univ.inf H
  obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.mp H0.isOpen
  have h1 : (1 : G) ∈ O := by
    have : (1 : P) ∈ (Subtype.val ⁻¹' O : Set P) := by rw [hOH]; exact H0.one_mem
    exact this
  obtain ⟨K, hK, hKO⟩ := Langlands.compactOpenSubgroupBasis G O (hO.mem_nhds h1)
  refine ⟨K, hK, fun p hp => ?_⟩
  have hpH : p ∈ H0 := by
    have : p ∈ (Subtype.val ⁻¹' O : Set P) := hKO hp
    rwa [hOH] at this
  apply b.ext
  intro i
  have hpi : p ∈ H i := (Finset.inf_le (Finset.mem_univ i) : H0 ≤ H i) hpH
  exact (Representation.mem_invariants _ _).mp (hH i) ⟨p, hpi⟩

/-- Test vectors along a cell: if `g x = b(x) k(x)` with `k(x)` eventually in every open
subgroup, then for every `v` there is an induced function with value `v` at `1` and value
`ψ(b(x)) v` at `g x` outside a fixed compact set. -/
theorem exists_cell_testVectors (hψ : IsSmooth ψ) {F : Type*} [TopologicalSpace F]
    (g : F → G) (bOf : F → P) (k : F → G)
    (hk : ∀ K : OpenSubgroup G, ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, g x = (bOf x : G) * k x ∧ k x ∈ K) :
    ∃ C₀ : Set F, IsCompact C₀ ∧ ∀ v : W, ∃ f : SmoothFunctions P ψ,
      eval P ψ f 1 = v ∧ ∀ x ∉ C₀, eval P ψ f (g x) = ψ (bOf x) v := by
  obtain ⟨K, hK, hKψ⟩ := exists_compactOpen_trivial P ψ hψ
  obtain ⟨C, hC, hCk⟩ := hk K
  refine ⟨C, hC, fun v => ?_⟩
  have hv : v ∈ fixedVectors ψ (conjOpenSubgroup P K 1).toSubgroup := by
    apply (Representation.mem_invariants _ _).mpr
    intro p
    have hp : ((p : P) : G) ∈ K := by
      have := mem_conjOpenSubgroup.mp p.property
      simpa using this
    change ψ p v = v
    rw [hKψ p hp, LinearMap.id_apply]
  let f := compactDoubleCosetSection P ψ K hK 1 v hv
  refine ⟨f.val, ?_, fun x hx => ?_⟩
  · have := compactDoubleCosetSection_apply P ψ K hK 1 v hv 1 1
    simpa using this
  · obtain ⟨hg, hkK⟩ := hCk x hx
    have := compactDoubleCosetSection_apply P ψ K hK 1 v hv (bOf x) ⟨k x, hkK⟩
    rw [mul_one] at this
    rw [hg]
    exact this

omit [WeaklyLocallyCompactSpace G] [Module.Finite ℂ W] in
/-- If `U ≤ P` acts trivially on `W` and `z ∈ P` acts on `W` by the scalar `c`, a congruence
`z·f ≡ κ f` modulo the `U`-coinvariant relations at a function with `f(1) ≠ 0` forces `κ = c`:
evaluation at `1` kills the relations. -/
theorem scalar_eq_of_mem_coinvariants_ker (U : Subgroup G) (hUP : U ≤ P)
    (hψU : ∀ y : U, ψ ⟨y, hUP y.2⟩ = LinearMap.id) (z : P) (c κ : ℂ)
    (hz : ψ z = c • LinearMap.id) (f : SmoothFunctions P ψ) (hf : eval P ψ f 1 ≠ 0)
    (hrel : smoothInduced P ψ z f - κ • f ∈
      Representation.Coinvariants.ker ((smoothInduced P ψ).comp U.subtype)) : κ = c := by
  let ev : SmoothFunctions P ψ →ₗ[ℂ] W :=
    { toFun := fun g => eval P ψ g 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Representation.Coinvariants.ker ((smoothInduced P ψ).comp U.subtype) ≤
      LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y, g⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    change eval P ψ (smoothInduced P ψ (y : G) g) 1 - eval P ψ g 1 = 0
    rw [Langlands.Induction.OpenCell.eval_smoothInduced_apply, one_mul]
    have h1 := Langlands.LevelZero.eval_cov P ψ g ⟨(y : G), hUP y.2⟩ 1
    rw [mul_one] at h1
    rw [h1, hψU y, LinearMap.id_apply, sub_self]
  have h1 : ev (smoothInduced P ψ z f - κ • f) = 0 := hker hrel
  rw [map_sub, map_smul] at h1
  change eval P ψ (smoothInduced P ψ z f) 1 - κ • eval P ψ f 1 = 0 at h1
  rw [Langlands.Induction.OpenCell.eval_smoothInduced_apply, one_mul] at h1
  have h2 := Langlands.LevelZero.eval_cov P ψ f z 1
  rw [mul_one, hz, LinearMap.smul_apply, LinearMap.id_apply] at h2
  rw [h2, ← sub_smul] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hf

end TestVectors

section Sections

variable {G : Type*} {A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)

/-- Conjugating the section at `b` by the section at a commuting `a` multiplies it by the
commutator `σ(a,b)/σ(b,a)` of the cocycle. -/
theorem sectionMap_conj_sectionMap_of_commute (a b : G) (hab : a * b = b * a) :
    sectionMap σ a * sectionMap σ b * (sectionMap σ a)⁻¹ =
      inl σ (σ (a, b) / σ (b, a)) * sectionMap σ b := by
  have h1 := NormalizedTwoCocycle.Extension.sectionMap_mul σ a b
  have h2 := NormalizedTwoCocycle.Extension.sectionMap_mul σ b a
  rw [← hab] at h2
  have h3 : sectionMap σ (a * b) = (inl σ (σ (b, a)))⁻¹ * (sectionMap σ b * sectionMap σ a) := by
    rw [h2, inv_mul_cancel_left]
  rw [h1, h3, map_div, div_eq_mul_inv]
  group

end Sections

section KPTrace

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)

omit [Field F] in
theorem diagonalDeterminant_kpRootDiagonal {F : Type u} [Field F] (i j : Fin r) (x : Fˣ) :
    diagonalDeterminant (kpRootDiagonal (F := F) i j x) = 1 := by
  simp only [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv,
    diagonalDeterminant_apply, MonoidHom.mulSingle_apply, Fintype.prod_pi_mulSingle',
    mul_inv_cancel]

include hσ hskew hrad in
/-- **Heisenberg trace vanishing.** In a finite-dimensional representation of a subgroup of
the cover containing the coefficients and the diagonal sections, on which a coefficient `a`
acts by `ε a` for a faithful `ε`, the section over `α^∨_{ij}(x)` has trace zero when `x` is
not an `n`-th power. -/
theorem trace_sectionMap_kpRootDiagonal_eq_zero {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε) (T : Subgroup σ.Extension)
    (hT : ∀ t, sectionMap σ (diagonalUnits t) ∈ T) (hinl : ∀ a, inl σ a ∈ T)
    (ρ : Representation ℂ T W) (hgen : ∀ a, ρ ⟨inl σ a, hinl a⟩ = (ε a : ℂ) • LinearMap.id)
    {i j : Fin r} (hij : i ≠ j) (x : Fˣ) (hx : ¬ ∃ η : Fˣ, η ^ n = x) :
    LinearMap.trace ℂ W (ρ ⟨sectionMap σ (diagonalUnits (kpRootDiagonal i j x)), hT _⟩) = 0 := by
  set t := kpRootDiagonal (F := F) i j x
  have hxinv : ¬ ∀ b, H x⁻¹ b = 1 := by
    rw [hrad]
    rintro ⟨η, hη⟩
    exact hx ⟨η⁻¹, by rw [inv_pow, hη, inv_inv]⟩
  push Not at hxinv
  obtain ⟨a, ha⟩ := hxinv
  set v : Fin r → Fˣ := Pi.mulSingle i a
  set ζ := torusCommutatorPairing H c v t
  have hti : t i = x := by
    change kpRootDiagonal i j x i = x
    rw [kpRootDiagonal_apply hij, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  have hζ : ζ = (H x⁻¹ a)⁻¹ := by
    have hflip : ζ = (torusCommutatorPairing H c t v)⁻¹ := by
      simp only [ζ, torusCommutatorPairing_apply, inv_div]
    rw [hflip, torusCommutatorPairing_mulSingle H hskew, diagonalDeterminant_kpRootDiagonal,
      one_zpow, one_div, hti]
  have hζ1 : ζ ≠ 1 := by
    rw [hζ]
    exact inv_ne_one.mpr ha
  have hεζ : ((ε ζ : ℂˣ) : ℂ) ≠ 1 := by
    intro h
    apply hζ1
    apply hε
    rw [map_one]
    exact Units.ext h
  have hcomm : diagonalUnits v * diagonalUnits t = diagonalUnits t * diagonalUnits v := by
    rw [← map_mul, ← map_mul, mul_comm]
  apply trace_eq_zero_of_conj_eq_mul ρ ⟨sectionMap σ (diagonalUnits v), hT _⟩
    ⟨sectionMap σ (diagonalUnits t), hT _⟩ ⟨inl σ ζ, hinl ζ⟩ _ (hgen ζ) hεζ
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [sectionMap_conj_sectionMap_of_commute σ _ _ hcomm, hσ, hσ]
  rfl

end KPTrace

section Blocks

variable {r : ℕ}

/-- With no simple roots, every coordinate is its own block. -/
theorem kpBlock_empty_injective : Function.Injective (kpBlock (r := r) ∅) := by
  intro a b h
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  rcases hab.lt_or_eq with hlt | heq
  · exfalso
    have h' := (kpBlock_eq_iff_of_le ∅ hab).mp h
    have hr : a.val < r - 1 := by have := b.isLt; omega
    exact Finset.notMem_empty _ (h' ⟨a.val, hr⟩ le_rfl hlt)
  · exact heq

theorem kpBlock_empty_lt_iff {a b : Fin r} : kpBlock ∅ a < kpBlock ∅ b ↔ a < b :=
  ⟨lt_of_kpBlock_lt ∅, fun h => lt_of_le_of_ne (kpBlock_monotone ∅ h.le)
    (fun e => h.ne (kpBlock_empty_injective e))⟩

/-- Two ordered coordinates share a block of the Levi with the single simple root `t`
exactly when they are the two coordinates of `t`. -/
theorem kpBlock_singleton_eq_iff_of_lt (t : Fin (r - 1)) {a b : Fin r} (hab : a < b) :
    kpBlock {t} a = kpBlock {t} b ↔ a = rootLow t ∧ b = rootHigh t := by
  rw [kpBlock_eq_iff_of_le {t} hab.le]
  constructor
  · intro h
    have hr : a.val < r - 1 := by have := b.isLt; have : a.val < b.val := hab; omega
    have ha := Finset.mem_singleton.mp (h ⟨a.val, hr⟩ le_rfl hab)
    have hat : a.val = t.val := congrArg Fin.val ha
    have hb : b.val = a.val + 1 := by
      by_contra hne
      have hlt : a.val + 1 < b.val := by have : a.val < b.val := hab; omega
      have hr' : a.val + 1 < r - 1 := by have := b.isLt; omega
      have h2 := Finset.mem_singleton.mp (h ⟨a.val + 1, hr'⟩ (Nat.le_succ _) hlt)
      have := congrArg Fin.val h2
      simp only at this
      omega
    exact ⟨Fin.ext hat, Fin.ext (by simp [rootHigh]; omega)⟩
  · rintro ⟨rfl, rfl⟩ c hc1 hc2
    apply Finset.mem_singleton.mpr
    apply Fin.ext
    simp only [rootLow, rootHigh] at hc1 hc2
    omega

theorem rootLow_lt_rootHigh (t : Fin (r - 1)) : rootLow t < rootHigh t := by
  simp [Fin.lt_def, rootLow, rootHigh]

end Blocks

section Membership

variable {F : Type u} [Field F] {r : ℕ}

theorem diagonalUnits_mem_kpLevi (I : Finset (Fin (r - 1))) (d : Fin r → Fˣ) :
    diagonalUnits d ∈ (kpRootShape r I).leviSubgroup F := by
  rw [mem_kpLevi_iff]
  intro a b hab
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  simp [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]

theorem transvectionUnit_mem_kpLevi_singleton (t : Fin (r - 1)) (x : F) :
    GeneralLinear.transvectionUnit (rootLow t) (rootHigh t) (rootLow_lt_rootHigh t).ne x ∈
      (kpRootShape r {t}).leviSubgroup F := by
  rw [mem_kpLevi_iff]
  intro a b hab
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  have hij : ¬ (a = rootLow t ∧ b = rootHigh t) := by
    rintro ⟨rfl, rfl⟩
    exact hab ((kpBlock_root_eq_iff {t} t).mpr (Finset.mem_singleton_self t))
  change Matrix.transvection (rootLow t) (rootHigh t) x a b = 0
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.single_apply,
    zero_add]
  have h' : ¬ (_ = a ∧ _ = b) := fun h => hij ⟨h.1.symm, h.2.symm⟩
  simp only [h', ↓reduceIte]

theorem transvectionUnit_lower_mem_kpLevi_singleton (t : Fin (r - 1)) (x : F) :
    GeneralLinear.transvectionUnit (rootHigh t) (rootLow t) (rootLow_lt_rootHigh t).ne' x ∈
      (kpRootShape r {t}).leviSubgroup F := by
  rw [mem_kpLevi_iff]
  intro a b hab
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  have hij : ¬ (a = rootHigh t ∧ b = rootLow t) := by
    rintro ⟨rfl, rfl⟩
    exact hab ((kpBlock_root_eq_iff {t} t).mpr (Finset.mem_singleton_self t)).symm
  change Matrix.transvection (rootHigh t) (rootLow t) x a b = 0
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.single_apply,
    zero_add]
  have h' : ¬ (_ = a ∧ _ = b) := fun h => hij ⟨h.1.symm, h.2.symm⟩
  simp only [h', ↓reduceIte]

theorem transvectionUnit_mem_kpUnipotent_empty {a b : Fin r} (hab : a < b) (x : F) :
    GeneralLinear.transvectionUnit a b hab.ne x ∈ (kpRootShape r ∅).unipotentSubgroup F := by
  rw [mem_kpUnipotent_iff]
  intro c d hcd
  have hdc : d ≤ c := by
    by_contra h
    exact (not_le_of_gt (kpBlock_empty_lt_iff.mpr (lt_of_not_ge h))) hcd
  change Matrix.transvection a b x c d = if c = d then 1 else 0
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have : ¬ (a = c ∧ b = d) := by
    rintro ⟨rfl, rfl⟩
    exact (not_le_of_gt hab) hdc
  simp only [this, ↓reduceIte, add_zero]

theorem diagonalUnits_mem_kpParabolic_empty (d : Fin r → Fˣ) :
    diagonalUnits d ∈ (kpRootShape r ∅).parabolic F := by
  rw [mem_kpParabolic_iff]
  intro a b hab
  have hne : a ≠ b := fun h => (lt_irrefl _) (h ▸ hab)
  simp [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]

theorem transvectionUnit_mem_kpParabolic_empty {a b : Fin r} (hab : a < b) (x : F) :
    GeneralLinear.transvectionUnit a b hab.ne x ∈ (kpRootShape r ∅).parabolic F := by
  rw [mem_kpParabolic_iff]
  intro c d hcd
  have hdc : d < c := kpBlock_empty_lt_iff.mp hcd
  change Matrix.transvection a b x c d = 0
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hdc.ne',
    Matrix.single_apply, zero_add]
  have : ¬ (a = c ∧ b = d) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hab hdc
  simp only [this, ↓reduceIte]

/-- An upper unipotent matrix in the Levi of the single simple root `t` is the elementary
matrix at the coordinates of `t`. -/
theorem upperUnipotent_eq_transvection_of_mem_kpLevi (t : Fin (r - 1))
    (g : GeneralLinear.upperUnipotent r F) (hg : g.val ∈ (kpRootShape r {t}).leviSubgroup F) :
    g = upperTransvectionHom (rootLow_lt_rootHigh t)
      (Multiplicative.ofAdd (g.val (rootLow t) (rootHigh t))) := by
  rw [mem_kpLevi_iff] at hg
  apply Subtype.ext
  apply Units.ext
  ext a b
  change g.val a b =
    Matrix.transvection (rootLow t) (rootHigh t) (g.val (rootLow t) (rootHigh t)) a b
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · by_cases hblk : kpBlock {t} a = kpBlock {t} b
    · obtain ⟨rfl, rfl⟩ := (kpBlock_singleton_eq_iff_of_lt t hab).mp hblk
      simp [hab.ne]
    · rw [hg a b hblk]
      have : ¬ (rootLow t = a ∧ rootHigh t = b) := by
        rintro ⟨rfl, rfl⟩
        exact hblk ((kpBlock_root_eq_iff {t} t).mpr (Finset.mem_singleton_self t))
      simp [hab.ne, this]
  · have : ¬ (rootLow t = a ∧ rootHigh t = a) := fun h =>
      (rootLow_lt_rootHigh t).ne (h.1.trans h.2.symm)
    simp [this]
  · rw [GeneralLinear.UpperUnipotent.entry_eq_zero g hba]
    have : ¬ (rootLow t = a ∧ rootHigh t = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm (rootLow_lt_rootHigh t) hba
    simp [hba.ne', this]

end Membership

section CoverMembership

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (t : Fin (r - 1))

theorem kpRootLift_mem_kpStandardLevi (x : Multiplicative F) :
    kpRootLift σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardLevi σ {t} := by
  rw [mem_kpStandardLevi, projection_kpRootLift]
  exact transvectionUnit_mem_kpLevi_singleton t _

theorem kpLowerRootLift_mem_kpStandardLevi (x : Multiplicative F) :
    kpLowerRootLift σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardLevi σ {t} := by
  rw [mem_kpStandardLevi, projection_kpLowerRootLift]
  exact transvectionUnit_lower_mem_kpLevi_singleton t _

theorem kpRankOneWeyl_mem_kpStandardLevi :
    kpRankOneWeyl σ hn (rootLow_lt_rootHigh t) ∈ kpStandardLevi σ {t} :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (kpRootLift_mem_kpStandardLevi σ hn t _)
    (kpLowerRootLift_mem_kpStandardLevi σ hn t _)) (kpRootLift_mem_kpStandardLevi σ hn t _)

theorem sectionMap_diagonalUnits_mem_kpStandardLevi (I : Finset (Fin (r - 1)))
    (d : Fin r → Fˣ) : sectionMap σ (diagonalUnits d) ∈ kpStandardLevi σ I := by
  rw [mem_kpStandardLevi, NormalizedTwoCocycle.Extension.projection_sectionMap]
  exact diagonalUnits_mem_kpLevi I d

theorem inl_mem_kpStandardLevi (I : Finset (Fin (r - 1))) (a : rootsOfUnity n F) :
    inl σ a ∈ kpStandardLevi σ I := by
  rw [mem_kpStandardLevi, NormalizedTwoCocycle.Extension.projection_inl]
  exact one_mem _

theorem kpRootLift_mem_kpStandardParabolic (x : Multiplicative F) :
    kpRootLift σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardParabolic σ ∅ := by
  rw [mem_kpStandardParabolic, projection_kpRootLift]
  exact transvectionUnit_mem_kpParabolic_empty (rootLow_lt_rootHigh t) _

theorem mem_kpStandardParabolic_empty_of_projection {x : σ.Extension} {d : Fin r → Fˣ}
    (hx : projection σ x = diagonalUnits d) : x ∈ kpStandardParabolic σ ∅ := by
  rw [mem_kpStandardParabolic, hx]
  exact diagonalUnits_mem_kpParabolic_empty d

theorem mem_kpStandardLevi_of_projection (I : Finset (Fin (r - 1))) {x : σ.Extension}
    {d : Fin r → Fˣ} (hx : projection σ x = diagonalUnits d) : x ∈ kpStandardLevi σ I := by
  rw [mem_kpStandardLevi, hx]
  exact diagonalUnits_mem_kpLevi I d

theorem kpRankOneTorusFactor_mem_kpStandardLevi {x : F} (hx : x ≠ 0) (I : Finset (Fin (r - 1))) :
    kpRankOneTorusFactor σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardLevi σ I :=
  mem_kpStandardLevi_of_projection σ I (projection_kpRankOneTorusFactor σ hn _ hx)

theorem kpRankOneTorusFactor_mem_kpStandardParabolic {x : F} (hx : x ≠ 0) :
    kpRankOneTorusFactor σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardParabolic σ ∅ :=
  mem_kpStandardParabolic_empty_of_projection σ (projection_kpRankOneTorusFactor σ hn _ hx)

/-- The root lift `u` of the simple root `t`, as a homomorphism into the covered Levi. -/
def kpLeviRootLift : Multiplicative F →* kpStandardLevi σ {t} :=
  (kpRootLift σ hn (rootLow_lt_rootHigh t)).codRestrict _ (kpRootLift_mem_kpStandardLevi σ hn t)

@[simp]
theorem kpLeviRootLift_coe (x : Multiplicative F) :
    ((kpLeviRootLift σ hn t x : kpStandardLevi σ {t}) : σ.Extension) =
      kpRootLift σ hn (rootLow_lt_rootHigh t) x := rfl

/-- The lower root lift `ū`, as a map into the covered Levi of `t`. -/
def kpLeviLowerRootLift (x : F) : kpStandardLevi σ {t} :=
  ⟨kpLowerRootLift σ hn (rootLow_lt_rootHigh t) (Multiplicative.ofAdd x),
    kpLowerRootLift_mem_kpStandardLevi σ hn t _⟩

/-- The Weyl lift, as an element of the covered Levi of `t`. -/
def kpLeviRankOneWeyl : kpStandardLevi σ {t} :=
  ⟨kpRankOneWeyl σ hn (rootLow_lt_rootHigh t), kpRankOneWeyl_mem_kpStandardLevi σ hn t⟩

/-- The Borel factor `u(-1/x) h(x)` of the big cell, as an element of the Borel subgroup of the
covered Levi of `t`; it is `1` at `x = 0`. -/
def kpRankOneCellBorel (x : F) :
    (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ {t}) := by
  classical
  exact if hx : x = 0 then 1 else
    ⟨⟨kpRootLift σ hn (rootLow_lt_rootHigh t) (Multiplicative.ofAdd (-x⁻¹)) *
        kpRankOneTorusFactor σ hn (rootLow_lt_rootHigh t) x,
      Subgroup.mul_mem _ (kpRootLift_mem_kpStandardLevi σ hn t _)
        (kpRankOneTorusFactor_mem_kpStandardLevi σ hn t hx {t})⟩,
      Subgroup.mul_mem _ (kpRootLift_mem_kpStandardParabolic σ hn t _)
        (kpRankOneTorusFactor_mem_kpStandardParabolic σ hn t hx)⟩

theorem kpRankOneCellBorel_coe {x : F} (hx : x ≠ 0) :
    (((kpRankOneCellBorel σ hn t x : (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ {t})) :
      kpStandardLevi σ {t}) : σ.Extension) =
      kpRootLift σ hn (rootLow_lt_rootHigh t) (Multiplicative.ofAdd (-x⁻¹)) *
        kpRankOneTorusFactor σ hn (rootLow_lt_rootHigh t) x := by
  simp [kpRankOneCellBorel, hx]

/-- The big cell in the covered Levi: `w u(x) = b(x) ū(1/x)`. -/
theorem kpLeviRankOneWeyl_mul_kpLeviRootLift {x : F} (hx : x ≠ 0) :
    kpLeviRankOneWeyl σ hn t * kpLeviRootLift σ hn t (Multiplicative.ofAdd x) =
      ((kpRankOneCellBorel σ hn t x : (kpStandardParabolic σ ∅).subgroupOf
        (kpStandardLevi σ {t})) : kpStandardLevi σ {t}) * kpLeviLowerRootLift σ hn t x⁻¹ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, kpLeviRootLift_coe, kpRankOneCellBorel_coe σ hn t hx]
  exact kpRankOneWeyl_mul_kpRootLift σ hn _ x

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ))

theorem kpRootLift_mem_kpStandardUnipotent (x : Multiplicative F) :
    kpRootLift σ hn (rootLow_lt_rootHigh t) x ∈ kpStandardUnipotent σ D hn ∅ :=
  (mem_kpStandardUnipotent_iff σ hn D ∅ _).mpr
    ⟨upperTransvectionHom (rootLow_lt_rootHigh t) x,
      transvectionUnit_mem_kpUnipotent_empty (rootLow_lt_rootHigh t) _, rfl⟩

/-- The root lift parametrizes the lifted radical of the Borel subgroup of the covered Levi
of `t`. -/
theorem range_kpLeviRootLift :
    (kpLeviRootLift σ hn t).range =
      (kpStandardUnipotent σ D hn ∅).subgroupOf (kpStandardLevi σ {t}) := by
  ext y
  rw [MonoidHom.mem_range, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨x, rfl⟩
    exact kpRootLift_mem_kpStandardUnipotent σ hn t D x
  · intro hy
    obtain ⟨v, -, hv⟩ := (mem_kpStandardUnipotent_iff σ hn D ∅ _).mp hy
    have hL : v.val ∈ (kpRootShape r {t}).leviSubgroup F := by
      have := (mem_kpStandardLevi σ {t} (y : σ.Extension)).mp y.property
      rwa [← hv, projection_kpUpperUnipotentLift] at this
    refine ⟨Multiplicative.ofAdd (v.val (rootLow t) (rootHigh t)), ?_⟩
    apply Subtype.ext
    have hveq := upperUnipotent_eq_transvection_of_mem_kpLevi t v hL
    rw [kpLeviRootLift_coe, ← hv]
    conv_rhs => rw [hveq]
    rfl

end CoverMembership

section Lattice

variable {F : Type u} [Field F] (T : LocalFieldData F)

theorem exists_mem_additiveLattice' (x : F) : ∃ m : ℤ, x ∈ T.additiveLattice m := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ (T.additiveLattice 0).zero_mem⟩
  · refine ⟨WithZero.log (T.discreteValuation x), ?_⟩
    rw [LocalFieldData.mem_additiveLattice,
      WithZero.exp_log (T.discreteValuation.ne_zero_iff.mpr hx)]

theorem inv_mem_additiveLattice_of_notMem' {m : ℤ} {x : F} (hx : x ∉ T.additiveLattice m) :
    x⁻¹ ∈ T.additiveLattice (-m) := by
  rw [LocalFieldData.mem_additiveLattice] at hx ⊢
  rw [map_inv₀]
  have hlt : WithZero.exp m < T.discreteValuation x := lt_of_not_ge hx
  calc (T.discreteValuation x)⁻¹ ≤ (WithZero.exp m)⁻¹ := inv_anti₀ WithZero.exp_pos hlt.le
    _ = WithZero.exp (-m) := by rw [WithZero.exp_neg]

/-- A finite set lies in one valuation lattice. -/
theorem exists_additiveLattice_finset (s : Finset F) :
    ∃ m : ℤ, ∀ x ∈ s, x ∈ T.additiveLattice m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := exists_mem_additiveLattice' T a
    refine ⟨max m k, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact T.additiveLattice_mono (le_max_right m k) hk
    · exact T.additiveLattice_mono (le_max_left m k) (hm x hx)

end Lattice

section LocalFieldAnalysis

open MeasureTheory

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Haar scaling on the local field: substituting `x a⁻¹` multiplies integrals by `|a|`. -/
theorem integral_comp_mul_inv_unit [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (a : Fˣ) (φ : F → ℂ) :
    ∫ x, φ (x * (a : F)⁻¹) ∂μ =
      (((LocalFieldData.ofInstances F).normalizedAbsUnits a : ℝ≥0) : ℂ) * ∫ x, φ x ∂μ := by
  let T := LocalFieldData.ofInstances F
  have hmap := @Langlands.AllField.HarmonicAnalysis.padicScalarHaarScaling F _ T _
    ‹BorelSpace F› μ ‹μ.IsAddHaarMeasure› a⁻¹
  have hemb : MeasurableEmbedding fun x : F => ((a⁻¹ : Fˣ) : F) * x :=
    (Homeomorph.mulLeft₀ ((a⁻¹ : Fˣ) : F) (Units.ne_zero _)).isClosedEmbedding.measurableEmbedding
  have h1 : ∫ x, φ (x * (a : F)⁻¹) ∂μ = ∫ x, φ (((a⁻¹ : Fˣ) : F) * x) ∂μ := by
    congr 1
    funext x
    rw [Units.val_inv_eq_inv_val, mul_comm]
  rw [h1, ← hemb.integral_map, hmap, integral_smul_nnreal_measure, map_inv,
    Units.val_inv_eq_inv_val, inv_inv]
  rw [NNReal.smul_def, Complex.real_smul]

variable (n : ℕ) (hn : (n : F) ≠ 0)

/-- The `n`-th powers of units form an open subset of the field. -/
theorem isOpen_unitPowers :
    IsOpen (Units.val '' (localFieldUnitPowers n hn : Set Fˣ) : Set F) := by
  let T := LocalFieldData.ofInstances F
  have hemb : IsOpenEmbedding (Units.val : Fˣ → F) := by
    refine ⟨Units.isEmbedding_val₀, ?_⟩
    have : Set.range (Units.val : Fˣ → F) = {x | x ≠ 0} := by
      ext x
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
    rw [this]
    exact isOpen_ne
  exact hemb.isOpenMap _ (localFieldUnitPowers n hn).isOpen

theorem mem_unitPowers_iff (y : F) :
    y ∈ (Units.val '' (localFieldUnitPowers n hn : Set Fˣ) : Set F) ↔
      ∃ ξ : Fˣ, ((ξ ^ n : Fˣ) : F) = y := by
  constructor
  · rintro ⟨u, ⟨ξ, hξ⟩, rfl⟩
    exact ⟨ξ, by rw [← hξ]; rfl⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ ^ n, ⟨ξ, rfl⟩, rfl⟩

/-- The normalized absolute value of a unit depends only on its valuation. -/
theorem normalizedAbsUnits_eq_of_discreteValuation_eq (a b : Fˣ)
    (h : (LocalFieldData.ofInstances F).discreteValuation (a : F) =
      (LocalFieldData.ofInstances F).discreteValuation (b : F)) :
    (LocalFieldData.ofInstances F).normalizedAbsUnits a =
      (LocalFieldData.ofInstances F).normalizedAbsUnits b := by
  apply Units.ext
  apply NNReal.eq
  rw [LocalFieldData.normalizedAbsUnits_coe, LocalFieldData.normalizedAbsUnits_coe]
  simp only [LocalFieldData.normalizedAbs, LocalFieldData.ord, h, a.ne_zero, b.ne_zero, ↓reduceIte]

section Annulus

variable (η : Fˣ)
  (hη : (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1))

include hη in
theorem discreteValuation_pow_uniformizer (m : ℕ) :
    (LocalFieldData.ofInstances F).discreteValuation ((η ^ m : Fˣ) : F) =
      WithZero.exp (-(m : ℤ)) := by
  rw [Units.val_pow_eq_pow_val, map_pow, hη, ← WithZero.exp_nsmul]
  congr 1
  simp

include hη in
/-- Multiplication by `η^m` shifts the valuation lattices by `m`. -/
theorem mul_pow_mem_additiveLattice_iff (m : ℕ) (k : ℤ) (y : F) :
    y * ((η ^ m : Fˣ) : F) ∈ (LocalFieldData.ofInstances F).additiveLattice k ↔
      y ∈ (LocalFieldData.ofInstances F).additiveLattice (k + m) := by
  rw [LocalFieldData.mem_additiveLattice, LocalFieldData.mem_additiveLattice, map_mul,
    discreteValuation_pow_uniformizer η hη m, ← le_div_iff₀ WithZero.exp_pos,
    ← WithZero.exp_sub, sub_neg_eq_add]

theorem discreteValuation_unit_eq_exp (ξ : Fˣ) :
    (LocalFieldData.ofInstances F).discreteValuation (ξ : F) =
      WithZero.exp (WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (ξ : F))) :=
  (WithZero.exp_log
    ((LocalFieldData.ofInstances F).discreteValuation.ne_zero_iff.mpr ξ.ne_zero)).symm

theorem pow_mem_additiveLattice_iff (ξ : Fˣ) (m : ℕ) (k : ℤ) :
    ((ξ ^ m : Fˣ) : F) ∈ (LocalFieldData.ofInstances F).additiveLattice k ↔
      (m : ℤ) * WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (ξ : F)) ≤ k := by
  rw [LocalFieldData.mem_additiveLattice, Units.val_pow_eq_pow_val, map_pow,
    discreteValuation_unit_eq_exp ξ, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    WithZero.log_exp, nsmul_eq_mul]

/-- Two `n`-th powers in the annulus between consecutive lattices `k` and `k + n` have the same
valuation. -/
theorem discreteValuation_eq_of_pow_mem_annulus {m : ℕ} (hm : 0 < m) {k : ℤ} (ξ ξ' : Fˣ)
    (h1 : ((ξ ^ m : Fˣ) : F) ∈ (LocalFieldData.ofInstances F).additiveLattice (k + m))
    (h2 : ((ξ ^ m : Fˣ) : F) ∉ (LocalFieldData.ofInstances F).additiveLattice k)
    (h1' : ((ξ' ^ m : Fˣ) : F) ∈ (LocalFieldData.ofInstances F).additiveLattice (k + m))
    (h2' : ((ξ' ^ m : Fˣ) : F) ∉ (LocalFieldData.ofInstances F).additiveLattice k) :
    (LocalFieldData.ofInstances F).discreteValuation ((ξ ^ m : Fˣ) : F) =
      (LocalFieldData.ofInstances F).discreteValuation ((ξ' ^ m : Fˣ) : F) := by
  rw [pow_mem_additiveLattice_iff] at h1 h2 h1' h2'
  set a := WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (ξ : F))
  set a' := WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (ξ' : F))
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have haa : a = a' := by
    have e1 : (m : ℤ) * (a - a') < m * 1 := by push Not at h2 h2'; nlinarith
    have e2 : (m : ℤ) * (a' - a) < m * 1 := by push Not at h2 h2'; nlinarith
    have f1 := lt_of_mul_lt_mul_left e1 hm'.le
    have f2 := lt_of_mul_lt_mul_left e2 hm'.le
    omega
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow,
    discreteValuation_unit_eq_exp ξ, discreteValuation_unit_eq_exp ξ']
  exact congrArg (fun b => WithZero.exp b ^ m) haa

include hη in
/-- The annulus between the lattices `k` and `k + m` contains an `m`-th power. -/
theorem exists_pow_mem_annulus {m : ℕ} (hm : 0 < m) (k : ℤ) :
    ∃ ξ : Fˣ, ((ξ ^ m : Fˣ) : F) ∈ (LocalFieldData.ofInstances F).additiveLattice (k + m) ∧
      ((ξ ^ m : Fˣ) : F) ∉ (LocalFieldData.ofInstances F).additiveLattice k := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨(η⁻¹) ^ (k / (m : ℤ) + 1), ?_, ?_⟩ <;>
  · rw [pow_mem_additiveLattice_iff, Units.val_zpow_eq_zpow_val, map_zpow₀,
      Units.val_inv_eq_inv_val, map_inv₀, hη, ← WithZero.exp_neg, ← WithZero.exp_zsmul,
      WithZero.log_exp, smul_eq_mul, neg_neg, mul_one]
    have h1 := Int.mul_ediv_add_emod k (m : ℤ)
    have h2 := Int.emod_nonneg k hm'.ne'
    have h3 := Int.emod_lt_of_pos k hm'
    nlinarith

omit hη in
/-- A compact subset of the field lies in one valuation lattice. -/
theorem exists_additiveLattice_of_isCompact {C : Set F} (hC : IsCompact C) :
    ∃ k : ℤ, C ⊆ (LocalFieldData.ofInstances F).additiveLattice k := by
  let T := LocalFieldData.ofInstances F
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun k : ℤ => (T.additiveLattice k : Set F))
    (fun k => T.isOpen_additiveLattice k)
    (fun x _ => Set.mem_iUnion.mpr (exists_mem_additiveLattice' T x))
  obtain ⟨m, hm⟩ := s.bddAbove
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact T.additiveLattice_mono (hm hk) hxk

open MeasureTheory in
include hη in
/-- **The annulus condition.** Let `g` vanish at units that are not `n`-th powers and equal
`K |y|⁻¹` at `n`-th powers `y`, with `K ≠ 0`. For every compact `C` there is a lattice `B ⊇ C`
such that the annulus between `B` and its dilation by `η⁻ⁿ` avoids `L_{k₀}` and
`∫ (1_{η⁻ⁿ B} - 1_B) g ≠ 0`. -/
theorem annulus_integral_ne_zero [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (hn : (n : F) ≠ 0) (k₀ : ℤ) (g : F → ℂ) (K : ℂ) (hK : K ≠ 0)
    (hg : ∀ ξ : Fˣ, g ((ξ ^ n : Fˣ) : F) =
      K * ((((LocalFieldData.ofInstances F).normalizedAbsUnits (ξ ^ n) : ℝ≥0) : ℝ)⁻¹ : ℝ))
    (hg0 : ∀ y : Fˣ, (¬ ∃ ξ : Fˣ, ξ ^ n = y) → g y = 0) (C : Set F) (hC : IsCompact C) :
    ∃ B : Set F, IsCompact B ∧ MeasurableSet B ∧
      IsCompact {y | y * ((η ^ n : Fˣ) : F) ∈ B} ∧
      MeasurableSet {y | y * ((η ^ n : Fˣ) : F) ∈ B} ∧ C ⊆ B ∧
      (∀ y, {y | y * ((η ^ n : Fˣ) : F) ∈ B}.indicator (1 : F → ℂ) y - B.indicator 1 y ≠ 0 →
        y ∉ (LocalFieldData.ofInstances F).additiveLattice k₀) ∧
      ∫ y, ({y | y * ((η ^ n : Fˣ) : F) ∈ B}.indicator 1 y - B.indicator 1 y) * g y ∂μ ≠ 0 := by
  classical
  let T := LocalFieldData.ofInstances F
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  obtain ⟨k₁, hk₁⟩ := exists_additiveLattice_of_isCompact hC
  set k := max k₀ k₁
  set B : Set F := (T.additiveLattice k : Set F)
  set B' : Set F := (T.additiveLattice (k + n) : Set F)
  have hB' : {y | y * ((η ^ n : Fˣ) : F) ∈ B} = B' := by
    ext y
    exact mul_pow_mem_additiveLattice_iff η hη n k y
  have hBB' : B ⊆ B' := T.additiveLattice_mono (by omega)
  have hBo : IsOpen B := T.isOpen_additiveLattice k
  have hBc : IsClosed B := AddSubgroup.isClosed_of_isOpen _ hBo
  have hB'o : IsOpen B' := T.isOpen_additiveLattice (k + n)
  let P := (Units.val '' (localFieldUnitPowers n hn : Set Fˣ) : Set F)
  let S := (B' \ B) ∩ P
  have hSo : IsOpen S := (hB'o.sdiff hBc).inter (isOpen_unitPowers n hn)
  obtain ⟨ξ₀, hξ₀1, hξ₀2⟩ := exists_pow_mem_annulus η hη hn0 k
  have hξ₀S : ((ξ₀ ^ n : Fˣ) : F) ∈ S :=
    Set.mem_inter (Set.mem_sdiff_of_mem hξ₀1 hξ₀2) ((mem_unitPowers_iff n hn _).mpr ⟨ξ₀, rfl⟩)
  have hB'c : IsCompact B' := T.isCompact_additiveLattice (k + n)
  set c₁ : ℝ := (((T.normalizedAbsUnits (ξ₀ ^ n) : ℝ≥0) : ℝ))⁻¹
  have hc₁ : 0 < c₁ := inv_pos.mpr (by
    have := (T.normalizedAbsUnits (ξ₀ ^ n)).ne_zero
    exact lt_of_le_of_ne (NNReal.coe_nonneg _) (fun h => this (by exact_mod_cast h.symm)))
  have hpoint : ∀ y, (B'.indicator (1 : F → ℂ) y - B.indicator 1 y) * g y =
      S.indicator (fun _ => K * (c₁ : ℂ)) y := by
    intro y
    by_cases hy : y ∈ B' \ B
    · have hy0 : y ≠ 0 := fun h => hy.2 (h ▸ (T.additiveLattice k).zero_mem)
      rw [Set.indicator_of_mem hy.1, Set.indicator_of_notMem hy.2, Pi.one_apply, sub_zero,
        one_mul]
      by_cases hP : y ∈ P
      · obtain ⟨ξ, hξ⟩ := (mem_unitPowers_iff n hn y).mp hP
        rw [Set.indicator_of_mem (s := S) (Set.mem_inter hy hP), ← hξ, hg]
        have hv := discreteValuation_eq_of_pow_mem_annulus hn0 ξ ξ₀ (hξ ▸ hy.1) (hξ ▸ hy.2)
          hξ₀1 hξ₀2
        have heq := normalizedAbsUnits_eq_of_discreteValuation_eq (ξ ^ n) (ξ₀ ^ n) hv
        simp only [c₁, heq, Complex.ofReal_inv]
        rfl
      · rw [Set.indicator_of_notMem (s := S) (fun h => hP h.2)]
        have hnp : ¬ ∃ ξ : Fˣ, ξ ^ n = Units.mk0 y hy0 := by
          rintro ⟨ξ, hξ⟩
          exact hP ((mem_unitPowers_iff n hn y).mpr ⟨ξ, by rw [hξ]; rfl⟩)
        have := hg0 (Units.mk0 y hy0) hnp
        rw [Units.val_mk0] at this
        rw [this]
    · rw [Set.indicator_of_notMem (s := S) (fun h => hy h.1)]
      by_cases h1 : y ∈ B'
      · have h2 : y ∈ B := by
          by_contra h2
          exact hy ⟨h1, h2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, sub_self, zero_mul]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h => h1 (hBB' h)),
          sub_self, zero_mul]
  refine ⟨B, T.isCompact_additiveLattice k, hBo.measurableSet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB']
    exact hB'c
  · rw [hB']
    exact hB'o.measurableSet
  · exact hk₁.trans (T.additiveLattice_mono (le_max_right k₀ k₁))
  · intro y hy hyk
    rw [hB'] at hy
    have hyB : y ∈ B := T.additiveLattice_mono (le_max_left k₀ k₁) hyk
    rw [Set.indicator_of_mem hyB, Set.indicator_of_mem (hBB' hyB), sub_self] at hy
    exact hy rfl
  · rw [hB']
    simp_rw [hpoint]
    rw [integral_indicator_const _ hSo.measurableSet]
    have hμpos : 0 < μ S := hSo.measure_pos μ ⟨_, hξ₀S⟩
    have hμfin : μ S < ⊤ := lt_of_le_of_lt (measure_mono (fun y hy => hy.1.1))
      hB'c.measure_lt_top
    have hreal : 0 < μ.real S := ENNReal.toReal_pos hμpos.ne' hμfin.ne
    rw [Complex.real_smul]
    refine mul_ne_zero (by exact_mod_cast hreal.ne') (mul_ne_zero hK ?_)
    exact_mod_cast hc₁.ne'

end Annulus

end LocalFieldAnalysis

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ)) (t : Fin (r - 1))

theorem continuous_kpRootLift :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous fun x : F => kpRootLift σ hn (rootLow_lt_rootHigh t) (Multiplicative.ofAdd x) := by
  let : TopologicalSpace σ.Extension := D.topology
  have h1 := continuous_glUpperUnipotentSplitting n hn D
    (NormalizedTwoCocycle.Extension.projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
  have h2 : Continuous fun x : F =>
      upperTransvectionHom (rootLow_lt_rootHigh t) (Multiplicative.ofAdd x) :=
    (GeneralLinear.continuous_transvectionUnit _ _ _).subtype_mk _
  exact h1.comp h2

theorem continuous_kpLowerRootLift :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous fun x : F =>
      kpLowerRootLift σ hn (rootLow_lt_rootHigh t) (Multiplicative.ofAdd x) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact (continuous_const.mul (continuous_kpRootLift σ hn D t)).mul continuous_const

/-- Far out along the cell, `ū(1/x)` lies in any given open subgroup. -/
theorem kpRankOne_cell_lower :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ K : OpenSubgroup (kpStandardLevi σ {t}), ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, x ≠ 0 ∧ kpLeviLowerRootLift σ hn t x⁻¹ ∈ K := by
  let : TopologicalSpace σ.Extension := D.topology
  intro K
  let T := LocalFieldData.ofInstances F
  have hc : Continuous (kpLeviLowerRootLift σ hn t) :=
    (continuous_kpLowerRootLift σ hn D t).subtype_mk _
  have h0 : kpLeviLowerRootLift σ hn t 0 = 1 := by
    apply Subtype.ext
    simp [kpLeviLowerRootLift]
  have hN : (kpLeviLowerRootLift σ hn t) ⁻¹' (K : Set (kpStandardLevi σ {t})) ∈
      @nhds F T.topology 0 :=
    hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact K.isOpen.mem_nhds K.one_mem)
  obtain ⟨m, hm⟩ := T.exists_additiveLattice_subset hN
  refine ⟨T.additiveLattice (-m), T.isCompact_additiveLattice (-m), fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ (T.additiveLattice (-m)).zero_mem)
  have hinv : x⁻¹ ∈ T.additiveLattice m := by
    simpa using inv_mem_additiveLattice_of_notMem' T hx
  exact ⟨hx0, hm hinv⟩

/-- Far out along the cell, `w u(x)` lies in `P K` for any open subgroup `K`. -/
theorem kpRankOne_cell :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ K : OpenSubgroup (kpStandardLevi σ {t}), ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, ∃ p : (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ {t}),
        ∃ k ∈ K, kpLeviRankOneWeyl σ hn t * kpLeviRootLift σ hn t (Multiplicative.ofAdd x) =
          (p : kpStandardLevi σ {t}) * k := by
  let : TopologicalSpace σ.Extension := D.topology
  intro K
  obtain ⟨C, hC, hCx⟩ := kpRankOne_cell_lower σ hn D t K
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨hx0, hk⟩ := hCx x hx
  exact ⟨kpRankOneCellBorel σ hn t x, kpLeviLowerRootLift σ hn t x⁻¹, hk,
    kpLeviRankOneWeyl_mul_kpLeviRootLift σ hn t hx0⟩

/-- The root coordinate of an element of the covered Levi: the `(i, j)` entry of its image. -/
def kpLeviRootCoordinate (y : kpStandardLevi σ {t}) : F :=
  ((projection σ (y : σ.Extension) : GeneralLinear r F) : Matrix (Fin r) (Fin r) F)
    (rootLow t) (rootHigh t)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kpLeviRootCoordinate_kpLeviRootLift (x : F) :
    kpLeviRootCoordinate σ t (kpLeviRootLift σ hn t (Multiplicative.ofAdd x)) = x := by
  simp only [kpLeviRootCoordinate, kpLeviRootLift_coe, projection_kpRootLift, toAdd_ofAdd]
  change Matrix.transvection (rootLow t) (rootHigh t) x (rootLow t) (rootHigh t) = x
  simp [Matrix.transvection, (rootLow_lt_rootHigh t).ne]

theorem continuous_kpLeviRootCoordinate :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpLeviRootCoordinate σ t) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hp : Continuous fun y : kpStandardLevi σ {t} => projection σ (y : σ.Extension) :=
    D.continuous_projection.comp continuous_subtype_val
  have hv : Continuous fun g : GeneralLinear r F => (g : Matrix (Fin r) (Fin r) F) :=
    Units.continuous_val
  exact (hv.comp hp).matrix_elem (rootLow t) (rootHigh t)

theorem continuous_kpLeviRootLift :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous fun x : F => kpLeviRootLift σ hn t (Multiplicative.ofAdd x) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (continuous_kpRootLift σ hn D t).subtype_mk _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpLeviRootLift_injective : Function.Injective (kpLeviRootLift σ hn t) := by
  intro x y h
  have := congrArg (kpLeviRootCoordinate σ t) h
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, kpLeviRootCoordinate_kpLeviRootLift,
    kpLeviRootCoordinate_kpLeviRootLift] at this
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, this]

/-- Every finite subset of the root group lies in a compact open subgroup. -/
theorem kpLeviRootLift_range_compactOpen :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ s : Finset (kpLeviRootLift σ hn t).range, ∃ K : OpenSubgroup (kpLeviRootLift σ hn t).range,
      IsCompact (K : Set (kpLeviRootLift σ hn t).range) ∧ ∀ g ∈ s, g ∈ K := by
  let : TopologicalSpace σ.Extension := D.topology
  classical
  intro s
  let T := LocalFieldData.ofInstances F
  let u := kpLeviRootLift σ hn t
  let e := MonoidHom.ofInjective (kpLeviRootLift_injective σ hn t)
  have he (x : Multiplicative F) : ((e x : u.range) : kpStandardLevi σ {t}) = u x := rfl
  have hcoord (g : u.range) : Multiplicative.toAdd (e.symm g) =
      kpLeviRootCoordinate σ t (g : kpStandardLevi σ {t}) := by
    conv_rhs => rw [← e.apply_symm_apply g, he, ← ofAdd_toAdd (e.symm g)]
    rw [kpLeviRootCoordinate_kpLeviRootLift]
  obtain ⟨m, hm⟩ := exists_additiveLattice_finset T
    (s.image fun g : (kpLeviRootLift σ hn t).range => kpLeviRootCoordinate σ t g.1)
  let L : Subgroup (Multiplicative F) := AddSubgroup.toSubgroup (T.additiveLattice m)
  let K : Subgroup u.range := L.comap e.symm.toMonoidHom
  have hKset : (K : Set u.range) =
      (kpLeviRootCoordinate σ t ∘ Subtype.val) ⁻¹' (T.additiveLattice m : Set F) := by
    ext g
    change Multiplicative.toAdd (e.symm g) ∈ T.additiveLattice m ↔ _
    rw [hcoord]
    rfl
  have hopen : IsOpen (K : Set u.range) := by
    rw [hKset]
    exact (T.isOpen_additiveLattice m).preimage
      ((continuous_kpLeviRootCoordinate σ D t).comp continuous_subtype_val)
  refine ⟨⟨K, hopen⟩, ?_, ?_⟩
  · have himage : (K : Set u.range) =
        (fun x : F => e (Multiplicative.ofAdd x)) '' (T.additiveLattice m : Set F) := by
      ext g
      constructor
      · intro hg
        refine ⟨Multiplicative.toAdd (e.symm g), hg, ?_⟩
        simp
      · rintro ⟨x, hx, rfl⟩
        show e (Multiplicative.ofAdd x) ∈ K
        simp only [K, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
        exact hx
    change IsCompact (K : Set u.range)
    rw [himage]
    exact (T.isCompact_additiveLattice m).image
      ((continuous_kpLeviRootLift σ hn D t).subtype_mk _)
  · intro g hg
    change Multiplicative.toAdd (e.symm g) ∈ T.additiveLattice m
    rw [hcoord]
    exact hm _ (Finset.mem_image_of_mem _ hg)

end Topology

section EntryProduct

variable {r : ℕ}

theorem leviRadicalEntries_empty_singleton_iff (t : Fin (r - 1)) (ab : Fin r × Fin r) :
    leviRadicalEntries ∅ {t} ab ↔ ab = (rootLow t, rootHigh t) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hlt := kpBlock_empty_lt_iff.mp h2
    obtain ⟨ha, hb⟩ := (kpBlock_singleton_eq_iff_of_lt t hlt).mp h1
    exact Prod.ext ha hb
  · rintro rfl
    exact ⟨(kpBlock_root_eq_iff {t} t).mpr (Finset.mem_singleton_self t),
      kpBlock_empty_lt_iff.mpr (rootLow_lt_rootHigh t)⟩

/-- The radical of the Borel subgroup of the Levi of a simple root has the single entry of
that root. -/
theorem entryProduct_leviRadicalEntries_singleton {M : Type*} [CommMonoid M] (t : Fin (r - 1))
    (f : Fin r × Fin r → M) :
    entryProduct (leviRadicalEntries ∅ {t}) f = f (rootLow t, rootHigh t) := by
  classical
  let c : Subtype (leviRadicalEntries (r := r) ∅ {t}) :=
    ⟨(rootLow t, rootHigh t), (leviRadicalEntries_empty_singleton_iff t _).mpr rfl⟩
  have hu : ∀ x : Subtype (leviRadicalEntries (r := r) ∅ {t}), x = c := fun x =>
    Subtype.ext ((leviRadicalEntries_empty_singleton_iff t x.val).mp x.property)
  change ∏ ab : Subtype (leviRadicalEntries ∅ {t}), f ab.val = _
  rw [Fintype.prod_eq_single c (fun x hx => (hx (hu x)).elim)]

end EntryProduct

section Modulus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ)) (t : Fin (r - 1))

/-- The decomposition `P̃_∅ ∩ M̃_t = M̃_∅ ⋉ (Ũ_∅ ∩ M̃_t)` of the Borel subgroup of the covered
Levi of `t`. -/
abbrev kpRankOneBorelDecomposition :=
  kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.empty_subset ({t} : Finset _))

theorem kpRankOneRadical_isClosed :
    letI : TopologicalSpace σ.Extension := D.topology
    IsClosed (((kpStandardUnipotent σ D hn ∅).subgroupOf (kpStandardLevi σ {t}) :
      Subgroup (kpStandardLevi σ {t})) : Set (kpStandardLevi σ {t})) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (kpStandardUnipotent_isClosed σ D hn ∅).preimage continuous_subtype_val

/-- The Haar modulus of the radical of the Borel subgroup of the covered Levi of `t`, at an
element over `diag(d)`, is `|d_i / d_j|` for the coordinates `i, j` of `t`. -/
theorem kpRankOne_closedRestrictCharacter
    (x : (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ {t})) (d : Fin r → Fˣ)
    (hx : projection σ ((x : kpStandardLevi σ {t}) : σ.Extension) = diagonalUnits d) :
    letI : TopologicalSpace σ.Extension := D.topology
    haveI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    haveI : LocallyCompactSpace (kpStandardLevi σ {t}) := (kpStandardLevi_topology σ D hn {t}).2.1
    (HaarModulus.closedRestrictCharacter _ (kpRankOneRadical_isClosed σ hn D t) _
      (kpRankOneBorelDecomposition σ hn D t).le_normalizer x : ℝ≥0) =
      ((LocalFieldData.ofInstances F).normalizedAbsUnits (d (rootLow t) / d (rootHigh t)) :
        ℝ≥0) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨h1, h2, h3, h4⟩ := kpStandardLevi_topology σ D hn {t}
  have hW : ∀ y : σ.Extension, y ∈ ((kpStandardUnipotent σ D hn ∅).subgroupOf
      (kpStandardLevi σ {t})).map (kpStandardLevi σ {t}).subtype ↔
      y ∈ kpStandardUnipotent σ D hn ∅ ∧ y ∈ kpStandardLevi σ {t} := by
    intro y
    rw [Subgroup.subgroupOf_map_subtype, Subgroup.mem_inf]
  have hmat : ((projection σ).comp (kpStandardLevi σ {t}).subtype
      (Subgroup.inclusion (kpRankOneBorelDecomposition σ hn D t).le_normalizer x).val).val =
      Matrix.diagonal (fun a => (d a : F)) := by
    change (projection σ ((x : kpStandardLevi σ {t}) : σ.Extension)).val = _
    rw [hx, GeneralLinear.Iwasawa.diagonalUnits_val]
  have := kpClosedNormalizerCharacter_relative_eq_entryProduct σ D hn
    (kpStandardLevi σ {t}).subtype IsEmbedding.subtypeVal hW
    (kpRankOneRadical_isClosed σ hn D t)
    (Subgroup.inclusion (kpRankOneBorelDecomposition σ hn D t).le_normalizer x) d hmat
  rw [entryProduct_leviRadicalEntries_singleton] at this
  exact this

end Modulus

section TorusTrace

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (t : Fin (r - 1))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε)
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  (τ : Representation ℂ (kpStandardLevi σ ∅) W)
  (hgen : ∀ a, τ ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
  (χ : (Fin r → Fˣ) →* ℂˣ)
  (hχ : ∀ d : Fin r → Fˣ, τ ⟨sectionMap σ (diagonalUnits (d ^ n)),
    sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
  (hroot : ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)

open Classical in
include hA hσ hskew hrad hε hgen hχ hroot in
/-- **Trace of the torus factor of the cell.** On a genuine representation of the covered torus
whose power sections act through a character trivial on the coroot of `t`, the torus factor
`h(y)` has trace `dim · ε(ζ(1))` when `y` is an `n`-th power, and trace zero otherwise. -/
theorem trace_kpRankOneTorusFactor (y : Fˣ) :
    LinearMap.trace ℂ W (τ ⟨kpRankOneTorusFactor σ hn (rootLow_lt_rootHigh t) (y : F),
      kpRankOneTorusFactor_mem_kpStandardLevi σ hn t y.ne_zero ∅⟩) =
      if ∃ ξ : Fˣ, ξ ^ n = y then
        (Module.finrank ℂ W : ℂ) * (ε (kpRankOneCoefficient σ hn (rootLow_lt_rootHigh t) 1) : ℂ)
      else 0 := by
  classical
  set i := rootLow t
  set j := rootHigh t
  have hij : i < j := rootLow_lt_rootHigh t
  set x : Fˣ := (Units.mk0 (y : F) y.ne_zero)⁻¹ with hxdef
  have hx : x = y⁻¹ := by rw [hxdef, Units.mk0_val]
  have hsplit : (⟨kpRankOneTorusFactor σ hn hij (y : F),
      kpRankOneTorusFactor_mem_kpStandardLevi σ hn t y.ne_zero ∅⟩ : kpStandardLevi σ ∅) =
      ⟨inl σ (kpRankOneCoefficient σ hn hij (y : F)), inl_mem_kpStandardLevi σ ∅ _⟩ *
        ⟨sectionMap σ (diagonalUnits (kpRootDiagonal i j x)),
          sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ := by
    apply Subtype.ext
    exact kpRankOneTorusFactor_eq σ hn hij y.ne_zero
  rw [hsplit, τ.map_mul, hgen, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp,
    LinearMap.map_smul, smul_eq_mul]
  split_ifs with hpow
  · obtain ⟨ξ, rfl⟩ := hpow
    have hxξ : kpRootDiagonal i j x = (kpRootDiagonal i j ξ⁻¹) ^ n := by
      rw [← map_pow, hx, inv_pow]
    have hsec : (⟨sectionMap σ (diagonalUnits (kpRootDiagonal i j x)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ : kpStandardLevi σ ∅) =
        ⟨sectionMap σ (diagonalUnits ((kpRootDiagonal i j ξ⁻¹) ^ n)),
          sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ := by
      apply Subtype.ext
      simp only [hxξ]
    have hζ : kpRankOneCoefficient σ hn hij ((ξ ^ n : Fˣ) : F) =
        kpRankOneCoefficient σ hn hij ((1 : Fˣ) : F) := by
      have := kpRankOneCoefficient_mul_inv_pow σ hn hij H c hA hσ 1 ξ⁻¹
      rw [← this]
      congr 2
      group
    rw [hsec, hχ, hroot, Units.val_one, one_smul, LinearMap.trace_id, hζ, Units.val_one,
      mul_comm]
  · have hx' : ¬ ∃ η : Fˣ, η ^ n = x := by
      rintro ⟨η, hη⟩
      apply hpow
      refine ⟨η⁻¹, ?_⟩
      rw [inv_pow, hη, hx, inv_inv]
    rw [trace_sectionMap_kpRootDiagonal_eq_zero σ H c hσ hskew hrad ε hε (kpStandardLevi σ ∅)
      (sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅) (inl_mem_kpStandardLevi σ ∅) τ hgen
      hij.ne x hx', mul_zero]

end TorusTrace


section SwapDiv

variable {F : Type u} [Field F] {r : ℕ}

theorem kpRootDiagonal_apply_left {i j : Fin r} (hij : i ≠ j) (x : Fˣ) :
    kpRootDiagonal i j x i = x := by
  rw [kpRootDiagonal_apply hij]
  simp

theorem kpRootDiagonal_apply_right {i j : Fin r} (hij : i ≠ j) (x : Fˣ) :
    kpRootDiagonal i j x j = x⁻¹ := by
  rw [kpRootDiagonal_apply hij]
  simp [hij.symm]

theorem div_comp_swap_eq_kpRootDiagonal {i j : Fin r} (hij : i ≠ j) (d : Fin r → Fˣ) :
    d / (d ∘ Equiv.swap i j) = kpRootDiagonal i j (d i / d j) := by
  funext k
  rw [kpRootDiagonal_apply hij]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

end SwapDiv

section GenericJacquet

universe uG uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M Q L N : Subgroup G} (hM : IsClosed (M : Set G)) (hLM : L ≤ M)
  (h : Aubert.General.IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M)
    (N.subgroupOf M)) (hN : IsClosed (N : Set G))

/-- If `m ∈ L` acts by a scalar on the Levi Jacquet module `r^M_L X`, then `m` acts on `X` by a
scalar modulo the coinvariant relations of the radical. -/
theorem leviNormalizedJacquet_exists_congr (X : SmoothRep.{0, uG, uX} ℂ M) (m : L) (c₀ : ℂ)
    (hc : ∀ e, ((Aubert.General.leviNormalizedJacquetFunctor hM hLM h hN).obj X).representation
      m e = c₀ • e) :
    ∃ κ : ℂ, ∀ v : X, X.representation ⟨m, hLM m.2⟩ v - κ • v ∈
      Representation.Coinvariants.ker (X.representation.comp (N.subgroupOf M).subtype) := by
  let := hM.locallyCompactSpace
  let δ : ℂˣ := HaarModulus.closedInverseHalfCharacter _ (hN.preimage continuous_subtype_val) _
    h.levi_le_normalizer ((Aubert.General.subgroupOfContinuousEquiv hLM).symm m)
  refine ⟨((δ⁻¹ : ℂˣ) : ℂ) * c₀, fun v => ?_⟩
  have hmk : (δ : ℂ) • Jacquet.Localization.mk X.representation (N.subgroupOf M) 1
      (X.representation ⟨m, hLM m.2⟩ v) =
      c₀ • Jacquet.Localization.mk X.representation (N.subgroupOf M) 1 v :=
    hc (Jacquet.Localization.mk X.representation (N.subgroupOf M) 1 v)
  change _ ∈ Jacquet.relations _ (N.subgroupOf M)
  rw [← Jacquet.Localization.relations_one, ← Jacquet.Localization.mk_eq_zero, map_sub,
    map_smul, mul_smul, ← hmk, smul_smul, Units.inv_mul, one_smul, sub_self]

end GenericJacquet

section GenericNormalized

open MeasureTheory Induction

universe uG uA uF'

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : Aubert.General.IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (A : SmoothRep.{0, uG, uA} ℂ M)

/-- The inducing representation is trivial on a unimodular radical. -/
theorem inducingRepresentation_apply_unipotent (hδ : Aubert.General.IsUnimodularModulus U hU)
    (y : U) :
    Aubert.General.inducingRepresentation h hU A ⟨y, h.unipotent_le y.2⟩ = LinearMap.id := by
  change ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer ⟨y, h.unipotent_le y.2⟩ :
    ℂˣ) : ℂ) • A.representation (h.projection ⟨y, h.unipotent_le y.2⟩) = LinearMap.id
  rw [Aubert.General.closedHalfCharacter_unipotent h hU hδ y, h.projection_unipotent y, map_one,
    Units.val_one, one_smul]
  rfl

/-- On the Levi factor the inducing representation is the half modulus times the original
action. -/
theorem inducingRepresentation_apply_levi (x : P) (hx : (x : G) ∈ M) :
    Aubert.General.inducingRepresentation h hU A x =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer x : ℂˣ) : ℂ) •
        A.representation ⟨x, hx⟩ := by
  have hproj : h.projection x = ⟨x, hx⟩ := h.projection_levi ⟨_, hx⟩
  change ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer x : ℂˣ) : ℂ) •
    A.representation (h.projection x) = _
  rw [hproj]

/-- **Non-split Jacquet modules of normalized induction from the open-cell criterion.**
Under the hypotheses of `Langlands.Induction.OpenCell.exists_centralDifference_not_mem_ker` for
the inducing representation of `A`, with `u(F) = U`, `U` acting trivially on `A`, `a = 1`, and
test functions that also take every value at `1`, the element `z` does not act by a scalar
modulo the `U`-coinvariant relations of the normalized induced representation. -/
theorem normalizedInduction_not_scalar_of_cell [Module.Finite ℂ A] [Nontrivial A]
    {F : Type uF'} [Field F] [TopologicalSpace F] [T2Space F] [ContinuousMul F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [MeasurableAdd F]
    (μ : Measure F) [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant]
    (w : G) (u : Multiplicative F →* G)
    (hu : Continuous fun x : F => u (Multiplicative.ofAdd x))
    (hcell : ∀ K : OpenSubgroup G, ∃ C : Set F, IsCompact C ∧
      ∀ x ∉ C, ∃ p : P, ∃ k ∈ K, w * u (Multiplicative.ofAdd x) = (p : G) * k)
    (huU : u.range = U)
    (hG : ∀ s : Finset u.range, ∃ K : OpenSubgroup u.range,
      IsCompact (K : Set u.range) ∧ ∀ g ∈ s, g ∈ K)
    (z : P) (c : ℂ) (hz : Aubert.General.inducingRepresentation h hU A z = c • LinearMap.id)
    (lam : F) (hlam : lam ≠ 0)
    (hzu : ∀ x : F, u (Multiplicative.ofAdd x) * z = z * u (Multiplicative.ofAdd (x * lam⁻¹)))
    (z' : P) (c' : ℂ)
    (hz' : Aubert.General.inducingRepresentation h hU A z' = c' • LinearMap.id)
    (hwz : w * z = z' * w)
    (m : ℂ) (hscale : ∀ φ : F → ℂ, ∫ x, φ (x * lam⁻¹) ∂μ = m * ∫ x, φ x ∂μ)
    (hmass : c' * m = c) (hc : c ≠ 0) (bOf : F → P) (C₀ : Set F)
    (hf : ∀ v : A, ∃ f : SmoothFunctions P (Aubert.General.inducingRepresentation h hU A),
      eval P _ f 1 = v ∧ ∀ x ∉ C₀, eval P _ f (w * u (Multiplicative.ofAdd x)) =
        Aubert.General.inducingRepresentation h hU A (bOf x) v)
    (hB : ∀ C : Set F, IsCompact C → ∃ B : Set F, IsCompact B ∧ MeasurableSet B ∧
      IsCompact {y | y * lam ∈ B} ∧ MeasurableSet {y | y * lam ∈ B} ∧ C ⊆ B ∧
      (∀ y, {y | y * lam ∈ B}.indicator (1 : F → ℂ) y - B.indicator 1 y ≠ 0 → y ∉ C₀) ∧
      ∫ y, ({y | y * lam ∈ B}.indicator 1 y - B.indicator 1 y) *
        LinearMap.trace ℂ A (Aubert.General.inducingRepresentation h hU A (bOf y)) ∂μ ≠ 0)
    (hψU : ∀ y : U,
      Aubert.General.inducingRepresentation h hU A ⟨y, h.unipotent_le y.2⟩ = LinearMap.id) :
    ¬ ∃ κ : ℂ, ∀ v : (Aubert.General.normalizedInductionFunctor h hU).obj A,
      ((Aubert.General.normalizedInductionFunctor h hU).obj A).representation z v - κ • v ∈
        Representation.Coinvariants.ker
          (((Aubert.General.normalizedInductionFunctor h hU).obj A).representation.comp
            U.subtype) := by
  rintro ⟨κ, hκ⟩
  have hrel : ∀ v : SmoothFunctions P (Aubert.General.inducingRepresentation h hU A),
      smoothInduced P _ z v - κ • v ∈
        Representation.Coinvariants.ker ((smoothInduced P _).comp U.subtype) := hκ
  have huP : u.range ≤ P := by
    rw [huU]
    exact h.unipotent_le
  obtain ⟨f₀, hf₀⟩ := Langlands.Induction.OpenCell.exists_centralDifference_not_mem_ker P _ μ w u
    hu hcell huP hG z c hz lam hlam hzu z' c' hz' hwz m hscale 1 c (one_mul c)
    (by rw [one_mul]; exact hmass) hc bOf C₀ (fun v => by
      obtain ⟨f, -, hf'⟩ := hf v
      exact ⟨f, hf'⟩) hB
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : A)
  obtain ⟨f₁, hf₁, -⟩ := hf w₀
  have hκc : κ = c := scalar_eq_of_mem_coinvariants_ker P _ U h.unipotent_le hψU z c κ hz f₁
    (by rw [hf₁]; exact hw₀) (hrel f₁)
  apply hf₀
  rw [huU, one_smul, ← hκc]
  exact hrel f₀

end GenericNormalized

section Instance

open MeasureTheory Induction

universe uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (projection σ)) (t : Fin (r - 1))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
  (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 10000000 in
include hA hσ hskew hrad hε in
/-- **Non-split rank-one Jacquet modules.** Let `t` be a simple root with coordinates `i < j`,
let `τ` be a nonzero finite-dimensional smooth representation of the covered torus on which a
coefficient `a` acts by `ε a` for a faithful `ε`, and on which the power section
`s(diag(d^n))` acts by `χ d` for a character `χ` trivial on the coroot `α^∨_{ij}`. If
`d_i / d_j` is a uniformizer, then `s(diag(d^n))` does not act by a scalar on the normalized
Jacquet module `r^{t}_∅ i^{t}_∅ τ` of the covered Levi of `t`. -/
theorem kpRankOne_jacquet_not_scalar
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ ∅)) [Module.Finite ℂ τ] [Nontrivial τ]
    (hgen : letI : TopologicalSpace σ.Extension := D.topology
      ∀ a, τ.representation ⟨inl σ a, inl_mem_kpStandardLevi σ ∅ a⟩ = (ε a : ℂ) • LinearMap.id)
    (χ : (Fin r → Fˣ) →* ℂˣ)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ d : Fin r → Fˣ, τ.representation ⟨sectionMap σ (diagonalUnits (d ^ n)),
        sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ = (χ d : ℂ) • LinearMap.id)
    (hroot : ∀ η, χ (kpRootDiagonal (rootLow t) (rootHigh t) η) = 1)
    (η : Fˣ) (hη : (LocalFieldData.ofInstances F).discreteValuation (η : F) = WithZero.exp (-1))
    (d : Fin r → Fˣ) (hd : d (rootLow t) / d (rootHigh t) = η) :
    letI : TopologicalSpace σ.Extension := D.topology
    ¬ ∃ c₀ : ℂ, ∀ e : (kpLeviJacquet.{u, max u uV} σ D hn
        (Finset.empty_subset ({t} : Finset _))).obj
        ((kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj τ),
      ((kpLeviJacquet.{u, max u uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj
        ((kpLeviInduction.{u, uV} σ D hn
          (Finset.empty_subset ({t} : Finset _))).obj τ)).representation
        ⟨sectionMap σ (diagonalUnits (d ^ n)),
          sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ e = c₀ • e := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have hLtop := kpStandardLevi_topology σ D hn {t}
  have : NonarchimedeanGroup (kpStandardLevi σ {t}) := hLtop.1
  have : LocallyCompactSpace (kpStandardLevi σ {t}) := hLtop.2.1
  have : T2Space (kpStandardLevi σ {t}) := hLtop.2.2.1
  rintro ⟨c₀, hc₀⟩
  have hij : rootLow t < rootHigh t := rootLow_lt_rootHigh t
  let h := kpRankOneBorelDecomposition σ hn D t
  let hU := kpRankOneRadical_isClosed σ hn D t
  let P := (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ {t})
  let U' := (kpStandardUnipotent σ D hn ∅).subgroupOf (kpStandardLevi σ {t})
  let A := (SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
    (kpStandardLevi_mono σ (Finset.empty_subset ({t} : Finset _))))).obj τ
  let ψ := Aubert.General.inducingRepresentation h hU A
  let zG : kpStandardLevi σ {t} :=
    ⟨sectionMap σ (diagonalUnits (d ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ {t} _⟩
  -- Step 1: the scalar action on the Jacquet module becomes a congruence modulo relations.
  have hrelX := leviNormalizedJacquet_exists_congr (kpStandardLevi_isClosed σ D hn {t})
    (kpStandardLevi_mono σ (Finset.empty_subset ({t} : Finset _)))
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.empty_subset ({t} : Finset _)))
    (kpStandardUnipotent_isClosed σ D hn ∅)
    ((kpLeviInduction.{u, uV} σ D hn (Finset.empty_subset ({t} : Finset _))).obj τ)
    ⟨sectionMap σ (diagonalUnits (d ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩
    c₀ hc₀
  clear hc₀
  let T := LocalFieldData.ofInstances F
  -- the inducing representation on the radical and on the Levi
  have hδU : Aubert.General.IsUnimodularModulus U' hU :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups U' hU
      (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn ∅ {t})
  have hψU : ∀ (y : kpStandardLevi σ {t}) (hy : y ∈ U'),
      ψ ⟨y, h.unipotent_le hy⟩ = LinearMap.id := fun y hy =>
    inducingRepresentation_apply_unipotent h hU A hδU ⟨y, hy⟩
  have hψM : ∀ (x : P) (hx : ((x : kpStandardLevi σ {t}) : σ.Extension) ∈ kpStandardLevi σ ∅),
      ψ x = ((HaarModulus.closedHalfCharacter U' hU P h.le_normalizer x : ℂˣ) : ℂ) •
        τ.representation ⟨_, hx⟩ := fun x hx =>
    inducingRepresentation_apply_levi h hU A x hx
  have hδdiag : ∀ (x : P) (e : Fin r → Fˣ),
      projection σ ((x : kpStandardLevi σ {t}) : σ.Extension) = diagonalUnits e →
      ((HaarModulus.closedHalfCharacter U' hU P h.le_normalizer x : ℂˣ) : ℂ) =
        ((NNReal.sqrt (T.normalizedAbsUnits (e (rootLow t) / e (rootHigh t)) : ℝ≥0) : ℝ) :
          ℂ) := by
    intro x e hx
    have := kpRankOne_closedRestrictCharacter σ hn D t x e hx
    simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
      Jacquet.positiveHalfCharacter_apply]
    rw [this]
  have hψdiag : ∀ (x : P) (e : Fin r → Fˣ),
      ((x : kpStandardLevi σ {t}) : σ.Extension) = sectionMap σ (diagonalUnits (e ^ n)) →
      ψ x = (((HaarModulus.closedHalfCharacter U' hU P h.le_normalizer x : ℂˣ) : ℂ) * χ e) •
        LinearMap.id := by
    intro x e hx
    have hmem : ((x : kpStandardLevi σ {t}) : σ.Extension) ∈ kpStandardLevi σ ∅ := by
      rw [hx]; exact sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _
    rw [hψM x hmem, ← smul_smul]
    congr 1
    have : (⟨_, hmem⟩ : kpStandardLevi σ ∅) =
        ⟨sectionMap σ (diagonalUnits (e ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ ∅ _⟩ :=
      Subtype.ext hx
    rw [this, hχ]
    rfl
  have hδpow : ∀ (x : P) (e : Fin r → Fˣ),
      ((x : kpStandardLevi σ {t}) : σ.Extension) = sectionMap σ (diagonalUnits (e ^ n)) →
      ((HaarModulus.closedHalfCharacter U' hU P h.le_normalizer x : ℂˣ) : ℂ) =
        ((NNReal.sqrt (T.normalizedAbsUnits ((e ^ n) (rootLow t) / (e ^ n) (rootHigh t)) :
          ℝ≥0) : ℝ) : ℂ) := by
    intro x e hx
    apply hδdiag x (e ^ n)
    rw [hx, NormalizedTwoCocycle.Extension.projection_sectionMap]
  -- the two diagonal power sections and the constants
  obtain ⟨d', hd'⟩ : ∃ d' : Fin r → Fˣ, d' = d ∘ Equiv.swap (rootLow t) (rootHigh t) :=
    ⟨_, rfl⟩
  have hdd : d' ∘ Equiv.swap (rootLow t) (rootHigh t) = d := by
    funext k
    simp [hd', Equiv.swap_apply_self]
  have hzPmem : (zG : σ.Extension) ∈ kpStandardParabolic σ ∅ :=
    mem_kpStandardParabolic_empty_of_projection σ
      (NormalizedTwoCocycle.Extension.projection_sectionMap σ _)
  let zP : P := ⟨zG, hzPmem⟩
  let zG' : kpStandardLevi σ {t} :=
    ⟨sectionMap σ (diagonalUnits (d' ^ n)), sectionMap_diagonalUnits_mem_kpStandardLevi σ {t} _⟩
  have hzPmem' : (zG' : σ.Extension) ∈ kpStandardParabolic σ ∅ :=
    mem_kpStandardParabolic_empty_of_projection σ
      (NormalizedTwoCocycle.Extension.projection_sectionMap σ _)
  let zP' : P := ⟨zG', hzPmem'⟩
  let q : ℝ≥0 := (T.normalizedAbsUnits (η ^ n) : ℝ≥0)
  have hq0 : q ≠ 0 := (T.normalizedAbsUnits (η ^ n)).ne_zero
  have hratio : (d ^ n) (rootLow t) / (d ^ n) (rootHigh t) = η ^ n := by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, hd]
  have hratio' : (d' ^ n) (rootLow t) / (d' ^ n) (rootHigh t) = (η ^ n)⁻¹ := by
    simp only [hd', Pi.pow_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [← div_pow, ← hd, ← inv_pow, inv_div]
  have hχdd : χ d' = χ d := by
    have h1 : χ d / χ d' = 1 := by
      rw [← map_div, hd', div_comp_swap_eq_kpRootDiagonal hij.ne, hroot]
    exact (div_eq_one.mp h1).symm
  let cz : ℂ := ((NNReal.sqrt q : ℝ) : ℂ) * (χ d : ℂ)
  let cz' : ℂ := ((NNReal.sqrt q⁻¹ : ℝ) : ℂ) * (χ d' : ℂ)
  have hz : ψ zP = cz • LinearMap.id := by
    rw [hψdiag zP d rfl, hδpow zP d rfl, hratio]
  have hz' : ψ zP' = cz' • LinearMap.id := by
    rw [hψdiag zP' d' rfl, hδpow zP' d' rfl, hratio', map_inv, Units.val_inv_eq_inv_val]
  -- conjugation of the root group by the power section, and by the Weyl element
  have hzu : ∀ x : F, kpLeviRootLift σ hn t (Multiplicative.ofAdd x) * (zP : kpStandardLevi σ {t}) =
      (zP : kpStandardLevi σ {t}) *
        kpLeviRootLift σ hn t (Multiplicative.ofAdd (x * ((η ^ n : Fˣ) : F)⁻¹)) := by
    intro x
    apply Subtype.ext
    simp only [Subgroup.coe_mul, kpLeviRootLift_coe]
    have hs₀ : projection σ (sectionMap σ (diagonalUnits (d ^ n)))⁻¹ =
        diagonalUnits (d ^ n)⁻¹ := by
      rw [map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap, map_inv]
    have hconj := conj_kpRootLift_diagonal σ hn hij (sectionMap σ (diagonalUnits (d ^ n)))⁻¹
      (d ^ n)⁻¹ hs₀ x
    have hcoef : (((((d ^ n)⁻¹ (rootLow t) / (d ^ n)⁻¹ (rootHigh t) : Fˣ)) : F)) * x =
        x * ((η ^ n : Fˣ) : F)⁻¹ := by
      have : ((d ^ n)⁻¹ (rootLow t) / (d ^ n)⁻¹ (rootHigh t) : Fˣ) = (η ^ n)⁻¹ := by
        rw [Pi.inv_apply, Pi.inv_apply, inv_div_inv, ← inv_div, hratio]
      rw [this, Units.val_inv_eq_inv_val, mul_comm]
    rw [hcoef, inv_inv] at hconj
    change kpRootLift σ hn hij _ * sectionMap σ (diagonalUnits (d ^ n)) =
      sectionMap σ (diagonalUnits (d ^ n)) * kpRootLift σ hn hij _
    rw [← hconj]
    group
  have hwz : kpLeviRankOneWeyl σ hn t * (zP : kpStandardLevi σ {t}) =
      (zP' : kpStandardLevi σ {t}) * kpLeviRankOneWeyl σ hn t := by
    apply Subtype.ext
    have h' := kpRankOneWeyl_inv_conj_kpTorusPowerSection σ hn hij H c hA hσ d'
    rw [hdd] at h'
    change (kpRankOneWeyl σ hn hij)⁻¹ * sectionMap σ (diagonalUnits (d' ^ n)) *
      kpRankOneWeyl σ hn hij = sectionMap σ (diagonalUnits (d ^ n)) at h'
    change kpRankOneWeyl σ hn hij * sectionMap σ (diagonalUnits (d ^ n)) =
      sectionMap σ (diagonalUnits (d' ^ n)) * kpRankOneWeyl σ hn hij
    rw [← h']
    group
  -- the scalar balance
  have hsq : NNReal.sqrt q⁻¹ * q = NNReal.sqrt q := by
    have hpos : NNReal.sqrt q ≠ 0 := fun h0 => hq0 (NNReal.sqrt_eq_zero.mp h0)
    rw [NNReal.sqrt_inv]
    nth_rewrite 2 [← NNReal.mul_self_sqrt q]
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hmass : 1 * cz' * (((T.normalizedAbsUnits (η ^ n) : ℝ≥0) : ℝ) : ℂ) = cz := by
    simp only [cz, cz', hχdd, one_mul]
    rw [mul_right_comm, ← Complex.ofReal_mul, ← NNReal.coe_mul]
    exact congrArg (fun a : ℝ≥0 => ((a : ℝ) : ℂ) * (χ d : ℂ)) hsq
  have hb : cz ≠ 0 := by
    refine mul_ne_zero ?_ (Units.ne_zero _)
    have hpos : NNReal.sqrt q ≠ 0 := fun h0 => hq0 (NNReal.sqrt_eq_zero.mp h0)
    exact_mod_cast hpos
  -- the trace along the cell
  let K : ℂ := (Module.finrank ℂ τ : ℂ) * (ε (kpRankOneCoefficient σ hn hij 1) : ℂ)
  have hK : K ≠ 0 := mul_ne_zero (by exact_mod_cast Module.finrank_pos.ne') (Units.ne_zero _)
  have htrace : ∀ y : Fˣ, LinearMap.trace ℂ τ (ψ (kpRankOneCellBorel σ hn t (y : F))) =
      (((((T.normalizedAbsUnits y : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) *
        (if ∃ ξ : Fˣ, ξ ^ n = y then K else 0) := by
    intro y
    have hy0 : (y : F) ≠ 0 := y.ne_zero
    let uP : P := ⟨⟨kpRootLift σ hn hij (Multiplicative.ofAdd (-(y : F)⁻¹)),
      kpRootLift_mem_kpStandardLevi σ hn t _⟩, kpRootLift_mem_kpStandardParabolic σ hn t _⟩
    let hP : P := ⟨⟨kpRankOneTorusFactor σ hn hij (y : F),
      kpRankOneTorusFactor_mem_kpStandardLevi σ hn t hy0 {t}⟩,
      kpRankOneTorusFactor_mem_kpStandardParabolic σ hn t hy0⟩
    have hb : kpRankOneCellBorel σ hn t (y : F) = uP * hP := by
      apply Subtype.ext
      apply Subtype.ext
      exact kpRankOneCellBorel_coe σ hn t hy0
    have huU : (uP : kpStandardLevi σ {t}) ∈ U' := kpRootLift_mem_kpStandardUnipotent σ hn t D _
    have hψu : ψ uP = LinearMap.id := hψU _ huU
    rw [hb, ψ.map_mul, hψu, ← Module.End.one_eq_id, one_mul,
      hψM hP (kpRankOneTorusFactor_mem_kpStandardLevi σ hn t hy0 ∅),
      hδdiag hP _ (projection_kpRankOneTorusFactor σ hn hij hy0), LinearMap.map_smul,
      smul_eq_mul]
    have htr := trace_kpRankOneTorusFactor σ hn t H c hA hσ hskew hrad ε hε τ.representation
      hgen χ hχ hroot y
    rw [htr]
    congr 1
    -- the half modulus at the torus factor
    have hx : (Units.mk0 (y : F) hy0)⁻¹ = y⁻¹ := by rw [Units.mk0_val]
    rw [kpRootDiagonal_apply_left hij.ne, kpRootDiagonal_apply_right hij.ne, hx, inv_inv,
      div_eq_mul_inv, ← mul_inv, map_inv]
    have hsq2 : (T.normalizedAbsUnits (y * y) : ℝ≥0) =
        ((T.normalizedAbsUnits y : ℝ≥0)) ^ 2 := by
      rw [map_mul, Units.val_mul, sq]
    rw [Units.val_inv_eq_inv_val, hsq2, ← inv_pow, NNReal.sqrt_sq, NNReal.coe_inv]
  -- Haar measure on the field
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μ : MeasureTheory.Measure F := MeasureTheory.Measure.addHaar
  -- test vectors along the cell
  have hAfin : Module.Finite ℂ A := inferInstanceAs (Module.Finite ℂ τ)
  have hψs : IsSmooth ψ :=
    (isSmooth_twist_iff _ _ (HaarModulus.isOpen_ker_closedHalfCharacter _ hU P h.le_normalizer)).mpr
      (isSmooth_comp h.projection
        (continuous_kpStandardProjection_subgroupOf σ D hn (Finset.empty_subset ({t} : Finset _)))
        A.isSmooth)
  obtain ⟨C₀, hC₀, htest⟩ := exists_cell_testVectors P ψ hψs
    (fun x : F => kpLeviRankOneWeyl σ hn t * kpLeviRootLift σ hn t (Multiplicative.ofAdd x))
    (kpRankOneCellBorel σ hn t) (fun x : F => kpLeviLowerRootLift σ hn t x⁻¹)
    (fun K => by
      obtain ⟨C, hC, hCx⟩ := kpRankOne_cell_lower σ hn D t K
      exact ⟨C, hC, fun x hx =>
        ⟨kpLeviRankOneWeyl_mul_kpLeviRootLift σ hn t (hCx x hx).1, (hCx x hx).2⟩⟩)
  obtain ⟨k₀, hk₀⟩ := exists_additiveLattice_of_isCompact hC₀
  -- the annulus condition for the trace along the cell
  have hB : ∀ C : Set F, IsCompact C → ∃ B : Set F, IsCompact B ∧ MeasurableSet B ∧
      IsCompact {y | y * ((η ^ n : Fˣ) : F) ∈ B} ∧
      MeasurableSet {y | y * ((η ^ n : Fˣ) : F) ∈ B} ∧ C ⊆ B ∧
      (∀ y, {y | y * ((η ^ n : Fˣ) : F) ∈ B}.indicator (1 : F → ℂ) y - B.indicator 1 y ≠ 0 →
        y ∉ C₀) ∧
      ∫ y, ({y | y * ((η ^ n : Fˣ) : F) ∈ B}.indicator 1 y - B.indicator 1 y) *
        LinearMap.trace ℂ A (ψ (kpRankOneCellBorel σ hn t y)) ∂μ ≠ 0 := by
    intro C hC
    obtain ⟨B, h1, h2, h3, h4, h5, h6, h7⟩ := annulus_integral_ne_zero n η hη μ hn k₀
      (fun y => LinearMap.trace ℂ A (ψ (kpRankOneCellBorel σ hn t y))) K hK
      (fun ξ => by
        have := htrace (ξ ^ n)
        simp only [show (∃ ξ' : Fˣ, ξ' ^ n = ξ ^ n) from ⟨ξ, rfl⟩, ↓reduceIte] at this
        exact this.trans (mul_comm _ _))
      (fun (y : Fˣ) (hy : ¬ ∃ ξ : Fˣ, ξ ^ n = y) => by
        have := htrace y
        simp only [hy, ↓reduceIte, mul_zero] at this
        exact this) C hC
    exact ⟨B, h1, h2, h3, h4, h5, fun y hy hyC => h6 y hy (hk₀ hyC), h7⟩
  -- the open-cell criterion
  have hAnt : Nontrivial A := inferInstanceAs (Nontrivial τ)
  exact normalizedInduction_not_scalar_of_cell h hU A μ (kpLeviRankOneWeyl σ hn t)
    (kpLeviRootLift σ hn t) (continuous_kpLeviRootLift σ hn D t) (kpRankOne_cell σ hn D t)
    (range_kpLeviRootLift σ hn t D) (kpLeviRootLift_range_compactOpen σ hn D t)
    zP cz hz ((η ^ n : Fˣ) : F) (Units.ne_zero _) hzu zP' cz' hz' hwz _
    (integral_comp_mul_inv_unit μ (η ^ n)) (by rw [← one_mul cz']; exact hmass) hb
    (kpRankOneCellBorel σ hn t) C₀ htest hB (fun y => hψU y y.2) hrelX

end Instance

end Langlands.KazhdanPatterson
