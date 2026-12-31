import Langlands.Endoscopy.LieKernel.Existence
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.LieKernel.RegularProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.DensityProof
import Langlands.Endoscopy.LieKernel.WeylProof
import Langlands.Endoscopy.Weighted.LieClassChangeProof

/-! # Existence and uniqueness of the normalized Fourier kernel -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace ExistenceProof

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

omit [LocallyOfFiniteType G.X.hom] in
/-- The half discriminant is positive at regular elements. -/
theorem lieDiscriminantFactor_pos {x : Space G} (hx : Regular G x) :
    0 < lieDiscriminantFactor F x :=
  Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hx.1)

/-- The half discriminant is invariant under the adjoint action of rational points. -/
theorem lieDiscriminantFactor_smul (g : rationalPoints G) (x : Space G) :
    lieDiscriminantFactor F (g • x) = lieDiscriminantFactor F x := by
  unfold lieDiscriminantFactor
  rw [show lieDiscriminant F (g • x) = lieDiscriminant F x from
    lieDiscriminant_lieEquiv F (RationalLie.conjugation G g) x]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Conjugation by `g` carries the stabilizer of `x` onto that of `g • x`. -/
theorem sendsTorus_smul (x : Space G) (g : rationalPoints G) : SendsTorus G x (g • x) g := by
  intro t
  simp only [torus, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul]
  exact (smul_left_cancel_iff g).symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- Joint local constancy at `(x, z)` gives local constancy in the second variable at `z`. -/
theorem eventually_snd {k : Space G → Space G → ℂ} {x z : Space G}
    (h : ∀ᶠ p : Space G × Space G in 𝓝 (x, z), k p.1 p.2 = k x z) :
    ∀ᶠ y in 𝓝 z, k x y = k x z :=
  ((continuous_const.prodMk continuous_id).tendsto z).eventually h

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- The indicator of a compact open and closed set is a test function. -/
theorem indicator_mem {S : Set (Space G)} (hc : IsCompact S) (ho : IsOpen S)
    (hcl : IsClosed S) :
    S.indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhatSubmodule (Space G) := by
  show IsLocallyConstant _ ∧ HasCompactSupport _
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : x ∈ S
    · exact ⟨S, ho, hx, fun y hy => by rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
    · exact ⟨Sᶜ, hcl.isOpen_compl, hx, fun y hy => by
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩
  · exact HasCompactSupport.intro' hc hcl fun x hx => Set.indicator_of_notMem hx _

/-- The kernel built from an ambient density `d` and a normalization `N` of the measures:
`k(x, z) = b(z) / a · |D(z)|^{1/2} · d(x, z)`. -/
theorem isKernel_of [CharZero F]
    (hG : IsConnectedReductive G) (B : Pairing G) (dg : Ambient G) (m : Measures G dg)
    (hm : CoherentMeasures G dg m) (N : (Kernel.mk (ψ := ψ) B dg m 0).Normalization)
    (d : Space G → Space G → ℂ)
    (hd0 : ∀ x z, (¬ Regular G x ∨ ¬ Regular G z) → d x z = 0)
    (hdlc : ∀ x z, Regular G x → Regular G z →
      ∀ᶠ p : Space G × Space G in 𝓝 (x, z), d p.1 p.2 = d x z)
    (hdinv : ∀ (g h : rationalPoints G) x z, d (g • x) (h • z) = d x z)
    (hdrep : ∀ x, Regular G x → ∀ f : SchwartzBruhat (Space G),
      Integrable (fun z => f.val z * d x z) (Kernel.mk (ψ := ψ) B dg m 0).dx ∧
      (Kernel.mk (ψ := ψ) B dg m 0).J x ((Kernel.mk (ψ := ψ) B dg m 0).hat f) =
        ∫ z, f.val z * d x z ∂(Kernel.mk (ψ := ψ) B dg m 0).dx) :
    (Kernel.mk (ψ := ψ) B dg m
      (fun x z => ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z)).IsKernel := by
  set k : Space G → Space G → ℂ :=
    fun x z => ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z with hk
  set P : Kernel G ψ := Kernel.mk B dg m k with hP
  let N₁ : P.Normalization := ⟨N.a, N.b, N.positive, N.ambient, N.toralPositive, N.toral⟩
  obtain ⟨hcart, hweyl⟩ := cartans G hG
  obtain ⟨huniq, hbinv, hblc⟩ := (RegularProof.regular.2 G hG ψ P hm).2 N₁
  have hbinv' : ∀ x y, Regular G x → Regular G y → ∀ g, SendsTorus G x y g → N.b x = N.b y :=
    hbinv
  have hblc' : ∀ x, Regular G x → ∀ᶠ y in 𝓝 x, N.b y = N.b x := hblc
  have hloc := (RegularProof.regular.1 G hG).2.2
  have hdens : ∀ (N' : P.Normalization) x z, P.density N' x z = d x z := by
    intro N' x z
    by_cases hz : Regular G z
    · have ha : N'.a = N.a := (huniq N').1
      have hb : N'.b z = N.b z := (huniq N').2 z hz
      have ha0 : N.a ≠ 0 := N.positive.ne'
      have hb0 : N.b z ≠ 0 := (N.toralPositive z hz).ne'
      have hδ0 : lieDiscriminantFactor F z ≠ 0 := (lieDiscriminantFactor_pos hz).ne'
      show ((N'.a / N'.b z / lieDiscriminantFactor F z : ℝ) : ℂ) *
        (((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z) = d x z
      rw [ha, hb, ← mul_assoc, ← Complex.ofReal_mul,
        show N.a / N.b z / lieDiscriminantFactor F z * (N.b z / N.a * lieDiscriminantFactor F z)
          = 1 by field_simp, Complex.ofReal_one, one_mul]
    · have h0 : d x z = 0 := hd0 x z (Or.inr hz)
      show ((N'.a / N'.b z / lieDiscriminantFactor F z : ℝ) : ℂ) *
        (((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z) = d x z
      rw [h0, mul_zero, mul_zero]
  refine
    { reductive := hG
      coherent := hm
      cartans := hcart
      weyl := hweyl
      haar := ?_
      normalization := ⟨N₁⟩
      converges := Kernel.converges hG P
      integration := (weyl G hG ψ P hm).1
      zero := ?_
      locallyConstant := ?_
      invariant := ?_
      represents := ?_
      expansion := ?_ }
  · intro x hx
    obtain ⟨m', -, h⟩ := (orbitMeasures G hG ψ B).2 dg
    exact (h x hx).1
  · intro x z h
    show ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z = 0
    rw [hd0 x z h, mul_zero]
  · intro x z hx hz
    have e₁ := hdlc x z hx hz
    have e₂ := (continuous_snd.tendsto (x, z)).eventually (hblc' z hz)
    have e₃ := (continuous_snd.tendsto (x, z)).eventually (hloc z hz).2
    filter_upwards [e₁, e₂, e₃] with p hp₁ hp₂ hp₃
    show ((N.b p.2 / N.a * lieDiscriminantFactor F p.2 : ℝ) : ℂ) * d p.1 p.2 =
      ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z
    rw [hp₁, hp₂, hp₃.2.1]
  · intro g h x z
    show ((N.b (h • z) / N.a * lieDiscriminantFactor F (h • z) : ℝ) : ℂ) * d (g • x) (h • z) =
      ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z
    rw [hdinv g h x z]
    by_cases hd : d x z = 0
    · rw [hd, mul_zero, mul_zero]
    · have hz : Regular G z := by
        by_contra hz
        exact hd (hd0 x z (Or.inr hz))
      have hhz : Regular G (h • z) := by
        by_contra hhz
        exact hd ((hdinv g h x z).symm.trans (hd0 _ _ (Or.inr hhz)))
      rw [lieDiscriminantFactor_smul, ← hbinv' z (h • z) hz hhz h (sendsTorus_smul z h)]
  · intro N' x hx f
    rw [show P.density N' x = d x from funext (hdens N' x)]
    exact hdrep x hx f
  · intro C x hx f
    have hinv : ∀ (g : rationalPoints G) z, d x (g • z) = d x z := fun g z => by
      simpa only [one_smul] using hdinv 1 g x z
    have hzero : ∀ z, ¬ Regular G z → d x z = 0 := fun z hz => hd0 x z (Or.inr hz)
    have hlc : ∀ z, Regular G z → ∀ᶠ y in 𝓝 z, d x y = d x z := fun z hz =>
      eventually_snd (hdlc x z hx hz)
    have h := (weyl G hG ψ P hm).2 N₁ C f (d x) hinv hzero hlc (hdrep x hx f).1
    have e : P.J x (P.hat f) = ∫ z, f.val z * d x z ∂P.dx := (hdrep x hx f).2
    have hφ : (fun z => P.J z f * P.iHat x z) =
        fun z => ((N₁.b z / N₁.a * lieDiscriminantFactor F z : ℝ) : ℂ) * P.J z f * d x z := by
      funext z
      show P.J z f * (((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * d x z) =
        ((N.b z / N.a * lieDiscriminantFactor F z : ℝ) : ℂ) * P.J z f * d x z
      ring
    rw [e, hφ]
    exact h

/-- The self-dual measure of a kernel is an additive Haar measure. -/
theorem dx_isAddHaarMeasure (P : Kernel G ψ) : P.dx.IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  exact isAddHaarMeasure_selfDualMeasure
    (UnitConjugation.isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric
      P.pairing.nonsingular)

/-- Two coefficient functions satisfying the kernel conditions for the same pairing, group
measure and torus measures coincide. -/
theorem eq_of_isKernel [CharZero F]
    (hG : IsConnectedReductive G) (B : Pairing G) (dg : Ambient G) (m : Measures G dg)
    (hm : CoherentMeasures G dg m) {k₁ k₂ : Space G → Space G → ℂ}
    (h₁ : (Kernel.mk (ψ := ψ) B dg m k₁).IsKernel)
    (h₂ : (Kernel.mk (ψ := ψ) B dg m k₂).IsKernel) : k₁ = k₂ := by
  funext x z
  by_cases hxz : Regular G x ∧ Regular G z
  swap
  · rw [not_and_or] at hxz
    exact (h₁.zero x z hxz).trans (h₂.zero x z hxz).symm
  obtain ⟨hx, hz⟩ := hxz
  set P₁ : Kernel G ψ := Kernel.mk B dg m k₁ with hP₁
  set P₂ : Kernel G ψ := Kernel.mk B dg m k₂ with hP₂
  obtain ⟨N⟩ := h₁.normalization
  let N₂ : P₂.Normalization := ⟨N.a, N.b, N.positive, N.ambient, N.toralPositive, N.toral⟩
  set c : ℝ := N.a / N.b z / lieDiscriminantFactor F z with hc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (div_pos N.positive (N.toralPositive z hz)) (lieDiscriminantFactor_pos hz)).ne'
  have hb : ∀ᶠ y in 𝓝 z, N.b y = N.b z :=
    ((RegularProof.regular.2 G hG ψ P₁ hm).2 N).2.2 z hz
  have hδ := ((RegularProof.regular.1 G hG).2.2 z hz).2
  have e₁ : ∀ᶠ y in 𝓝 z, k₁ x y = k₁ x z :=
    eventually_snd (k := k₁) (h₁.locallyConstant x z hx hz)
  have e₂ : ∀ᶠ y in 𝓝 z, k₂ x y = k₂ x z :=
    eventually_snd (k := k₂) (h₂.locallyConstant x z hx hz)
  have hU : ∀ᶠ y in 𝓝 z, P₁.density N x y = (c : ℂ) * k₁ x z ∧
      P₂.density N₂ x y = (c : ℂ) * k₂ x z := by
    filter_upwards [hb, hδ, e₁, e₂] with y hy₁ hy₂ hy₃ hy₄
    refine ⟨?_, ?_⟩
    · show ((N.a / N.b y / lieDiscriminantFactor F y : ℝ) : ℂ) * k₁ x y = (c : ℂ) * k₁ x z
      rw [hy₁, hy₂.2.1, hy₃]
    · show ((N.a / N.b y / lieDiscriminantFactor F y : ℝ) : ℂ) * k₂ x y = (c : ℂ) * k₂ x z
      rw [hy₁, hy₂.2.1, hy₄]
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have h0 : ∀ᶠ w in 𝓝 (0 : Space G),
      P₁.density N x (z + w) = (c : ℂ) * k₁ x z ∧ P₂.density N₂ x (z + w) = (c : ℂ) * k₂ x z :=
    ((continuous_const.add continuous_id : Continuous fun w : Space G => z + w).tendsto' 0 z
      (add_zero z)).eventually hU
  obtain ⟨L, hLc, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset _ h0
  set S : Set (Space G) := (fun y => y - z) ⁻¹' (L : Set (Space G)) with hS
  have hSo : IsOpen S := hLo.preimage (continuous_sub_right z)
  have hScl : IsClosed S :=
    (AddSubgroup.isClosed_of_isOpen L hLo).preimage (continuous_sub_right z)
  have hSc : IsCompact S := (Homeomorph.subRight z).isCompact_preimage.mpr hLc
  have hzS : z ∈ S := by
    show z - z ∈ L
    rw [sub_self]
    exact L.zero_mem
  have hQ : ∀ y ∈ S, P₁.density N x y = (c : ℂ) * k₁ x z ∧
      P₂.density N₂ x y = (c : ℂ) * k₂ x z := fun y hy => by
    have h := hLU hy
    rwa [Set.mem_ofPred_eq, add_sub_cancel] at h
  let f : SchwartzBruhat (Space G) :=
    ⟨S.indicator (fun _ => (1 : ℂ)), indicator_mem hSc hSo hScl⟩
  have hint₁ : (fun y => f.val y * P₁.density N x y) =
      S.indicator (fun _ => (c : ℂ) * k₁ x z) := by
    funext y
    by_cases hy : y ∈ S
    · show S.indicator (fun _ => (1 : ℂ)) y * _ = _
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul, (hQ y hy).1]
    · show S.indicator (fun _ => (1 : ℂ)) y * _ = _
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have hint₂ : (fun y => f.val y * P₂.density N₂ x y) =
      S.indicator (fun _ => (c : ℂ) * k₂ x z) := by
    funext y
    by_cases hy : y ∈ S
    · show S.indicator (fun _ => (1 : ℂ)) y * _ = _
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul, (hQ y hy).2]
    · show S.indicator (fun _ => (1 : ℂ)) y * _ = _
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have eJ : P₁.J x (P₁.hat f) = P₂.J x (P₂.hat f) := rfl
  have e := ((h₁.represents N x hx f).2.symm.trans eJ).trans (h₂.represents N₂ x hx f).2
  rw [hint₁, hint₂, integral_indicator_const _ hSo.measurableSet,
    integral_indicator_const _ hSo.measurableSet] at e
  have : P₁.dx.IsAddHaarMeasure := dx_isAddHaarMeasure P₁
  have hμ : P₁.dx.real S ≠ 0 :=
    (ENNReal.toReal_pos (hSo.measure_pos P₁.dx ⟨z, hzS⟩).ne' hSc.measure_lt_top.ne).ne'
  have e' : (P₁.dx.real S : ℂ) * ((c : ℂ) * k₁ x z) = (P₁.dx.real S : ℂ) * ((c : ℂ) * k₂ x z) := by
    rw [← Complex.real_smul, ← Complex.real_smul]
    exact e
  exact mul_left_cancel₀ hc0 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hμ) e')

/-- The ambient Fourier density determines a unique normalized Fourier kernel. -/
theorem kernelExistence_of_density (hD : DensityStatement.{u}) : KernelExistenceStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ B dg m hm
  obtain ⟨N⟩ := (RegularProof.regular.2 G hG ψ (Kernel.mk B dg m 0) hm).1
  obtain ⟨d, hd0, hdlc, hdinv, hdrep, -⟩ := hD G hG ψ (Kernel.mk B dg m 0) hm
  have hk := isKernel_of hG B dg m hm N d hd0 hdlc hdinv hdrep
  exact ⟨_, hk, fun k hk' => eq_of_isKernel hG B dg m hm hk' hk⟩

end ExistenceProof

/-- For every coherent system of measures there is a unique normalized Fourier
kernel, including its values off the regular pairs. -/
theorem kernelExistence : KernelExistenceStatement.{u} :=
  ExistenceProof.kernelExistence_of_density density

end Langlands.Endoscopy.LieKernel
