import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMeasure

/-! # Change of representative for entire Jacquet families -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory

universe u v l

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
  (p : Product a b w) (σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup)

private theorem reverse_levi (m : S.zeroLeviSubgroup) :
    p.z * w.levi m = a.levi (b.levi m) * p.z := by
  have h := congrArg (fun g => p.z * g * p.z) (p.levi_eq m)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel_right] using h

private theorem unalign_mem (t : S.ComplexDual) (F : S.normalizedInductionSmooth (w.act σ) t) :
    (fun g => σ.action p.z (F.val g)) ∈ S.normalizedInductionSmooth (b.act (a.act σ)) t := by
  constructor
  · obtain ⟨D, hd, hc, he⟩ := F.property.1
    refine ⟨fun l g => σ.action p.z (D l g), ?_, fun l => (σ.action p.z).continuous.comp (hc l), ?_⟩
    · simp only [hd]
    · exact fun X l g => ((σ.action p.z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (he X l g)
  · intro g m X n
    dsimp only
    rw [F.property.2, map_smul]
    congr 1
    exact congrArg (fun L => L (F.val g)) (show σ.action p.z *
      σ.action (w.levi (S.coverMIdHom m⁻¹)) =
      σ.action (a.levi (b.levi (S.coverMIdHom m⁻¹))) * σ.action p.z by
        rw [← map_mul, ← map_mul, p.reverse_levi])

/-- Undo the representative correction on the target at any split parameter. -/
def unalign (t : S.ComplexDual) : (Ind S (w.act σ) t).IntertwiningMap (Ind S (b.act (a.act σ)) t) where
  toLinearMap :=
    { toFun := fun F => ⟨_, p.unalign_mem σ t F⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun _ => map_smul _ c _) }
  isIntertwining' _ := rfl

theorem unalign_apply (t : S.ComplexDual) (F : S.normalizedInductionSmooth (w.act σ) t) (g : G) :
    (p.unalign σ t F).val g = σ.action p.z (F.val g) := rfl

include p in
theorem parameter_eq (ν : P.ComplexDual) : w.parameter ν = b.parameter (a.parameter ν) :=
  LinearMap.ext fun X => congrArg ν (p.split_eq X)

theorem unalign_align_val (ν : P.ComplexDual)
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) :
    (p.unalign σ (w.parameter ν) (p.align σ ν F)).val = F.val := by
  funext g
  change (σ.action p.z * σ.action p.z⁻¹) (F.val g) = F.val g
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {d : JacquetCell U}
  {ω : Module.Dual ℂ σ.Space} {k : ℂ}
  {Ω : ∀ t, Whittaker.functionals U χ (Ind S (b.act (a.act σ)) t)}

/-- Pull the iterated family back to the chosen representative and divide by
its eigenvalue on the inducing functional. -/
def alignedFamily (k : ℂ) (Ω : ∀ t, Whittaker.functionals U χ (Ind S (b.act (a.act σ)) t))
    (t : S.ComplexDual) : Whittaker.functionals U χ (Ind S (w.act σ) t) :=
  k⁻¹ • Whittaker.functionalsComap (p.unalign σ t) (Ω t)

theorem alignedFamily_entire (hk : k ≠ 0) (hz : ∀ v, ω (σ.action p.z v) = k * ω v)
    (he : EntireJacquet d χ (b.act (a.act σ)) ω Ω) :
    EntireJacquet d χ (w.act σ) ω (p.alignedFamily σ k Ω) where
  chamber := by
    obtain ⟨u, hu⟩ := he.chamber
    refine ⟨u, fun t ht F => ?_⟩
    obtain ⟨hi, h⟩ := hu t ht (p.unalign σ t F)
    have eq : integrand (σ := w.act σ) d χ ω F =
        fun n => k⁻¹ * integrand (σ := b.act (a.act σ)) d χ ω (p.unalign σ t F) n := by
      funext n
      simp only [integrand, unalign_apply, hz, mul_assoc, inv_mul_cancel_left₀ hk]
    rw [eq, integral_const_mul, h]
    exact ⟨hi.const_mul _, rfl⟩
  analytic q hq f hf := by
    have hl : Flat (b.act (a.act σ)) q (fun z => p.unalign σ (q z) (f z)) := by
      intro z g hg
      exact congrArg (σ.action p.z) (hf z g hg)
    exact analyticOnNhd_const.mul (he.analytic q hq _ hl)

omit [MeasurableSpace G] in
private theorem eval_eq {s t : S.ComplexDual} (h : s = t)
    (L : ∀ z, Whittaker.functionals U χ (Ind S (b.act (a.act σ)) z))
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) s)
    (H : S.normalizedInductionSmooth (b.act (a.act σ)) t) (e : F.val = H.val) :
    (L s).val F = (L t).val H := by
  subst t
  rw [show F = H from Subtype.ext e]

omit [MeasurableSpace G] in
theorem alignedFamily_align (ν : P.ComplexDual)
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) :
    (p.alignedFamily σ k Ω (w.parameter ν)).val (p.align σ ν F) =
      k⁻¹ * (Ω (b.parameter (a.parameter ν))).val F := by
  exact congrArg (k⁻¹ * ·) (eval_eq σ (p.parameter_eq ν) Ω _ _ (p.unalign_align_val σ ν F))

omit [MeasurableSpace G] in
theorem alignedFamily_nonzero (hk : k ≠ 0) (hn : ∀ t, Ω t ≠ 0) (t : S.ComplexDual) :
    p.alignedFamily σ k Ω t ≠ 0 := by
  let ν : P.ComplexDual := t.comp w.split.symm.toLinearMap
  have ht : w.parameter ν = t := LinearMap.ext fun X => congrArg t (w.split.symm_apply_apply X)
  rw [← ht]
  intro h
  apply hn (b.parameter (a.parameter ν))
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  have he := p.alignedFamily_align σ (Ω := Ω) (k := k) ν F
  rw [h] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero hk)

variable {σ} {x ν : P.ComplexDual} {r s : ℂ}
  {A : a.MeromorphicFamily σ x} {B : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {c j : JacquetCell U}

omit [MeasurableSpace G] in
theorem aligned_step (hk : k ≠ 0)
    {L : Whittaker.functionals U χ (Ind Q (a.act σ) (a.parameter ν))}
    (e : B.ComparisonAt (a.parameter ν) s L (Ω (b.parameter (a.parameter ν)))) :
    B.ComparisonAt (a.parameter ν) (s * k) L
      (Whittaker.functionalsComap (p.align σ ν) (p.alignedFamily σ k Ω (w.parameter ν))) := by
  refine ⟨e.regular, ?_⟩
  apply LinearMap.ext
  intro F
  rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul,
    Whittaker.functionalsComap_apply, p.alignedFamily_align, mul_assoc, mul_inv_cancel_left₀ hk]
  exact e.eval F

/-- Join two Jacquet comparisons at a common intermediate cell. The right
correction to the product representative contributes the eigenvalue `k`. -/
theorem jacquetComparison_join
    (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
    (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)
    (hσ : σ.IsUnitary) (hk : k ≠ 0) (hz : ∀ v, ω (σ.action p.z v) = k * ω v)
    (hA : A.JacquetComparison ν r c j χ ω) (hB : B.JacquetComparison (a.parameter ν) s j d χ ω) :
    (p.joinFamily A B had hbd).JacquetComparison ν (r * (s * k)) c d χ ω := by
  obtain ⟨Ω₀, Ω₁, h₀, ⟨h₁, _⟩, e⟩ := hA
  obtain ⟨L, Ω₂, ⟨hL, _⟩, ⟨h₂, hn⟩, e'⟩ := hB
  rw [hL.unique h₁] at e'
  exact ⟨Ω₀, p.alignedFamily σ k Ω₂, h₀,
    ⟨p.alignedFamily_entire σ hk hz h₂, p.alignedFamily_nonzero σ hk hn⟩,
    p.comparison_join had hbd hσ e (p.aligned_step hk e')⟩

variable [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
  [BorelSpace a.domain] [BorelSpace b.domain] [BorelSpace w.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ]
  [SFinite μ] [SFinite η]
  {f h : P.ComplexDual → ℂ} {g : Q.ComplexDual → ℂ} {W : Set P.ComplexDual}
  {N : w.MeromorphicFamily σ x}

/-- Transfer the joined comparison to an independently normalized Weyl integral. -/
theorem jacquetComparison_of_integrals (hσ : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hν : ∀ X, (ν X).re = 0) (hk : k ≠ 0) (hz : ∀ v, ω (σ.action p.z v) = k * ω v)
    (hμ : a.MeasureLaw μ) (hη : b.MeasureLaw η) (hξ : w.MeasureLaw ξ)
    (hn : a.NoCancellation b) (hp : MeasurePreserving p.chart (μ.prod η) ξ)
    (hA : A.ByIntegral μ f) (hB : B.ByIntegral η g) (hN : N.ByIntegral ξ h)
    (ho : IsOpen W) (hne : W.Nonempty) (hf : ∀ t ∈ W, h t = f t * g (a.parameter t))
    (qA : A.JacquetComparison ν r c j χ ω) (qB : B.JacquetComparison (a.parameter ν) s j d χ ω) :
    N.JacquetComparison ν (r * (s * k)) c d χ ω := by
  have had := Q.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (a.act_irreducible hi) (a.act_unitary hσ)
  have hbd := S.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (b.act_irreducible (a.act_irreducible hi)) (b.act_unitary (a.act_unitary hσ))
  obtain ⟨Ω₀, Ω₂, h₀, h₂, e⟩ := p.jacquetComparison_join had hbd hσ hk hz qA qB
  obtain ⟨_, _, J, hJ, hAJ⟩ := hA
  obtain ⟨_, _, K, hK, hBK⟩ := hB
  obtain ⟨_, he, L, hL, hNL⟩ := hN
  have hj := p.normalizedBy_join had hbd hσ hμ hη hξ a.hasOppositeRepresentatives
    b.hasOppositeRepresentatives w.hasOppositeRepresentatives hn hp hJ hK hL he ho hne hf hAJ hBK
  exact ⟨Ω₀, Ω₂, h₀, h₂, e.transfer hσ (hj.agrees.trans hNL.agrees.symm)
    (hNL.regular.at_imaginary hν)⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product
