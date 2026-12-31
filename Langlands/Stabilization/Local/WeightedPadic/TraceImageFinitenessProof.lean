import Langlands.Stabilization.Local.WeightedPadic.TraceImageFiniteness
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.CuspidalSupport.RationalNormKernelCentralFiniteIndex
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Category.Twist
import Langlands.Representation.Unitary.Twist
import Langlands.BaseChange.TwistedCharacter.CentralSlices
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Normalizing primitive pairs by central translations -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart Generation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}

/-- Any unitary character of a full lattice is a phase evaluated on multiples. -/
private theorem phase_on_multiples (h : FullLattice Γ) {n : ℕ} (hn : n ≠ 0)
    (χ : AddChar Γ ℂ) (hu : ∀ y, ‖χ y‖ = 1) :
    ∃ s : RealTorus Γ, ∀ x : Γ, phase (n • x) s = χ x := by
  obtain ⟨k, b, rfl⟩ := h
  let Λ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let d : Module.Basis (Fin k) ℤ Λ := b.restrictScalars ℤ
  let l := b.constr ℝ (fun i => (χ (d i)).arg / n)
  let s : RealTorus Λ := QuotientAddGroup.mk l
  let ψ : AddChar Λ ℂ := {
    toFun := fun x => phase (n • x) s
    map_zero_eq_one' := by simp [phase]
    map_add_eq_mul' := by intro x y; simp [phase, smul_add, add_mul, Complex.exp_add] }
  have hb (i : Fin k) : ψ (d i) = χ (d i) := by
    change phase (n • d i) (QuotientAddGroup.mk l) = _
    have he : l (d i : B) = (χ (d i)).arg / n := by
      change l (b.restrictScalars ℤ i : B) = _
      rw [Module.Basis.restrictScalars_apply]
      exact b.constr_basis ℝ _ i
    rw [phase_mk, AddSubgroup.coe_nsmul, map_nsmul, he, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I (χ (d i))
  refine ⟨s, fun x => ?_⟩
  change ψ x = χ x
  have hx : x ∈ Submodule.span ℤ (Set.range d) := by rw [d.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | zero => simp
  | add x y _ _ hx hy => rw [ψ.map_add_eq_mul, χ.map_add_eq_mul, hx, hy]
  | smul a x _ hx => rw [ψ.map_zsmul_eq_zpow, χ.map_zsmul_eq_zpow, hx]

/-- The normalized sum of characters of the quotient by the multiples. -/
private theorem weight (h : FullLattice Γ) {n : ℕ} (hn : n ≠ 0) :
    ∃ p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun y => phase y s),
      p 0 = 1 ∧ ∀ y, p y ≠ 0 → ∃ x : Γ, n • x = y := by
  have : AddGroup.FG Γ := by
    obtain ⟨k, b, rfl⟩ := h
    exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis (b.restrictScalars ℤ))
  let L := (nsmulAddMonoidHom (α := Γ) n).range
  have : L.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg Γ hn
  let Q := Γ ⧸ L
  let q : Γ →+ Q := QuotientAddGroup.mk' L
  let a : Γ → ℂ := ∑ χ : AddChar Q ℂ, fun y => χ (q y)
  have ha (y) : a y ≠ 0 ↔ q y = 0 := by
    simp only [a, Finset.sum_apply, AddChar.sum_apply_ne_zero_iff_eq_zero]
  refine ⟨(a 0)⁻¹ • a, Submodule.smul_mem _ _ ?_, inv_mul_cancel₀ ((ha 0).2 (map_zero _)), ?_⟩
  · refine Submodule.sum_mem _ fun χ _ => Submodule.subset_span ?_
    obtain ⟨s, hs⟩ := phase_on_multiples h one_ne_zero (χ.compAddMonoidHom q)
      (fun y => χ.norm_apply (q y))
    exact ⟨s, funext fun y => by simpa using hs y⟩
  · intro y hy
    have hay : a y ≠ 0 := right_ne_zero_of_mul hy
    exact (QuotientAddGroup.eq_zero_iff y).mp ((ha y).mp hay)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (e : Weighted.HeightImage M.α ≃+ Γ)

/-- A homomorphism into the centre lifting multiplication by a positive integer. -/
private theorem central_lifts (h : FullLattice Γ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ c : Γ →+ Additive (Subgroup.center (rationalPoints M.G)),
      ∀ x, e ((Weighted.twistedHeight M.α).height (c x).toMul.val) = n • x := by
  let H := Plancherel.rationalCommonNormKernel M.G ⊔ Subgroup.center (rationalPoints M.G)
  have : H.FiniteIndex := CuspidalSupport.rationalCommonNormKernel_sup_center_finiteIndex
    F M.G M.D.reductive
  let p := e.toAddMonoidHom.comp (Weighted.twistedLog M.α).rangeRestrict
  have hp (x : Γ) : ∃ z : Subgroup.center (rationalPoints M.G),
      p (Additive.ofMul z.val) = H.index • x := by
    obtain ⟨g, hg⟩ := (Weighted.twistedLog M.α).rangeRestrict_surjective (e.symm x)
    have hg' : p g = x := (congrArg e hg).trans (e.apply_symm_apply _)
    obtain ⟨a, ha, z, hz, haz⟩ := Subgroup.mem_sup_of_normal_right.mp (H.pow_index_mem g.toMul)
    have ha' : p (Additive.ofMul a) = 0 := by
      apply (map_eq_zero_iff e e.injective).mpr
      apply Subtype.ext
      funext χ
      change (localHeight M.G a).toAdd χ.val = 0
      rw [← Plancherel.rationalNormLogarithm_ker, MonoidHom.mem_ker] at ha
      simp [localHeight_apply, ha]
    refine ⟨⟨z, hz⟩, ?_⟩
    have hh := congrArg (fun r => p (Additive.ofMul r)) haz
    simpa only [ofMul_mul, ofMul_pow, ofMul_toMul,
      map_add, ha', zero_add, map_nsmul, hg'] using hh
  choose z hz using hp
  obtain ⟨k, b, rfl⟩ := h
  let d := b.restrictScalars ℤ
  let : CommGroup (Subgroup.center (rationalPoints M.G)) :=
    { (inferInstance : Group (Subgroup.center (rationalPoints M.G))) with
      mul_comm := fun z t => Subtype.ext (Subgroup.mem_center_iff.mp t.property z) }
  let c := d.constr ℤ fun i => Additive.ofMul (z (d i))
  let a := p.comp (Subgroup.center (rationalPoints M.G)).subtype.toAdditive
  have hc : a.toIntLinearMap.comp c =
      (nsmulAddMonoidHom (α := (Submodule.span ℤ (Set.range b)).toAddSubgroup) H.index).toIntLinearMap := by
    apply d.ext
    intro i
    rw [LinearMap.comp_apply, show c (d i) = Additive.ofMul (z (d i)) from d.constr_basis ℤ _ i]
    exact hz (d i)
  refine ⟨H.index, Subgroup.FiniteIndex.index_ne_zero, c.toAddMonoidHom, fun x => ?_⟩
  simp only [HeightChart.height, Weighted.twistedHeight, zero_add]
  exact LinearMap.congr_fun hc x

/-- Untwist both maps of a subquotient and then twist the resulting tempered
irreducible back. -/
private theorem tempered_twist (τ : TemperedOmega.{u} M) (χ : rationalPoints M.G →* ℂˣ)
    (ho : IsOpen (χ.ker : Set (rationalPoints M.G))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    TemperedConstituents M (τ.π.twist χ ho) := by
  have hi : IsOpen ((χ⁻¹).ker : Set (rationalPoints M.G)) := by
    rw [show (χ⁻¹).ker = χ.ker by ext g; simp]
    exact ho
  intro D E i p hinj hsur hE
  let A := equivOfRepresentationEq (twist_inv_twist χ τ.π.representation)
  have ht := τ.tempered (D.twist χ⁻¹ hi) (E.twist χ⁻¹ hi)
    (A.toIntertwiningMap.comp (twistIntertwining χ⁻¹ i)) (twistIntertwining χ⁻¹ p)
    (A.toLinearEquiv.injective.comp hinj) hsur
    ((SmoothRep.isIrreducible_twist_iff χ⁻¹ hi E).mpr hE)
  let : MeasurableSpace (rationalPoints M.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints M.G ⧸ Subgroup.center _) := ⟨rfl⟩
  simpa only [SmoothRep.twist_representation, twist_twist_inv] using
    isTemperedModCenter_unitaryTwist χ ho hu Measure.haar ht

private theorem height_char (s : RealTorus Γ) (g : rationalPoints M.G) :
    (heightCharacter (heightCoordinates (Weighted.twistedHeight M.α) e 0).linear s g : ℂ) =
      phase (e ((Weighted.twistedHeight M.α).height g)) s := by
  simp only [HeightChart.height, Weighted.twistedHeight, zero_add]
  rfl

set_option maxHeartbeats 800000 in
/-- Replace an irreducible pair by a twist on which all the chosen lifts
act as the identity. Its twist class still contains the original one. -/
private theorem normalize (h : FullLattice Γ) {n : ℕ} (hn : n ≠ 0)
    (c : Γ →+ Additive (Subgroup.center (rationalPoints M.G)))
    (hc : ∀ x, e ((Weighted.twistedHeight M.α).height (c x).toMul.val) = n • x)
    (τ : TemperedOmega.{u} M) (hir : τ.π.IsIrreducible) :
    ∃ σ : TemperedOmega.{u} M, σ.π.IsIrreducible ∧ twistClass e τ ⊆ twistClass e σ ∧
      ∀ x f, σ.trace (GroupAction.leftTests (c x).toMul.val f) = σ.trace f := by
  let I := Representation.IntertwiningMap.id τ.π.representation
  obtain ⟨ω, _⟩ := (τ.tempered τ.π τ.π I I Function.injective_id Function.surjective_id hir).2
  let ψ : AddChar Γ ℂ := {
    toFun := fun x => (ω.character (c x).toMul : ℂ)⁻¹
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by intro x y; rw [map_add, toMul_add, map_mul, Units.val_mul, mul_inv] }
  have hu (x) : ‖ψ x‖ = 1 := by
    change ‖(ω.character (c x).toMul : ℂ)⁻¹‖ = 1
    rw [norm_inv, ω.norm_eq_one, inv_one]
  obtain ⟨s, hs⟩ := phase_on_multiples h hn ψ hu
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter D.linear s
  have ho : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    D.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  have hχ (g) : ‖(χ g : ℂ)‖ = 1 := by
    rw [show (χ g : ℂ) = _ from height_char e s g]
    simp [phase, Complex.norm_exp]
  have hi := (SmoothRep.isIrreducible_twist_iff χ ho τ.π).mpr hir
  let σ : TemperedOmega.{u} M := {
    π := τ.π.twist χ ho
    admissible := (SmoothRep.isAdmissible_twist_iff χ ho τ.π).mpr τ.admissible
    length := SmoothRep.hasFiniteLength_of_isIrreducible hi
    A := τ.A
    intertwines := by
      intro g v
      have he : (χ (rationalPoints.mapEquiv M.α g) : ℂ) = (χ g : ℂ) := by
        change (χ (rationalPoints.map M.α.hom g) : ℂ) = _
        exact (height_char e s _).trans (by rw [Weighted.twistedHeight_auto]; exact (height_char e s g).symm)
      change (χ (rationalPoints.mapEquiv M.α g) : ℂ) •
        τ.π.representation (rationalPoints.mapEquiv M.α g) (τ.A v) =
        (M.D.ω g : ℂ) • τ.A ((χ g : ℂ) • τ.π.representation g v)
      rw [he, τ.intertwines, map_smul, smul_comm]
    unitary := by
      obtain ⟨b, hb⟩ := τ.unitary
      exact ⟨b.twist χ hχ, hb⟩
    tempered := tempered_twist τ χ ho hχ }
  refine ⟨σ, hi, ?_, ?_⟩
  · rintro ρ ⟨t, E, a, hE, ha⟩
    refine ⟨t - s, E, a, fun g v => ?_, ha⟩
    change E (ρ.π.representation g v) = _ • ((χ g : ℂ) • τ.π.representation g (E v))
    rw [hE, ← mul_smul, show (χ g : ℂ) = _ from height_char e s g, ← phase_add, sub_add_cancel]
  · intro x f
    have hv (v : σ.π) : σ.π.representation (c x).toMul.val v = (1 : ℂ) • v := by
      change (χ (c x).toMul.val : ℂ) • τ.π.representation (c x).toMul.val v = _
      rw [show (χ (c x).toMul.val : ℂ) = _ from height_char e s _, hc, hs, ω.acts,
        ← mul_smul, show ψ x = (ω.character (c x).toMul : ℂ)⁻¹ from rfl,
        inv_mul_cancel₀ (Units.ne_zero _)]
    rw [GroupAction.leftTests_eq_leftTranslate]
    exact (BaseChange.twistedDistribution_leftTranslate_of_smul M.D.dg σ.π.representation
      σ.admissible σ.A.toLinearMap hv f).trans (one_mul _)

/-- Transport of traces with a scalar on the operator at the origin. -/
private theorem transport (τ : TemperedOmega.{u} M) {V : Type u} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (rationalPoints M.G) V} (ha : IsAdmissible ρ)
    (T : Module.End ℂ V) (E : τ.π.representation.Equiv ρ) (a : ℂˣ)
    (h : ∀ v, E (τ.A v) = (a : ℂ) • T (E v)) :
    τ.trace = (a : ℂ) • BaseChange.twistedDistribution M.D.dg ρ ha T := by
  have he : E.toLinearEquiv.conj τ.A.toLinearMap = (a : ℂ) • T := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := E.toLinearEquiv.surjective v
    change E.toLinearEquiv (τ.A (E.toLinearEquiv.symm (E.toLinearEquiv w))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact h w
  have ht := BaseChange.twistedDistribution_eq_of_equivalent M.D.dg τ.admissible ha E τ.A.toLinearMap
  rw [he, BaseChange.twistedDistribution_smul] at ht
  exact ht.symm

private theorem trace_of_class {τ σ : TemperedOmega.{u} M} (h : τ ∈ twistClass e σ) :
    ∃ (s : RealTorus Γ) (a : ℂ), τ.trace = a • σ.traceAt e s := by
  obtain ⟨s, E, a, he, ha⟩ := h
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  let χ := heightCharacter D.linear s
  have ho : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    D.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  let A : τ.π.representation.Equiv (twist χ σ.π.representation) := {
    toLinearEquiv := E
    isIntertwining' := by
      intro g
      apply LinearMap.ext
      intro v
      change E (τ.π.representation g v) = (χ g : ℂ) • σ.π.representation g (E v)
      rw [he, show (χ g : ℂ) = _ from height_char e s g] }
  have hz : phase D.origin s = 1 := by
    change phase (0 + e 0) s = 1
    simp [phase]
  refine ⟨s, a, ?_⟩
  change τ.trace = (a : ℂ) • imaginaryTrace D.linear D.loc D.origin M.D.dg σ.π.representation
    σ.admissible σ.A.toLinearMap s
  unfold imaginaryTrace
  rw [hz, one_smul]
  exact transport τ ((isAdmissible_twist_iff χ _ ho).mpr σ.admissible) σ.A.toLinearMap A a ha

private theorem nonprimitive {τ : TemperedOmega.{u} M} (hi : τ.π.IsIrreducible)
    (h : ¬ Primitive τ) : τ.trace ∈ proper.{u} M := by
  obtain ⟨C, S, hdim, E, a, ha⟩ := not_not.mp (fun hn => h ⟨hi, hn⟩ :
    ¬ ¬ ∃ (C : Chart M) (S : Series.{u} C),
      Lie.dimension C.N.G < Lie.dimension M.G ∧ FromSeries τ S)
  obtain ⟨R, hr, hi'⟩ := S.induces
  rw [transport τ (S.action.admissible 0) (S.action.origin 0) E a ha]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.N, C.Q, hdim, C.character,
    C.space, C.add, C.moduleReal, C.lattice, C.d, C.full, S.τ, S.irr, R, S.action, hr, hi', 0, rfl⟩)

private theorem self_mem (τ : TemperedOmega.{u} M) : τ ∈ twistClass e τ := by
  refine ⟨QuotientAddGroup.mk (0 : B →ₗ[ℝ] ℝ), LinearEquiv.refl ℂ τ.π, 1, ?_, ?_⟩
  · intro g v
    rw [phase_mk]
    simp
  · intro v
    simp

theorem ellipticReduction : EllipticReductionStatement.{u} := by
  intro hfin F _ _ _ _ _ M hM K B _ _ Γ e h
  obtain ⟨n, hn, c, hc⟩ := central_lifts e h
  let S := twistClass e '' {τ : TemperedOmega.{u} M | Primitive τ ∧ Visible K τ}
  have hS : S.Finite := hfin M hM e h K
  let := hS.fintype
  let r := (Fintype.equivFin S).symm
  have reps (i : Fin (Fintype.card S)) : ∃ σ : TemperedOmega.{u} M,
      σ.π.IsIrreducible ∧ (r i).val ⊆ twistClass e σ ∧
      ∀ x f, σ.trace (GroupAction.leftTests (c x).toMul.val f) = σ.trace f := by
    obtain ⟨τ, ht, he⟩ := (r i).property
    rw [← he]
    exact normalize e h hn c hc τ ht.1.1
  choose σ hir hsub hper using reps
  refine ⟨_, σ, hir, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨τ, hi, hv, rfl⟩
    by_cases ht : Primitive τ
    · have hv' : Visible K τ := by
        by_contra hn
        apply hv
        intro v hfix
        exact not_not.mp fun hne => hn ⟨v, hne, hfix⟩
      obtain ⟨i, he⟩ := r.surjective ⟨twistClass e τ, τ, ⟨ht, hv'⟩, rfl⟩
      have hm : τ ∈ (r i).val := by rw [he]; exact self_mem e τ
      obtain ⟨s, a, ha⟩ := trace_of_class e (hsub i hm)
      rw [ha]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(i, s), rfl⟩))
    · exact Submodule.mem_sup_left (nonprimitive hi ht)
  · obtain ⟨p, hp, h0, hsupp⟩ := weight h hn
    refine ⟨p, hp, h0, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hsupp y hy
    exact ⟨(c x).toMul.val, (c x).toMul.property, hc x, fun i => hper i x⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
