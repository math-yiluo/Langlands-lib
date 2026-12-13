import Langlands.BaseChange.Unitary.UnramifiedGenericMultiplicityOne
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflectionsProof
import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.BaseChange.Unitary.UnitaryScalarCommutantIrreducibleProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.Representation.Filtration.SubsingletonProof
import Mathlib.Algebra.Module.Submodule.Union

/-! # Generic uniqueness of unramified principal series intertwiners -/

noncomputable section

open CategoryTheory MeasureTheory Filter Topology
open Langlands.Group.RelativeWeyl

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

namespace GenericMultiplicity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A quotient of a character line, allowing the zero quotient. -/
private def cyclicWeight {H : Type u} [Group H] (V : Rep.{u} ℂ H) (a : H → ℂˣ) : Prop :=
  ∃ x : V, (∀ y : V, ∃ z : ℂ, z • x = y) ∧ ∀ t, V.ρ t x = (a t : ℂ) • x

private theorem uniqueFunctional {H : Type u} [Group H] {V : Rep.{u} ℂ H} {n : ℕ}
    (s : ObjectRepFiltration V n) (a : Fin n → H → ℂˣ) (ha : Function.Injective a)
    (hgr : ∀ i, cyclicWeight (s.gradedRepresentation i) (a i))
    (b : H → ℂˣ) (f g : V →ₗ[ℂ] ℂ)
    (hf : ∀ t x, f (V.ρ t x) = (b t : ℂ) * f x)
    (hg : ∀ t x, g (V.ρ t x) = (b t : ℂ) * g x) (hne : f ≠ 0) :
    ∃ z : ℂ, ∀ x, g x = z * f x := by
  classical
  choose y hy hweight using hgr
  choose x hx using fun i => s.gradedProjection_surjective i (y i)
  have detect (l : V →ₗ[ℂ] ℂ) (hl : ∀ t v, l (V.ρ t v) = (b t : ℂ) * l v)
      (hn : l ≠ 0) : ∃ i, a i = b ∧ l (x i) ≠ 0 := by
    by_contra! h
    have van (j : Fin (n+1)) : ∀ v ∈ s.subrepresentation j, l v = 0 := by
      induction j using Fin.induction with
      | zero =>
        rw [s.subrepresentation_zero]
        intro v hv
        rw [(Submodule.mem_bot ℂ).mp hv, map_zero]
      | succ i ih =>
        let S := (s.subrepresentation i.succ).toSubmodule
        let p := (s.gradedProjection i).hom
        have same (v w : S) (he : p v = p w) : l v = l w := by
          have hv : (v - w : S).val ∈ s.subrepresentation i.castSucc :=
            (s.gradedProjection_eq_zero_iff i _).mp (by change p (v - w) = 0; rw [map_sub, he, sub_self])
          exact sub_eq_zero.mp ((map_sub l v.val w.val).symm.trans (ih _ hv))
        have hzero : l (x i) = 0 := by
          by_contra hne'
          apply hne'
          apply h i
          funext t
          apply Units.ext
          let r := (s.subrepresentation i.succ).toRepresentation
          have he : p (r t (x i)) = p ((a i t : ℂ) • x i) := by
            rw [map_smul]
            exact (Rep.hom_comm_apply (s.gradedProjection i) t (x i)).trans
              (by rw [hx, hweight])
          have he' : l (V.ρ t (x i)) = l ((a i t : ℂ) • (x i).val) := same _ _ he
          rw [hl, map_smul, smul_eq_mul] at he'
          exact mul_right_cancel₀ hne' he'.symm
        intro v hv
        obtain ⟨z, hz⟩ := hy i (p ⟨v,hv⟩)
        have he : p (z • x i) = p ⟨v,hv⟩ := by rw [map_smul, hx]; exact hz
        have he' : l v = l (z • (x i).val) := (same _ _ he).symm
        rw [he', map_smul, hzero, smul_zero]
    exact hn (LinearMap.ext fun v => van (Fin.last n) v (by rw [s.subrepresentation_last]; trivial))
  obtain ⟨i, hi, hfi⟩ := detect f hf hne
  let z := g (x i) / f (x i)
  refine ⟨z, fun v => ?_⟩
  have he : g - z • f = 0 := by
    by_contra hn
    obtain ⟨j, hj, hj'⟩ := detect (g - z • f) (by
      intro t w
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hf, hg, smul_eq_mul]
      ring) hn
    have := ha (hj.trans hi.symm)
    subst j
    exact hj' (sub_eq_zero.mpr (div_mul_cancel₀ _ hfi).symm)
  exact LinearMap.congr_fun (sub_eq_zero.mp he) v

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} {R : RootData T}

section Evaluation

variable [IsTopologicalGroup G] [LocallyCompactSpace G] {χ ψ : B.UnramifiedCharacter}

private theorem evaluation
    (A : (B.principalSeries χ).representation.IntertwiningMap
      (B.principalSeries ψ).representation) :
    ∃ f : B.jacquet (B.principalSeries χ) →ₗ[ℂ] ℂ,
      (∀ t x, f ((B.jacquet (B.principalSeries χ)).ρ t x) =
        ((B.borel.halfModulus t * ψ.toMonoidHom t : ℂˣ) : ℂ) * f x) ∧
      ∀ v g, f (Jacquet.Localization.mk (B.principalSeries χ).representation B.borel.U
        B.trivialRadical.theta ((B.principalSeries χ).representation g v)) = B.eval ψ (A v) g := by
  let I := B.principalSeries χ
  let L : I →ₗ[ℂ] ℂ :=
    { toFun := fun v => B.eval ψ (A v) 1
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have tr (v : I) (g : G) : L (I.representation g v) = B.eval ψ (A v) g := by
    change B.eval ψ (A ((B.principalSeries χ).representation g v)) 1 = _
    rw [Representation.IntertwiningMap.isIntertwining]
    change B.eval ψ (A v) (1 * g) = _
    rw [one_mul]
  have cov (v : I) (u : B.borel.U) (m : B.borel.M) : B.eval ψ (A v) ((u : G) * m) =
      (B.trivialRadical.theta u : ℂ) * (B.borel.halfModulus m : ℂ) *
        ((ψ.toMonoidHom m : ℂ) * L v) := by
    have h := B.trivialRadical.normalizedInductionFunctor_covariant
      ψ.smoothCharacter.toSmoothRep (A v) u m 1
    rw [mul_one] at h
    exact h
  have hu (u : B.borel.U) (v : I) : L (I.representation u v) =
      (B.trivialRadical.theta u : ℂ) • L v := by
    rw [tr]
    simpa only [Subgroup.coe_one, mul_one, map_one, Units.val_one, one_mul, smul_eq_mul] using
      cov v u 1
  refine ⟨Jacquet.Localization.lift I.representation B.borel.U B.trivialRadical.theta L hu,
    ?_, tr⟩
  intro t x
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective I.representation B.borel.U
    B.trivialRadical.theta x
  change L (I.representation t v) = _ * L v
  rw [tr, Units.val_mul, mul_assoc]
  simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using cov v 1 t

private theorem uniqueness {n : ℕ} (s : ObjectRepFiltration (B.jacquet (B.principalSeries χ)) n)
    (a : Fin n → B.borel.M → ℂˣ) (ha : Function.Injective a)
    (hgr : ∀ i, cyclicWeight (s.gradedRepresentation i) (a i))
    (A A' : (B.principalSeries χ).representation.IntertwiningMap
      (B.principalSeries ψ).representation) (hne : A ≠ 0) : ∃ z : ℂ, A' = z • A := by
  obtain ⟨f, hf, he⟩ := evaluation A
  obtain ⟨g, hg, he'⟩ := evaluation A'
  have hfn : f ≠ 0 := by
    intro h
    apply hne
    ext v; apply Subtype.ext; apply Subtype.ext; funext x
    exact (he v x).symm.trans (LinearMap.congr_fun h _)
  obtain ⟨z, hz⟩ := uniqueFunctional s a ha hgr _ f g hf hg hfn
  refine ⟨z, ?_⟩
  ext v; apply Subtype.ext; apply Subtype.ext; funext x
  change B.eval ψ (A' v) x = z * B.eval ψ (A v) x
  rw [← he', ← he, hz]

end Evaluation

section Separation

private def perturb (χ : B.UnramifiedCharacter) (d : T.Lattice →+ ℝ) (s : ℝ) :
    B.UnramifiedCharacter where
  toMonoidHom :=
    { toFun := fun t => χ.toMonoidHom t * Units.mk0 (Complex.exp (s * d (T.valuation t).toAdd : ℝ))
        (Complex.exp_ne_zero _)
      map_one' := by ext; simp
      map_mul' := by
        intro t t'
        apply Units.ext
        simp only [map_mul, toAdd_mul, map_add, mul_add, Complex.ofReal_add,
          Complex.exp_add, Units.val_mul, Units.val_mk0]
        ring }
  trivial_on_level := by
    intro t ht
    have hv := MonoidHom.mem_ker.mp (show t ∈ T.valuation.ker by rwa [T.ker_valuation])
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    simp [hv, MonoidHom.mem_ker.mp (χ.trivial_on_level ht)]

private theorem avoid (a b : ℂˣ) (x y : ℝ) (hne : x ≠ y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), (a : ℂ) * Complex.exp (s*x : ℝ) ≠
      (b : ℂ) * Complex.exp (s*y : ℝ) := by
  by_cases hab : a = b
  · subst b
    filter_upwards [self_mem_nhdsWithin] with s hs he
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at he
    exact hne (mul_left_cancel₀ (show s ≠ 0 from hs) (Real.exp_injective
      (Complex.ofReal_injective (mul_left_cancel₀ a.ne_zero he))))
  · have hc : Continuous (fun s : ℝ => (a : ℂ) * Complex.exp (s*x : ℝ) -
        (b : ℂ) * Complex.exp (s*y : ℝ)) := by fun_prop
    have hh := hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)
    have hz : (a : ℂ) * Complex.exp (0*x : ℝ) - (b : ℂ) * Complex.exp (0*y : ℝ) ≠ 0 := by
      simpa only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, sub_ne_zero]
        using (show (a : ℂ) ≠ b from fun h => hab (Units.ext h))
    exact (hh.eventually_ne hz).mono fun _ h => sub_ne_zero.mp h

private theorem separate {ι : Type*} [Finite ι] (w : ι → B.W) (hw : Function.Injective w)
    (hR : Function.Injective R.action) (c : ι → B.borel.M → ℂˣ) (χ : B.UnramifiedCharacter) :
    ∃ ξ : ℕ → B.UnramifiedCharacter,
      (∀ t, Tendsto (fun j => ((ξ j).toMonoidHom t : ℂ)) atTop (𝓝 (χ.toMonoidHom t : ℂ))) ∧
      ∀ j, Function.Injective (fun i t => c i t * (ξ j).weylCharacter (w i) t) := by
  classical
  let P := {p : ι × ι // p.1 ≠ p.2}
  let v (i : ι) (t : B.borel.M) := (T.valuation (torusAction B.borel.M (w i)⁻¹ t)).toAdd
  have diff (p : P) : ∃ t, v p.val.1 t ≠ v p.val.2 t := by
    by_contra! h
    apply p.property
    apply hw
    apply inv_injective
    apply hR
    apply DFunLike.ext
    intro τ
    have hh := h (T.uniformizer τ)
    simp only [v, R.valuation_equivariant, T.valuation_uniformizer] at hh
    exact Multiplicative.toAdd.injective hh
  choose t ht using diff
  let f (p : P) : Module.Dual ℝ (T.Lattice →+ ℝ) :=
    { toFun := fun d => d (v p.val.1 (t p)) - d (v p.val.2 (t p))
      map_add' := by intros; simp only [AddMonoidHom.add_apply]; ring
      map_smul' := by intros; simp [mul_sub] }
  have hf (p : P) : ∃ d, f p d ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (ht p)
    refine ⟨{ toFun := fun x => (x i : ℝ)
              map_add' := by simp
              map_zero' := by simp }, sub_ne_zero.mpr ?_⟩
    exact fun h => hi (Int.cast_injective (α := ℝ) h)
  obtain ⟨d, hd⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  let a (s : ℝ) (i : ι) (x : B.borel.M) :=
    c i x * (perturb (T := T) χ d s).weylCharacter (w i) x
  have event : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ p : P, a s p.val.1 (t p) ≠ a s p.val.2 (t p) := by
    apply eventually_all.mpr
    intro p
    filter_upwards [avoid (c p.val.1 (t p) * χ.weylCharacter (w p.val.1) (t p))
      (c p.val.2 (t p) * χ.weylCharacter (w p.val.2) (t p))
      (d (v p.val.1 (t p))) (d (v p.val.2 (t p))) (sub_ne_zero.mp (hd p))] with s hs he
    apply hs
    simpa only [a, perturb, v, BorelData.UnramifiedCharacter.weylCharacter, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_mk0,
      mul_assoc] using congrArg Units.val he
  obtain ⟨r, hr⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually event)
  refine ⟨fun j => perturb (T := T) χ d (r (j + N)), fun x => ?_, fun j i k he => ?_⟩
  · have hh := (tendsto_nhdsWithin_iff.mp hr).1.comp (tendsto_add_atTop_nat N)
    have hc : Continuous (fun s : ℝ => (χ.toMonoidHom x : ℂ) *
        Complex.exp (s * d (T.valuation x).toAdd : ℝ)) := by fun_prop
    simpa only [Function.comp_def, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      using! hc.continuousAt.tendsto.comp hh
  · by_contra h
    exact hN (j + N) (Nat.le_add_left N j) ⟨(i,k),h⟩ (congrFun he _)

end Separation

section Orbits

open Aubert.General (geometricCoefficientProjection)

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]

attribute [local instance] BorelData.locallyCompactSpace_P BorelData.locallyCompactSpace_ker

private theorem cyclicOfEquiv {H : Type u} [Group H] {V : Rep.{u} ℂ H}
    {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ H W}
    (E : V.ρ.Equiv ρ) (a : H → ℂˣ) (y : W) (hy : ∀ z, ∃ c : ℂ, c • y = z)
    (hw : ∀ t, ρ t y = (a t : ℂ) • y) : cyclicWeight V a := by
  obtain ⟨x, hx⟩ := E.toLinearEquiv.surjective y
  refine ⟨x, fun z => ?_, fun t => ?_⟩
  · obtain ⟨c, hc⟩ := hy (E.toLinearEquiv z)
    exact ⟨c, E.toLinearEquiv.injective (by rw [map_smul, hx, hc])⟩
  · apply E.toLinearEquiv.injective
    rw [map_smul, hx]
    exact (LinearMap.congr_fun (E.isIntertwining' t) x).trans
      (show ρ t (E.toLinearEquiv x) = _ by rw [hx, hw])

/-- The factor left by the two Jacquet twists, the orbit ratio and normalized induction.
Only its independence of the inducing character will be needed. -/
private def orbitFactor (x : normalizer B.borel.M) (l : B.borel.M) : ℂˣ := by
  letI : MeasurableSpace B.decomposition.projection.ker := _root_.borel _
  haveI : BorelSpace B.decomposition.projection.ker := ⟨rfl⟩
  letI : MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) :=
    _root_.borel _
  haveI : BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) := ⟨rfl⟩
  exact B.borel.halfModulus l * B.borel.inverseHalfModulus l *
    Jacquet.complexCharacter (Induction.splitKernelHaarRatio B.decomposition.projection
      (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
      (B.isClosed_stabilizer x)) l * B.borel.halfModulus (B.leviConj x l)

private theorem orbitWeight (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) (x : normalizer B.borel.M)
    (χ : B.UnramifiedCharacter) {V : Rep.{u} ℂ B.borel.M}
    (E : V.ρ.Equiv (twist B.borel.halfModulus (twist B.borel.inverseHalfModulus
      (((Induction.compactInduced (B.stabilizer x)
        (B.orbitCoefficient x χ.smoothCharacter.toSmoothRep)).toCoinvariants
          B.decomposition.projection.ker).comp (Subgroup.inclusion B.decomposition.levi_le))))) :
    cyclicWeight V (fun t => orbitFactor x t * χ.weylCharacter (QuotientGroup.mk x) t) := by
  let : MeasurableSpace B.decomposition.projection.ker := _root_.borel _
  have : BorelSpace B.decomposition.projection.ker := ⟨rfl⟩
  let : MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) :=
    _root_.borel _
  have : BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) := ⟨rfl⟩
  let τ := χ.smoothCharacter.toSmoothRep
  let σ := B.orbitCoefficient x τ
  let σI := σ.comp (B.decomposition.projection.ker.subtype.subgroupComap (B.stabilizer x))
  let e := Induction.splitKernelCompactCoverEquiv B.decomposition.projection
    (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
    B.decomposition.projection_levi hproj (continuous_subtype_val.subtype_mk _)
    (B.isClosed_stabilizer x) (B.compactOpenCover_ker hlim) σ (B.isSmooth_orbitCoefficient hproj x τ)
  refine cyclicOfEquiv (E.trans (twistEquiv _ (twistEquiv _ e))) _
    (Representation.Coinvariants.mk σI (1 : ℂ)) ?_ ?_
  · intro z
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective σI z
    refine ⟨v, ?_⟩
    rw [← map_smul]
    exact congrArg (fun z : ℂ => Representation.Coinvariants.mk σI z) (@mul_one ℂ _ v)
  intro t
  have hf : geometricCoefficientProjection B.borel.P B.borel.P B.borel.M B.borel.U
      B.decomposition x
      (Induction.splitKernelSection (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x)
        (B.levi_mem_stabilizer x) t) = B.leviConj x t := B.coefficientProjection_levi x t
  let r := Jacquet.complexCharacter (Induction.splitKernelHaarRatio B.decomposition.projection
      (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
      (B.isClosed_stabilizer x))
  change (B.borel.halfModulus t : ℂ) • ((B.borel.inverseHalfModulus t : ℂ) • ((r t : ℂ) •
      Induction.splitKernelCoefficientAction B.decomposition.projection
        (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
        (B.orbitCoefficient x τ) t (Representation.Coinvariants.mk σI (1 : ℂ)))) = _
  rw [Induction.splitKernelCoefficientAction_mk, MonoidHom.comp_apply, hf, B.weylCharacter_mk]
  change _ • (_ • (_ • Representation.Coinvariants.mk σI
    ((B.borel.halfModulus (B.leviConj x t) : ℂ) •
      ((χ.toMonoidHom (B.leviConj x t) : ℂ) • (1 : ℂ))))) = _
  simp only [map_smul, smul_smul, orbitFactor, MonoidHom.comp_apply, Units.val_mul, mul_assoc]
  rfl

end Orbits

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {M : RationalBorelModel k B}

section Bruhat

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

private theorem representatives (D : RationalRootModel M R) :
    ∃ r : relativeWeylGroup D.splitInclusion → normalizer B.borel.M,
      Function.Injective (fun w => (QuotientGroup.mk (r w) : B.W)) ∧
      Function.Bijective (fun w => DoubleCoset.mk B.borel.P B.borel.P (r w : G)⁻¹) := by
  classical
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  have br := rationalBruhat k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  let P := (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).carrier
    (Over.mk (𝟙 _))
  have hP : P.map M.points.toMonoidHom = B.borel.P := by
    dsimp only [P]
    rw [← hB.2]
    exact M.borel_eq
  have hZ : (centralizerPoints D.splitInclusion).map M.points.toMonoidHom = B.borel.M := by
    rw [← torusCentralizer_carrier_base, ← D.torusCentralizer_splitInclusion.2]
    exact M.torus_eq
  have hn (n : normalizerPoints D.splitInclusion) : M.points n.val ∈ normalizer B.borel.M := by
    rw [← hZ]
    change M.points n.val ∈ Subgroup.normalizer (((centralizerPoints D.splitInclusion).map M.points.toMonoidHom) : Set G)
    rw [← Subgroup.map_equiv_normalizer_eq]
    exact ⟨_, (Subgroup.normal_subgroupOf_iff_le_normalizer
      (centralizerPoints_le_normalizerPoints D.splitInclusion)).mp inferInstance n.property, rfl⟩
  let W := relativeWeylGroup D.splitInclusion
  let n (w : W) : normalizerPoints D.splitInclusion := Quotient.out w
  have hnw (w : W) : (QuotientGroup.mk (n w) : W) = w := Quotient.out_eq w
  let r (w : W) : normalizer B.borel.M := (⟨M.points (n w).val, hn (n w)⟩ : normalizer B.borel.M)⁻¹
  have hr (w : W) : (r w : G)⁻¹ = M.points (n w).val := inv_inv _
  refine ⟨r, ?_, ?_, ?_⟩
  · intro w w' he
    apply D.relativeWeylEquiv.injective
    rw [← hnw w, ← hnw w']
    exact inv_injective he
  · intro w w' he
    simp only [hr] at he
    obtain ⟨p, hp, q, hq, heq⟩ := DoubleCoset.eq.mp he
    rw [← hP] at hp hq
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    rw [← hnw w, ← hnw w']
    apply (br.2 (n w) (n w')).mp
    refine ⟨p, hp, q, hq, M.points.injective ?_⟩
    rw [map_mul, map_mul]
    exact heq
  · intro d
    induction d using Quotient.inductionOn with
    | h g =>
      obtain ⟨g, rfl⟩ := M.points.surjective g
      obtain ⟨x, hx, p, hp, q, hq, rfl⟩ := br.1 g
      let a : normalizerPoints D.splitInclusion := ⟨x, hx⟩
      let w : W := QuotientGroup.mk a
      obtain ⟨b, hb, c, hc, he⟩ := (br.2 (n w) a).mpr (hnw w)
      refine ⟨w, ?_⟩
      simp only [hr]
      apply DoubleCoset.eq.mpr
      rw [← hP]
      refine ⟨M.points (p * b), ⟨_, P.mul_mem hp hb, rfl⟩,
        M.points (c * q), ⟨_, P.mul_mem hc hq, rfl⟩, ?_⟩
      change M.points (p * a.val * q) = _
      simp only [he, map_mul, mul_assoc]

end Bruhat

section Assembly

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  [CompactSpace (Induction.LeftQuotient B.borel.P)]

private theorem fromOrbits (D : RationalRootModel M R)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) : UnramifiedGenericMultiplicityOne R M D := by
  classical
  intro χ
  obtain ⟨rep, hrep, hbij⟩ := representatives D
  have : Finite (GroupScheme.relativeWeylGroup D.splitInclusion) :=
    M.reductive.finite_relativeWeylGroup D.splitInclusion D.isMaximalSplitTorus_splitInclusion
  have : Finite (DoubleCoset.Quotient (B.borel.P : Set G) (B.borel.P : Set G)) :=
    Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering G B.borel.P B.borel.P
    B.borel.closed_P B.borel.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives (fun w => (rep w : G)) hbij
  obtain ⟨ξ, hξ, hsep⟩ := separate (fun i => (QuotientGroup.mk (rep (e i)) : B.W))
    (hrep.comp e.injective) (unramifiedRelativeWeylReflections R M D).1
    (fun i => orbitFactor (rep (e i))) χ
  refine ⟨ξ, hξ, fun j _ ψ _ A A' hA => ?_⟩
  let τ : SmoothRep.{0, u, 0} ℂ B.borel.M := (ξ j).smoothCharacter.toSmoothRep
  let I := Aubert.General.normalizedInductionFunctor.{u, 0} B.decomposition B.borel.closed_U
  let J := Aubert.General.jacquetFunctor.{u, u} B.decomposition B.borel.closed_U
  let F := Aubert.General.jacquetSupportFiltration.{u, 0} B.decomposition B.borel.closed_U
    B.decomposition B.borel.closed_U s
  let C := CuspidalSupport.objectFiltrationAt (F.twist B.halfCharacter) τ
  let eI : B.principalSeries (ξ j) ≅ I.obj τ :=
    B.trivialRadical.normalizedInductionIso B.decomposition rfl
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups B.borel.U
        B.borel.closed_U hlim) τ
  let Φ : (((I ⋙ J ⋙ SmoothRep.toRep) ⋙ B.halfCharacter.twistFunctor).obj τ).ρ.Equiv
      (B.jacquet (B.principalSeries (ξ j))).ρ :=
    (Representation.equivOfIso (B.halfCharacter.twistFunctor.mapIso
      (SmoothRep.toRep.mapIso (J.mapIso eI.symm)))).trans (B.jacquetTwistEquiv _)
  refine uniqueness (LengthTwo.transport Φ C) _ (hsep j) (fun i => ?_) A A' hA
  refine orbitWeight hlim hproj (rep (e i)) (ξ j) ?_
  refine (C.equivTransportGradedEquiv Φ i).symm.trans ?_
  exact Representation.equivOfIso ((F.twistGradedIso B.halfCharacter i).app τ ≪≫
    B.halfCharacter.twistFunctor.mapIso (B.jacquetOrbitIso hlim hproj s i (rep (e i)) (hs i) τ))

end Assembly

end GenericMultiplicity

open scoped CategoryTheory.MonObj
open _root_.AlgebraicGeometry (IsAffineHom IsAffine isAffine_of_isAffineHom Smooth)
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General
open Langlands.Aubert.General.RepresentedParabolic (pointImage)
open Langlands.GroupScheme

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The inducing character is a pointwise limit of characters for which any nonzero
intertwiner to a Weyl translate spans the corresponding space of intertwiners. -/
theorem unramifiedGenericMultiplicityOne (M : RationalBorelModel k B)
    (D : RationalRootModel M R) : UnramifiedGenericMultiplicityOne R M D := by
  classical
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  let : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  let : NonarchimedeanGroup (rationalPoints M.group) := by
    constructor
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.group)).mp (BruhatTits.rationalPoint_isLocallyProfinite k M.group)).2 V hV
    exact ⟨K, hK⟩
  let e : rationalPoints M.group ≃ₜ* G :=
    { toMulEquiv := M.points
      continuous_toFun := M.topology.continuous
      continuous_invFun := (M.points.toEquiv.isHomeomorph_iff.mp M.topology).2 }
  let : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  let : SecondCountableTopology (rationalPoints M.group) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable k M.group M.reductive
  let : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  let : NonarchimedeanGroup G :=
    NonarchimedeanGroup.nonarchimedean_of_emb e.toMonoidHom e.toHomeomorph.isOpenEmbedding
  have hB := M.isBorelPair.1.isParabolicSubgroup
  let : CompactSpace (Induction.LeftQuotient (pointImage M.borelMap)) :=
    RepresentedParabolic.arbitraryParabolicQuotientCompact k M.group M.reductive
      M.borel M.borelMap hB
  let : CompactSpace (Induction.LeftQuotient B.borel.P) :=
    (Homeomorph.Quotient.congr e.toHomeomorph (fun x y => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ pointImage M.borelMap ↔ e y * (e x)⁻¹ ∈ B.borel.P
      rw [← map_inv e, ← map_mul e, ← M.borel_eq]
      exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom)
        M.points.injective).symm)).compactSpace
  have hU (x : rationalPoints M.group) :
      x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ B.borel.U := by
    rw [← M.radical_eq]
    exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom) M.points.injective).symm
  let eU := subgroupEquivOfMem e (pointImage (M.radicalMap ≫ M.borelMap)) B.borel.U hU
  have hUc : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U := by
    intro C hC
    obtain ⟨K, hK, hCK⟩ := RepresentedParabolic.isLimitOfCompactSubgroups_pointImage_radical
      M.borelMap M.radicalMap hB.isClosedSubgroup M.isRadical.1 (eU.symm '' C)
      (hC.image eU.symm.continuous)
    refine ⟨K.map eU.toMonoidHom, hK.image eU.continuous, ?_⟩
    intro x hx
    exact ⟨eU.symm x, hCK ⟨x, hx, rfl⟩, eU.apply_symm_apply x⟩
  apply GenericMultiplicity.fromOrbits D hUc
  rw [B.borel.isSemidirectDecomposition_projection B.decomposition]
  exact KazhdanPatterson.continuous_triple_projection B.borel

end Langlands.BaseChange.Unitary.PrincipalSeries
