import Langlands.AbelianScheme.UnipotentMonodromyDivisibleTorsionStatement
import Langlands.AbelianScheme.Tate.TrivialMonodromyRationalTorsion
import Langlands.AbelianScheme.RationalTorsionMonodromy
import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianReduction
import Langlands.AlgebraicGeometry.FiniteEtale.FixedPointSection
import Langlands.AbelianScheme.Tate.FiniteMonodromy

/-! # Rationality of divisible torsion under unipotent monodromy -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace UnipotentMonodromyDivisibleTorsion

/-- A unipotent endomorphism of a vector space over a field of characteristic zero fixes every
vector fixed by one of its positive powers. -/
theorem apply_eq_of_pow_apply_eq {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (U : Module.End K V) (hU : IsNilpotent (U - 1)) {N : ℕ} (hN : 0 < N)
    (v : V) (h : (U ^ N) v = v) : U v = v := by
  have hNunit : IsUnit ((N : ℕ) : Module.End K V) := by
    have h1 : IsUnit ((N : K)) := (Nat.cast_ne_zero.mpr hN.ne').isUnit
    have h2 := h1.map (algebraMap K (Module.End K V))
    simpa using h2
  have hS := isUnit_geom_sum_of_isNilpotent_sub_one hU hNunit
  have hgeom : (∑ i ∈ Finset.range N, U ^ i) * (U - 1) = U ^ N - 1 := geom_sum_mul U N
  have h0 : ((∑ i ∈ Finset.range N, U ^ i) * (U - 1)) v = 0 := by
    rw [hgeom, LinearMap.sub_apply, h, Module.End.one_apply, sub_self]
  rw [Module.End.mul_apply] at h0
  have h3 : (U - 1) v = 0 := by
    obtain ⟨S, hS'⟩ := hS
    have := congrArg (fun w => ((↑S⁻¹ : Module.End K V)) w) h0
    simp only [map_zero] at this
    rw [← hS', ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply] at this
    exact this
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h3
  exact h3

/-- An element of a group acting on a finite type has a positive power fixing any given point. -/
theorem exists_pow_smul_eq {G X : Type*} [Group G] [MulAction G X] [Finite X] (g : G) (x : X) :
    ∃ N : ℕ, 0 < N ∧ g ^ N • x = x := by
  let σ := MulAction.toPermHom G X g
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have h1 : MulAction.toPermHom G X (g ^ orderOf σ) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one σ
  have h2 := congrArg (fun τ : Equiv.Perm X => τ x) h1
  simpa using h2

/-- The kernel point attached to an element of a torsion level maps under the kernel inclusion
to the underlying section of that element. -/
theorem kernelLevelEquiv_symm_comp {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    (T : Over S) (n : ℕ) (y : GroupScheme.Tate.Level G T n) :
    ((GroupScheme.Tate.kernelLevelEquiv G T n).symm y).toMul ≫
        (GroupScheme.kernelι (GroupScheme.multiplication G (n : ℤ))).hom.hom =
      (Additive.toMul y).val := by
  have h2 := GroupScheme.kernelPointsEquiv_val (GroupScheme.multiplication G (n : ℤ)) T
    ((GroupScheme.Tate.kernelLevelEquiv G T n).symm y).toMul
  have h3 : GroupScheme.Tate.kernelLevelEquiv G T n
      ((GroupScheme.Tate.kernelLevelEquiv G T n).symm y) = y :=
    AddEquiv.apply_symm_apply _ y
  exact h2.symm.trans (congrArg (fun z => (Additive.toMul z).val) h3)

end UnipotentMonodromyDivisibleTorsion

open UnipotentMonodromyDivisibleTorsion in
/-- Divisible `ℓ`-power torsion points over a finite separable extension are rational under
unipotent monodromy. -/
theorem unipotentMonodromyDivisibleTorsion : UnipotentMonodromyDivisibleTorsionStatement.{u} := by
  intro L _ A ℓ _ hℓ hmono L' _ _ _ _ a ν ha0 hstep r
  -- The geometric point given by the algebraic closure of `L`.
  let Ω := AlgebraicClosure L
  let s : Spec (.of Ω) ⟶ Spec (.of L) := Tate.PrimeAdic.closurePoint L
  have hfin : ∀ Y : Cover (Spec (.of L)), Finite (Fiber s Y) := geometricFiberFinite s
  have hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)) := by
    intro m
    have := (hℓ.pow m).map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
    simpa using this
  -- An `L`-embedding of `L'` in `Ω` and the corresponding point of `Spec L'`.
  let emb : L' →ₐ[L] Ω := IsAlgClosed.lift
  let y₀ : Spec (.of Ω) ⟶ Spec (.of L') := Spec.map (CommRingCat.ofHom emb.toRingHom)
  have hy₀ : y₀ ≫ Spec.algebraMap L L' = s := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact emb.commutes x
  -- `Spec L'` is a finite étale cover of `Spec L`.
  have : IsFinite (Spec.algebraMap L L') := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap L L')))
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Algebra.Etale L L' :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable L L'
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  have : Etale (Spec.algebraMap L L') := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap L L')))
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance
  let Y' : Cover (Spec (.of L)) := cover (Spec.algebraMap L L')
  let p₀ : Fiber s Y' := Over.homMk y₀ hy₀
  -- Torsion and divisibility of the sequence.
  have hadiv : ∀ n k, a (n + k) ^ (ℓ ^ k) = a n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_mul, ← add_assoc, hstep, ih]
  have hator : ∀ n, a n ^ (ℓ ^ (ν + n)) = 1 := by
    intro n
    have := hadiv 0 n
    rw [zero_add] at this
    rw [pow_add, mul_comm, pow_mul, this, ha0]
  -- The geometric points and the element of the integral Tate module.
  let x : ℕ → (Over.mk s ⟶ A.toGrp.X) := fun n => p₀ ≫ a n
  have hx : ∀ n, x n = p₀ ≫ a n := fun n => rfl
  have hxmem : ∀ n, x n ^ (ℓ ^ ν) ∈
      GroupScheme.Tate.levelGroup A.toGrp (Over.mk s) (ℓ ^ n) := by
    intro n
    rw [GroupScheme.Tate.mem_levelGroup, ← pow_mul, ← pow_add, hx, ← MonObj.comp_pow, hator,
      MonObj.comp_one]
  let tc : ∀ n : ℕ, Tate.PrimeAdic.Level A (Over.mk s) ℓ n :=
    fun n => Additive.ofMul ⟨x n ^ (ℓ ^ ν), hxmem n⟩
  have htc : ∀ n, GroupScheme.Tate.transition A.toGrp (Over.mk s)
      (pow_dvd_pow ℓ (Nat.le_succ n)) (tc (n + 1)) = tc n := by
    intro n
    apply GroupScheme.Tate.toSection_injective A.toGrp (Over.mk s) (ℓ ^ n)
    rw [GroupScheme.Tate.PrimeAdic.toSection_transition_succ]
    change ℓ • Additive.ofMul (x (n + 1) ^ (ℓ ^ ν)) = Additive.ofMul (x n ^ (ℓ ^ ν))
    rw [← ofMul_pow]
    congr 1
    rw [pow_right_comm]
    simp only [hx, ← MonObj.comp_pow, hstep]
  let t : Tate.PrimeAdic.Integral A (Over.mk s) ℓ := ⟨tc, htc⟩
  -- The kernel points over `L'` and their geometric restrictions.
  have hkernel : ∀ n, ∃ K : Y'.obj ⟶ (GroupScheme.kernel
      (GroupScheme.multiplication A.toGrp ((ℓ ^ n : ℕ) : ℤ))).X,
      ((GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) (ℓ ^ n)).symm (tc n)).toMul =
        p₀ ≫ K := by
    intro n
    have hmem : a n ^ (ℓ ^ ν) ∈ GroupScheme.Tate.levelGroup A.toGrp Y'.obj (ℓ ^ n) := by
      rw [GroupScheme.Tate.mem_levelGroup, ← pow_mul, ← pow_add, hator]
    refine ⟨((GroupScheme.Tate.kernelLevelEquiv A.toGrp Y'.obj (ℓ ^ n)).symm
      (Additive.ofMul ⟨_, hmem⟩)).toMul, ?_⟩
    apply (cancel_mono (GroupScheme.kernelι
      (GroupScheme.multiplication A.toGrp ((ℓ ^ n : ℕ) : ℤ))).hom.hom).mp
    rw [Category.assoc, kernelLevelEquiv_symm_comp, kernelLevelEquiv_symm_comp]
    change x n ^ (ℓ ^ ν) = p₀ ≫ a n ^ (ℓ ^ ν)
    rw [hx, MonObj.comp_pow]
  -- A power of each loop fixes `t`.
  have hpow : ∀ g : FundamentalGroup s hfin, ∃ N : ℕ, 0 < N ∧
      Tate.PrimeAdic.monodromyMap s hfin torsionFiniteEtale A ℓ hu (g ^ N) t = t := by
    intro g
    have : Finite (Fiber s Y') := hfin Y'
    obtain ⟨N, hN, hgN⟩ := exists_pow_smul_eq g p₀
    refine ⟨N, hN, ?_⟩
    apply Subtype.ext
    funext n
    change Tate.levelMonodromy s hfin torsionFiniteEtale A (ℓ ^ n)
      (pow_pos (Fact.out : ℓ.Prime).pos n) (hu n) (g ^ N) (tc n) = tc n
    apply (GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) (ℓ ^ n)).symm.injective
    apply Additive.toMul.injective
    rw [Tate.kernelPoint_levelMonodromy]
    obtain ⟨K, hK⟩ := hkernel n
    rw [hK]
    have h1 := smul_naturality s hfin (Y := Y')
      (Z := Tate.torsionCover torsionFiniteEtale A (ℓ ^ n)
        (pow_pos (Fact.out : ℓ.Prime).pos n) (hu n)) (ObjectProperty.homMk K) (g ^ N) p₀
    rw [hgN] at h1
    exact h1
  -- Unipotence: every loop fixes `t`.
  have hfix : ∀ g : FundamentalGroup s hfin,
      Tate.PrimeAdic.monodromyMap s hfin torsionFiniteEtale A ℓ hu g t = t := by
    intro g
    obtain ⟨N, hN, hgN⟩ := hpow g
    have hU := hmono Ω s hu g
    have hv : ((Tate.PrimeAdic.rationalMonodromyRepresentation s hfin torsionFiniteEtale A ℓ hu
        g).toLinearMap ^ N) (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) ℓ t) =
        GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) ℓ t := by
      rw [RationalTorsionMonodromy.rationalMonodromyRepresentation_toLinearMap,
        ← LinearMap.baseChange_pow, ← RationalTorsionMonodromy.monodromyMap_pow,
        GroupScheme.Tate.PrimeAdic.toRational_apply]
      erw [LinearMap.baseChange_tmul, hgN]
    have h3 := apply_eq_of_pow_apply_eq _ hU hN _ hv
    rw [RationalTorsionMonodromy.rationalMonodromyRepresentation_toLinearMap,
      GroupScheme.Tate.PrimeAdic.toRational_apply] at h3
    erw [LinearMap.baseChange_tmul] at h3
    apply GroupScheme.Tate.PrimeAdic.toRational_injective A.toGrp (Over.mk s) ℓ
    rw [GroupScheme.Tate.PrimeAdic.toRational_apply, GroupScheme.Tate.PrimeAdic.toRational_apply]
    exact h3
  -- The kernel point at level `ν + r` is fixed, hence rational.
  obtain ⟨n, hn⟩ : ∃ n, n = ν + r := ⟨_, rfl⟩
  have hn0 : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  let k := (GroupScheme.Tate.kernelLevelEquiv A.toGrp (Over.mk s) (ℓ ^ n)).symm (tc n)
  have hkfix : ∀ g : FundamentalGroup s hfin,
      g • (show Fiber s (Tate.torsionCover torsionFiniteEtale A (ℓ ^ n) hn0 (hu n))
        from k.toMul) = k.toMul := by
    intro g
    have h1 := Tate.kernelPoint_levelMonodromy s hfin torsionFiniteEtale A (ℓ ^ n)
      hn0 (hu n) g (tc n)
    have h2 : Tate.levelMonodromy s hfin torsionFiniteEtale A (ℓ ^ n) hn0 (hu n) g
        (tc n) = tc n :=
      congrArg (fun z => GroupScheme.Tate.PrimeAdic.evaluation A.toGrp (Over.mk s) ℓ n z)
        (hfix g)
    rw [h2] at h1
    exact h1.symm
  obtain ⟨σ, hσ1, hσ2⟩ := sectionOfFixedGeometricLift s hfin
    (Tate.torsionCover torsionFiniteEtale A (ℓ ^ n) hn0 (hu n)) k.toMul hkfix
  let incl := (GroupScheme.kernelι
    (GroupScheme.multiplication A.toGrp ((ℓ ^ n : ℕ) : ℤ))).hom.hom
  have hk : k.toMul ≫ incl = p₀ ≫ a r := by
    rw [kernelLevelEquiv_symm_comp]
    change x n ^ (ℓ ^ ν) = p₀ ≫ a r
    rw [hx, ← MonObj.comp_pow, hn, add_comm, hadiv]
  have : Epi y₀ := RationalTorsionMonodromy.epi_of_spec_field y₀
  refine ⟨Over.homMk (σ ≫ incl.left) ?_, ?_⟩
  · change (σ ≫ incl.left) ≫ A.toGrp.X.hom = 𝟙 _
    rw [Category.assoc, Over.w incl]
    exact hσ1
  · apply Over.OverMorphism.ext
    change Spec.algebraMap L L' ≫ σ ≫ incl.left = (a r).left
    rw [← cancel_epi y₀, ← Category.assoc, hy₀, ← Category.assoc, hσ2]
    exact congrArg CommaMorphism.left hk

end Langlands.AbelianScheme
