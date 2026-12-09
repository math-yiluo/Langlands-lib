import Langlands.AbelianVariety.TateModuleBridge
import Langlands.AbelianScheme.AlgClosedPointDivisibility
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationFibreAffine
import Langlands.AbelianScheme.Tate.PrimeAdicEvaluationKernel
import Langlands.AbelianScheme.Tate.TorsionSubgroupQuotient
import Langlands.AbelianScheme.Tate.PrimeAwaySplit
import Langlands.AlgebraicGeometry.FiniteEtale.FiniteSeparableFiberSplit
import Langlands.AlgebraicGeometry.FiniteEtale.InvariantSubgroupRealizationProof
import Langlands.AlgebraicGeometry.Picard.ProperFibreAmpleAffineOpenProof

/-! # Realization of sublattices in the geometric prime Tate module -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianVariety

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k]

local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)

/-- On each geometric fibre over a field, the pointed fundamental group and the
field Galois group have the same orbits. -/
theorem exists_galois_eq_fiberMonodromy (Y : Cover (Spec (.of k)))
    (g : FundamentalGroup sₖ (geometricFiberFinite sₖ)) (x : Fiber sₖ Y) :
    ∃ σ : Gal(AlgebraicClosure k/k),
      (galoisToFundamentalGroup σ).asIso.hom.app Y x = g.asIso.hom.app Y x := by
  obtain ⟨E, hfinite, hsep, hsplit⟩ := finiteSeparableFiberSplit k (AlgebraicClosure k) Y
  let : Module.Finite k E := hfinite
  let : Algebra.IsSeparable k E := hsep
  let Z := fieldExtensionCover k E
  let z : Fiber sₖ Z := ringTestMap k E.val
  obtain ⟨y, hy⟩ := hsplit x
  let f : Z ⟶ Y := ObjectProperty.homMk y
  have hx : z ≫ f.hom = x := hy
  let σ₀ : E →ₐ[k] AlgebraicClosure k := affineRingPointEquiv k E _ (g.asIso.hom.app Z z)
  let σ₁ := σ₀.liftNormal (AlgebraicClosure k)
  let σ : Gal(AlgebraicClosure k/k) :=
    AlgEquiv.ofBijective σ₁ (AlgHom.normal_bijective k _ _ σ₁)
  have hσ : σ.toAlgHom.comp E.val = σ₀ :=
    AlgHom.ext fun a => σ₀.liftNormal_commutes (AlgebraicClosure k) a
  have hz : (galoisToFundamentalGroup σ).asIso.hom.app Z z = g.asIso.hom.app Z z := by
    rw [galoisToFundamentalGroup_apply]
    change ringTestMap k σ.toAlgHom ≫ ringTestMap k E.val = g.asIso.hom.app Z z
    rw [← ringTestMap_comp, hσ]
    exact ringTestMap_affineRingPointEquiv k (g.asIso.hom.app Z z)
  refine ⟨σ, ?_⟩
  rw [← hx]
  calc
    _ = (galoisToFundamentalGroup σ).asIso.hom.app Z z ≫ f.hom :=
      smul_naturality sₖ (geometricFiberFinite sₖ) f (galoisToFundamentalGroup σ) z
    _ = g.asIso.hom.app Z z ≫ f.hom := congrArg (· ≫ f.hom) hz
    _ = _ := (smul_naturality sₖ (geometricFiberFinite sₖ) f g z).symm

end Langlands.AbelianVariety

namespace Langlands.AbelianScheme.FiniteEtaleSubgroup.QuotientData

open Langlands.GroupScheme.Tate (Full Index)
open Langlands.GroupScheme.Tate.PrimeComparison
open Tate.PrimeAdic

variable {S : Scheme.{u}} {A : AbelianScheme S} {K : FiniteEtaleSubgroup A}
  (D : K.QuotientData) (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
  (hK : K.inclusion ≫ commHom (ℓ ^ n • 𝟙 A) = 0)

/-- The prime Tate image of reverse multiplication on a quotient is the kernel
of its forward quotient map on the indicated torsion coordinate. -/
theorem exists_primeMap_inverseMultiple_iff_levelMap_eq_zero (x : Integral A T ℓ) :
    (∃ y : Integral D.B T ℓ, map T ℓ (D.inverseMultiple (ℓ ^ n) hK) y = x) ↔
      levelMapLinear T ℓ D.q n (evaluation A T ℓ n x) = 0 := by
  let N : Index (fun _ => True) := ⟨ℓ ^ n, pow_pos (Fact.out : ℓ.Prime).pos n, trivial⟩
  let r := D.inverseMultiple (ℓ ^ n) hK
  have hqr : groupHom D.q ≫ groupHom r = GroupScheme.multiplication A.toGrp (N.val : ℤ) := by
    change groupHom (D.q ≫ r) = _
    rw [D.q_inverseMultiple, Tate.groupHom_nsmul_id]
  have hrq : groupHom r ≫ groupHom D.q =
      GroupScheme.multiplication D.B.toGrp (N.val : ℤ) := by
    change groupHom (r ≫ D.q) = _
    rw [D.inverseMultiple_q, Tate.groupHom_nsmul_id]
  have liftPrime (C : AbelianScheme S) (z : Integral C T ℓ) :
      ∃ z' : Full C.toGrp T, fullToPrime C.toGrp T ℓ z' = z := by
    let e := integralPrimeAwayEquiv C.toGrp T ℓ
    exact ⟨e.symm (z, 0), congrArg Prod.fst (e.apply_symm_apply (z, 0))⟩
  have hmap (y : Full D.B.toGrp T) :
      fullToPrime A.toGrp T ℓ (GroupScheme.Tate.map T (fun _ => True) (groupHom r) y) =
        map T ℓ r (fullToPrime D.B.toGrp T ℓ y) :=
    toPrime_map T (fun _ => True) ℓ (fun _ => trivial) (groupHom r) y
  have hfull (x' : Full A.toGrp T) :
      (∃ y : Full D.B.toGrp T, GroupScheme.Tate.map T (fun _ => True) (groupHom r) y = x') ↔
        levelMapLinear T ℓ D.q n (evaluation A T ℓ n (fullToPrime A.toGrp T ℓ x')) = 0 :=
    GroupScheme.Tate.exists_map_reverse_iff T N (groupHom D.q) (groupHom r) hqr hrq x'
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := liftPrime D.B y
    rw [← hy', ← hmap]
    exact (hfull _).mp ⟨y', rfl⟩
  · intro hx
    obtain ⟨x', hx'⟩ := liftPrime A x
    rw [← hx'] at hx
    obtain ⟨y', hy'⟩ := (hfull x').mpr hx
    exact ⟨fullToPrime D.B.toGrp T ℓ y', (hmap y').symm.trans
      ((congrArg (fullToPrime A.toGrp T ℓ) hy').trans hx')⟩

end Langlands.AbelianScheme.FiniteEtaleSubgroup.QuotientData

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.Tate AbelianScheme.Tate.PrimeAdic
open AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k]

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))

/-- A quotient by a subgroup of a prime-power torsion level, with its prescribed
geometric kernel. -/
structure TatePrimeQuotient (A : AbelianScheme Sₖ) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (M : Submodule ℤ_[ℓ] (Level A Tₖ ℓ n)) where
  K : FiniteEtaleSubgroup A
  D : K.QuotientData
  annihilated : K.inclusion ≫ commHom (ℓ ^ n • 𝟙 A) = 0
  level_map_eq_zero_iff (z : Level A Tₖ ℓ n) : levelMapLinear Tₖ ℓ D.q n z = 0 ↔ z ∈ M

namespace TatePrimeQuotient

variable {A : AbelianScheme (Spec (CommRingCat.of k))} {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
  {M : Submodule ℤ_[ℓ] (Level A (Over.mk (Spec.algebraMap k (AlgebraicClosure k))) ℓ n)}
  (Q : TatePrimeQuotient A ℓ n M)

/-- The reverse isogeny at the level used to form the quotient. -/
def reverse : Q.D.B ⟶ A := Q.D.inverseMultiple (ℓ ^ n) Q.annihilated

theorem q_reverse : Q.D.q ≫ Q.reverse = ℓ ^ n • 𝟙 A :=
  Q.D.q_inverseMultiple _ Q.annihilated

theorem reverse_q : Q.reverse ≫ Q.D.q = ℓ ^ n • 𝟙 Q.D.B :=
  Q.D.inverseMultiple_q _ Q.annihilated

/-- The reverse map realizes the preimage of the prescribed subgroup under
reduction to the torsion level. -/
theorem mem_range_reverse_iff (x : Integral A Tₖ ℓ) :
    x ∈ LinearMap.range (map Tₖ ℓ Q.reverse) ↔ evaluation A Tₖ ℓ n x ∈ M :=
  (Q.D.exists_primeMap_inverseMultiple_iff_levelMap_eq_zero Tₖ ℓ n Q.annihilated x).trans
    (Q.level_map_eq_zero_iff _)

end TatePrimeQuotient

/-- Every geometric prime-power torsion point lifts to the geometric
prime Tate module. -/
theorem surjective_tatePrimeEvaluation (A : AbelianScheme Sₖ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (n : ℕ) : Function.Surjective (evaluation A Tₖ ℓ n) := by
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hℓ
  exact GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow A.toGrp Tₖ ℓ
    (algClosedPointDivisibility Sₖ A (AlgebraicClosure k) sₖ ℓ hℓ') n

/-- The kernel of reduction at level `ℓ ^ n` is `ℓ ^ n` times the
geometric integral Tate module. -/
theorem ker_tatePrimeEvaluation (A : AbelianScheme Sₖ) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    LinearMap.ker (evaluation A Tₖ ℓ n) =
      LinearMap.range (LinearMap.lsmul ℤ_[ℓ] (Integral A Tₖ ℓ) ((ℓ ^ n : ℕ) : ℤ_[ℓ])) := by
  ext x
  change evaluation A Tₖ ℓ n x = 0 ↔
    ∃ y : Integral A Tₖ ℓ, ((ℓ ^ n : ℕ) : ℤ_[ℓ]) • y = x
  refine ⟨GroupScheme.Tate.PrimeAdic.exists_smul_eq_of_evaluation_eq_zero A.toGrp Tₖ ℓ x n, ?_⟩
  rintro ⟨y, rfl⟩
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact GroupScheme.Tate.level_nsmul_eq_zero A.toGrp Tₖ (ℓ ^ n) _

set_option maxHeartbeats 800000 in
/-- A subgroup of prime-power torsion stable under field Galois is the geometric
kernel of a quotient over the ground field. -/
theorem nonempty_tatePrimeQuotient {A : AbelianScheme Sₖ} (P : Prerequisites.{u})
    (W : DualWitness A) (lam : A ⟶ W.dual P) (hlam : W.IsPolarization P lam)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(Sₖ, ⊤))) (n : ℕ)
    (M : Submodule ℤ_[ℓ] (Level A Tₖ ℓ n))
    (hM : ∀ (σ : Gal(AlgebraicClosure k/k)) (z : Level A Tₖ ℓ n),
      levelMonodromyLinear sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ
        (primePower_isUnit ℓ hℓ) n (galoisToFundamentalGroup σ) z ∈ M ↔ z ∈ M) :
    Nonempty (TatePrimeQuotient A ℓ n M) := by
  let N := ℓ ^ n
  have hN : 0 < N := pow_pos (Fact.out : ℓ.Prime).pos n
  have hu : IsUnit (N : Γ(Sₖ, ⊤)) := primePower_isUnit ℓ hℓ n
  let G : CommGroupScheme Sₖ :=
    { toGrp := GroupScheme.kernel (GroupScheme.multiplication A.toGrp (N : ℤ)) }
  let : IsFinite G.X.hom := torsionKernel_isFinite torsionFiniteEtale A N hN hu
  let : Etale G.X.hom := torsionKernel_etale torsionFiniteEtale A N hN hu
  let e : Additive (Tₖ ⟶ G.X) ≃+ Level A Tₖ ℓ n :=
    GroupScheme.Tate.kernelLevelEquiv A.toGrp Tₖ N
  let M' : AddSubgroup (Additive (Tₖ ⟶ G.X)) := M.toAddSubgroup.comap e.toAddMonoidHom
  have hstable (g : FundamentalGroup sₖ (geometricFiberFinite sₖ))
      (x : Additive (Tₖ ⟶ G.X)) :
      groupMonodromy sₖ (geometricFiberFinite sₖ) G.toGrp g x ∈ M' ↔ x ∈ M' := by
    let Y := torsionCover torsionFiniteEtale A N hN hu
    obtain ⟨σ, hσ⟩ := exists_galois_eq_fiberMonodromy Y g x.toMul
    change e (Additive.ofMul (g.asIso.hom.app Y x.toMul)) ∈ M ↔ e x ∈ M
    have hg : levelMonodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A
        N hN hu (galoisToFundamentalGroup σ) (e x) =
        e (Additive.ofMul ((galoisToFundamentalGroup σ).asIso.hom.app Y x.toMul)) :=
      levelMonodromy_kernel sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A N hN hu
        (galoisToFundamentalGroup σ) x
    rw [← hσ, ← hg]
    exact hM σ (e x)
  obtain ⟨H, i, hfin, het, hclosed, himage⟩ :=
    invariantSubgroupRealization Sₖ (AlgebraicClosure k) sₖ (geometricFiberFinite sₖ)
      G M' hstable
  let : IsFinite H.X.hom := hfin
  let : Etale H.X.hom := het
  let : IsClosedImmersion (CommGroupScheme.hom i) := hclosed
  let i' := CommGroupScheme.groupHom i
  let K := FiniteEtaleSubgroup.ofTorsionSubgroup A N H i'
  have hK : K.inclusion ≫ commHom (N • 𝟙 A) = 0 :=
    FiniteEtaleSubgroup.ofTorsionSubgroup_annihilated A N H i'
  obtain ⟨D⟩ := W.nonempty_quotientData P properFibreAmpleAffineOpen lam hlam K
  refine ⟨⟨K, D, hK, fun z => ?_⟩⟩
  change GroupScheme.Tate.levelMap Tₖ (groupHom D.q) N z = 0 ↔ z ∈ M
  rw [D.levelMap_eq_zero_iff_exists_inclusion]
  have hz : z ∈ M ↔ e.symm z ∈ M' := by
    change z ∈ M ↔ e (e.symm z) ∈ M
    rw [e.apply_symm_apply]
  rw [hz, himage]
  apply exists_congr
  intro y
  let incl := GroupScheme.kernelι (GroupScheme.multiplication A.toGrp (N : ℤ))
  constructor
  · intro hy
    apply e.injective
    apply GroupScheme.Tate.toSection_injective A.toGrp Tₖ N
    rw [e.apply_symm_apply]
    change Additive.ofMul ((y.toMul ≫ i'.hom.hom) ≫ incl.hom.hom) =
      Additive.ofMul z.toMul.val
    change Additive.ofMul (y.toMul ≫ (i'.hom.hom ≫ incl.hom.hom)) =
      Additive.ofMul z.toMul.val at hy
    exact (congrArg Additive.ofMul (Category.assoc y.toMul i'.hom.hom incl.hom.hom)).trans hy
  · intro hy
    have he := congrArg (fun z' => GroupScheme.Tate.toSection A.toGrp Tₖ N (e z')) hy
    rw [e.apply_symm_apply] at he
    change Additive.ofMul ((y.toMul ≫ i'.hom.hom) ≫ incl.hom.hom) =
      Additive.ofMul z.toMul.val at he
    change Additive.ofMul (y.toMul ≫ (i'.hom.hom ≫ incl.hom.hom)) =
      Additive.ofMul z.toMul.val
    exact (congrArg Additive.ofMul (Category.assoc y.toMul i'.hom.hom incl.hom.hom)).symm.trans he

/-- Reduction of a Galois-stable integral submodule is the kernel at the
specified level of a quotient defined over the ground field. -/
theorem nonempty_tatePrimeQuotient_of_stable {A : AbelianScheme Sₖ} (P : Prerequisites.{u})
    (W : DualWitness A) (lam : A ⟶ W.dual P) (hlam : W.IsPolarization P lam)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(Sₖ, ⊤))) (n : ℕ)
    (L : Submodule ℤ_[ℓ] (Integral A Tₖ ℓ))
    (hL : ∀ (σ : Gal(AlgebraicClosure k/k)) (x : Integral A Tₖ ℓ),
      monodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ
        (primePower_isUnit ℓ hℓ) (galoisToFundamentalGroup σ) x ∈ L ↔ x ∈ L) :
    Nonempty (TatePrimeQuotient A ℓ n (L.map (evaluation A Tₖ ℓ n))) := by
  apply nonempty_tatePrimeQuotient P W lam hlam ℓ hℓ n
  intro σ z
  let g := galoisToFundamentalGroup σ
  let hu := primePower_isUnit ℓ hℓ
  let m := monodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A ℓ hu g
  let e := evaluation A Tₖ ℓ n
  let mₙ := levelMonodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A
    (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n) (hu n) g
  change mₙ z ∈ L.map e ↔ z ∈ L.map e
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, rfl⟩ := m.surjective y
    exact ⟨x, (hL σ x).mp hy, mₙ.injective (show mₙ (e x) = mₙ z from he)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨m x, (hL σ x).mpr hx, rfl⟩

/-- For a quotient by the reduction of `L`, the integral image of the reverse
map is the sum of `L` and the kernel of reduction. -/
theorem TatePrimeQuotient.range_reverse_eq_sup {A : AbelianScheme Sₖ} {ℓ : ℕ}
    [Fact ℓ.Prime] {n : ℕ} (L : Submodule ℤ_[ℓ] (Integral A Tₖ ℓ))
    (Q : TatePrimeQuotient A ℓ n (L.map (evaluation A Tₖ ℓ n))) :
    LinearMap.range (map Tₖ ℓ Q.reverse) =
      L ⊔ LinearMap.range
        (LinearMap.lsmul ℤ_[ℓ] (Integral A Tₖ ℓ) ((ℓ ^ n : ℕ) : ℤ_[ℓ])) := by
  rw [← ker_tatePrimeEvaluation, ← Submodule.comap_map_eq]
  ext x
  exact Q.mem_range_reverse_iff x

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.exists_galois_eq_fiberMonodromy
#print axioms Langlands.AbelianScheme.FiniteEtaleSubgroup.QuotientData.exists_primeMap_inverseMultiple_iff_levelMap_eq_zero
#print axioms Langlands.AbelianVariety.TatePrimeQuotient
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.reverse
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.q_reverse
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.reverse_q
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.mem_range_reverse_iff
#print axioms Langlands.AbelianVariety.surjective_tatePrimeEvaluation
#print axioms Langlands.AbelianVariety.ker_tatePrimeEvaluation
#print axioms Langlands.AbelianVariety.nonempty_tatePrimeQuotient
#print axioms Langlands.AbelianVariety.nonempty_tatePrimeQuotient_of_stable
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.range_reverse_eq_sup
