import Langlands.Geometry.Building.TameDescent.CoprimeSplitRank
import Langlands.Geometry.Building.TameDescent.RamifiedTorusReflection
import Langlands.Geometry.Building.TorusFiltration.TameDegree
import Langlands.Geometry.Building.TorusFiltration.TameGalois
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.GroupScheme.Torus.InducedCompositum
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.SeparableValueArithmetic

/-! # Base change of building data along the maximal unramified fields of a tame extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building

section ResidueCharacteristic

open ValuativeRel

variable (A : Type u) [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]

/-- A natural number vanishes in the residue field of a nonarchimedean local field exactly when
its value is less than one. -/
theorem natCast_residueField_eq_zero_iff (n : ℕ) : (n : 𝓀[A]) = 0 ↔ (n : A) <ᵥ 1 := by
  have hle : valuation A (n : A) ≤ 1 := by
    simpa using (Valuation.integer.integers (valuation A)).map_le_one (n : 𝒪[A])
  rw [← map_natCast (IsLocalRing.residue 𝒪[A]) n, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation A)).isUnit_iff_valuation_eq_one, map_natCast,
    Valuation.vlt_one_iff (valuation A)]
  exact ⟨fun h => lt_of_le_of_ne hle h, fun h => h.ne⟩

/-- An extension of nonarchimedean local fields does not change the residue characteristic. -/
theorem ringChar_residueField_eq {A B : Type u} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra A B] [ValuativeExtension A B] :
    ringChar 𝓀[B] = ringChar 𝓀[A] := by
  have key (n : ℕ) : (n : 𝓀[B]) = 0 ↔ (n : 𝓀[A]) = 0 := by
    rw [natCast_residueField_eq_zero_iff, natCast_residueField_eq_zero_iff,
      ← map_natCast (algebraMap A B) n, ← map_one (algebraMap A B),
      ValuativeExtension.vlt_iff_vlt]
  have : CharP 𝓀[B] (ringChar 𝓀[A]) :=
    ⟨fun n => (key n).trans (CharP.cast_eq_zero_iff 𝓀[A] _ n)⟩
  exact ringChar.eq 𝓀[B] _

end ResidueCharacteristic

/-- In a finite Galois extension `E/k`, for a valuation of `E` invariant under `Gal(E/k)`, the
`[E : k]`-th power of the value of `x` is the value of its norm. -/
theorem valuation_pow_finrank_eq_norm {k E : Type u} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] (v : Valuation E ℝ≥0)
    (hinv : ∀ (σ : E ≃ₐ[k] E) (z : E), v (σ z) = v z) (x : E) :
    v x ^ Module.finrank k E = v (algebraMap k E (Algebra.norm k x)) := by
  rw [Algebra.norm_eq_prod_automorphisms, map_prod,
    Finset.prod_congr rfl (fun σ _ => hinv σ x), Finset.prod_const, Finset.card_univ,
    Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]

/-- An induced torus over a subfield `k` of a separably closed field `C` is split by a finite
Galois extension of `k` inside `C`. -/
theorem _root_.Langlands.GroupScheme.IsInducedTorus.exists_intermediateField_splitting
    {k C : Type u} [Field k] [Field C] [Algebra k C] [IsSepClosed C]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsInducedTorus T) :
    ∃ N : IntermediateField k C, FiniteDimensional k N ∧ IsGalois k N ∧
      IsSplitTorus (baseChanged k N T.toGrp) := by
  obtain ⟨E, _, _, _, _, hs, -⟩ := hT
  let φ : E →ₐ[k] C := IsSepClosed.lift
  let e : E ≃ₐ[k] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  let : Algebra E φ.fieldRange := e.toRingHom.toAlgebra
  have : IsScalarTower k E φ.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  exact ⟨φ.fieldRange, e.toLinearEquiv.finiteDimensional, IsGalois.of_algEquiv e,
    IsSplitTorus.baseChange_fieldTower k E φ.fieldRange T.toGrp hs⟩

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F
local notation "T'" T => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) T

set_option maxHeartbeats 1000000 in
/-- Along the maximal unramified fields `K → K'` of a finite extension `L/F`, with `K'/K`
finite Galois of degree prime to the degree of a finite Galois splitting field `E` of the
centralizer of a maximal split torus `S` of `G`, the base change of `S` is a maximal split
torus of the base change of `G`. -/
theorem isMaximalSplitTorus_baseChange_of_coprime
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    [FiniteDimensional K K'] [IsGalois K K']
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    {S : CommGroupScheme (Spec (CommRingCat.of K))} {G : GroupScheme (Spec (CommRingCat.of K))}
    {i : S.toGrp ⟶ G} (C : CentralizerDatum i) (hi : IsMaximalSplitTorus i) (hT : IsTorus C.Z)
    (hTE : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap K E)).obj C.Z)) :
    IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap K K')).obj S)
      ((GroupScheme.baseChange (algebraBaseMap K K')).map i) := by
  let M := transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) E
  let := transportedCompositum.instIsScalarTowerBase j.toRingEquiv
    (sepClosureEquiv_algebraMap F L j hj) E
  let := transportedCompositum.instIsScalarTowerTop j.toRingEquiv
    (sepClosureEquiv_algebraMap F L j hj) E
  let b := algebraBaseMap K K'
  let jj := (GroupScheme.baseChange b).map C.j
  have hC : (torusCentralizer (T := (CommGroupScheme.baseChange b).obj S)
      ((GroupScheme.baseChange b).map i)).IsRepresentedBy jj :=
    C.isRepresentedBy_baseChange
  have hjj : IsClosedSubgroup jj := C.isClosedSubgroup.baseChange b
  let T : CommGroupScheme (Spec (CommRingCat.of K)) := { C.Z with comm := hT.isCommMonObj }
  have hTr := IsTorus.isConnectedReductive_of_fieldSplitting hT
  let : IsAffineHom T.X.hom := hTr.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let : Smooth T.X.hom := hTr.smooth
  have hi₀ : IsMaximalSplitTorus C.s := by
    rw [← C.comp_eq] at hi
    exact hi.of_comp C.isClosedSubgroup
  have hsurj := cocharacterBaseChange_surjective_of_restrictNormal K K' E M T hTE
    (transportedCompositum_restrictNormal_bijective j.toRingEquiv
      (sepClosureEquiv_algebraMap F L j hj) E hc).surjective
  have hlargest : IsLargestSplitSubtorus (H := T) C.s := hi₀.isLargestSplitSubtorus
  have hh := (hlargest.baseChange_of_cocharacter_surjective hsurj).isMaximalSplitTorus
  have hcent : torusCentralizer (T := (CommGroupScheme.baseChange b).obj S)
      (((GroupScheme.baseChange b).map C.s) ≫ jj) ≤
      SubgroupFunctor.range jj := by
    rw [C.comp_eq_baseChange, hC.2]
  have h := hh.comp_of_torusCentralizer_le_range hjj hcent
  rwa [C.comp_eq_baseChange] at h

set_option maxHeartbeats 2000000 in
/-- Let `M` be a finite tamely ramified extension of `K = F^ur` inside `F^sep`, of degree prime
to `[K' : K]`. The field generated over `K'` by the image of `M` under `j` is tamely ramified
over `K'`: its degree over `K'` is `[M : K]`, and the `[M : K]`-th power of the value of an
element is the value of its norm to `K'`, a value of `L`. -/
theorem isTamelyRamified_transportedCompositum [FiniteDimensional K K'] [IsGalois K K']
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
    (hc : (Module.finrank K K').Coprime (Module.finrank K M))
    (hM : IsTamelyRamifiedOverUnramifiedClosure F M) :
    IsTamelyRamifiedOverUnramifiedClosure L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M) := by
  let := transportedCompositum.instIsScalarTowerBase j.toRingEquiv
    (sepClosureEquiv_algebraMap F L j hj) M
  have hcard : Module.finrank K'
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M) =
      Module.finrank K M := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_eq_of_bijective _ (transportedCompositum_restrictNormal_bijective
      j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M hc)
  refine ⟨Module.finrank K'
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M),
    Module.finrank_pos, ?_, fun x hx => ?_⟩
  · rw [hcard, ringChar_residueField_eq (A := F) (B := L)]
    exact not_dvd_finrank_of_tame F M hM
  · obtain ⟨a, ha⟩ := LocalGalois.Separable.fixedFieldValuesFromBase L (Algebra.norm K' x)
    refine ⟨a, ?_⟩
    have hv := valuation_pow_finrank_eq_norm (k := K') (intermediateValuation L
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M))
      (fun σ z => transportedCompositum_valuation_invariant F L j hj M (σ.restrictScalars K) z) x
    rw [hv, intermediateValuation_apply]
    have hb := LocalGalois.Separable.fixedFieldValuation_base L a
    change LocalGalois.Separable.fixedFieldValuation L (Algebra.norm K' x) = _
    rw [ha, ← hb]
    rfl

set_option maxHeartbeats 2000000 in
/-- Let `M` be a finite Galois extension of `K` inside `F^sep` over which the torus `T` becomes
induced. Then `T_{K'}` becomes induced over the field generated over `K'` by the image of `M`
under `j`. -/
theorem isInducedTorus_transportedCompositum [FiniteDimensional K K'] [IsGalois K K']
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
    (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (hT : IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap K M)).obj T)) :
    IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap K'
      (transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M))).obj
        (T' T)) := by
  obtain ⟨N, hNfin, hNgal, hN⟩ := hT.exists_intermediateField_splitting (C := Ω)
  let hj₁ := sepClosureEquiv_algebraMap F L j hj
  let M₂ := transportedCompositum j.toRingEquiv hj₁ M
  have hfin : FiniteDimensional M M₂ :=
    transportedCompositum.instFiniteDimensionalTop j.toRingEquiv hj₁ M
  have hgal : IsGalois M M₂ := transportedCompositum.instIsGaloisTop j.toRingEquiv hj₁ M
  have hj₂ : ∀ a : M, j.toRingEquiv (algebraMap M Ω a) =
      algebraMap M₂ (SeparableClosure L) (algebraMap M M₂ a) := fun a =>
    (transportedCompositum_algebraMap_top j.toRingEquiv hj₁ M a).symm
  have h := @inducedCommonSplitting M M₂ N (transportedCompositum j.toRingEquiv hj₂ N) _ _ _ _
    (transportedCompositum.instAlgebraTop j.toRingEquiv hj₁ M) _
    (transportedCompositum.instAlgebraBase j.toRingEquiv hj₂ N) _
    (transportedCompositum.instAlgebraTop j.toRingEquiv hj₂ N)
    (transportedCompositum.instIsScalarTowerBase j.toRingEquiv hj₂ N)
    (transportedCompositum.instIsScalarTowerTop j.toRingEquiv hj₂ N)
    hNfin hNgal
    (transportedCompositum.instFiniteDimensional j.toRingEquiv hj₂ N)
    (transportedCompositum.instIsGalois j.toRingEquiv hj₂ N)
    _ hT hN
  let e₁ := @baseChangeFieldTowerIso K K' M₂ _ _ _ _
    (transportedCompositum.instAlgebraBase j.toRingEquiv hj₁ M) _
    (transportedCompositum.instIsScalarTowerBase j.toRingEquiv hj₁ M) T.toGrp
  let e₂ := @baseChangeFieldTowerIso K M M₂ _ _ _ _
    (transportedCompositum.instAlgebraBase j.toRingEquiv hj₁ M)
    (transportedCompositum.instAlgebraTop j.toRingEquiv hj₁ M)
    (transportedCompositum.instIsScalarTowerTop j.toRingEquiv hj₁ M) T.toGrp
  exact IsInducedTorus.of_iso (e₁.symm ≪≫ e₂) h

set_option maxHeartbeats 2000000 in
/-- **Weak inducedness after tame base change.** Let `T` be a torus over `K` that becomes
induced over a finite tamely ramified extension `M` of `K` inside `F^sep`, of degree prime to
`[K' : K]`. Then `T_{K'}` is weakly induced: it becomes induced over the field generated over
`K'` by the image of `M` under `j`, which is finite and tamely ramified over `K'`. -/
theorem isWeaklyInducedTorus_baseChange [FiniteDimensional K K'] [IsGalois K K']
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (M : IntermediateField K Ω) [FiniteDimensional K M]
    (hc : (Module.finrank K K').Coprime (Module.finrank K M))
    (hM : IsTamelyRamifiedOverUnramifiedClosure F M)
    (hT : IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap K M)).obj T)) :
    IsWeaklyInducedTorus L (T' T) := by
  have := isGalois_of_isTamelyRamified F M hM
  refine ⟨transportedCompositum j.toRingEquiv (sepClosureEquiv_algebraMap F L j hj) M, ?_,
    isTamelyRamified_transportedCompositum F L j hj M hc hM,
    isInducedTorus_transportedCompositum F L j hj M T hT⟩
  exact transportedCompositum.instFiniteDimensional j.toRingEquiv
    (sepClosureEquiv_algebraMap F L j hj) M

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building.MaximalUnramified

set_option maxHeartbeats 1000000 in
/-- **Weak inducedness after tame base change.** Let `L/F` be a finite extension of
nonarchimedean local fields inside `F^sep`, `j : F^sep ≃ L^sep` an `L`-isomorphism, and
`K = F^ur → K' = L^ur` the induced map of maximal unramified extensions, with `K'/K` finite
Galois. If a torus `T` over `K` becomes induced over a finite tamely ramified extension `M` of
`K` inside `F^sep` with `[M : K]` prime to `[K' : K]`, then `T_{K'}` is weakly induced. -/
def TameBaseChangeWeaklyInducedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    [Algebra (inertiaFixedField F) (inertiaFixedField L)]
    [FiniteDimensional (inertiaFixedField F) (inertiaFixedField L)]
    [IsGalois (inertiaFixedField F) (inertiaFixedField L)],
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (M : IntermediateField (inertiaFixedField F) (SeparableClosure F))
      [FiniteDimensional (inertiaFixedField F) M],
      (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime
        (Module.finrank (inertiaFixedField F) M) →
      IsTamelyRamifiedOverUnramifiedClosure F M →
      IsInducedTorus
        ((CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) M)).obj T) →
      IsWeaklyInducedTorus L
        ((CommGroupScheme.baseChange (baseMap (inertiaFixedField F) (inertiaFixedField L))).obj T)

open Lean Meta Elab Tactic in
set_option maxHeartbeats 1000000 in
/-- Proof of `TameBaseChangeWeaklyInducedStatement` by `isWeaklyInducedTorus_baseChange`. The
binder types of the statement agree with those of the theorem up to proof irrelevance, so the
application is assigned to the goal directly and type checked by the kernel. -/
theorem tameBaseChangeWeaklyInduced : TameBaseChangeWeaklyInducedStatement.{u} := by
  intro F i₁ i₂ i₃ i₄ L i₅ i₆ i₇ i₈ i₉ j i₁₀ i₁₁ i₁₂ hj T M i₁₃ hc hM hT
  run_tac withMainContext do
    let names := [`F, `i₁, `i₂, `i₃, `i₄, `L, `i₅, `i₆, `i₇, `i₈, `i₉, `j, `i₁₀, `i₁₁, `i₁₂,
      `hj, `T, `M, `i₁₃, `hc, `hM, `hT]
    let args ← names.toArray.mapM fun n => return (← getLocalDeclFromUserName n).toExpr
    let c ← mkConstWithLevelParams ``isWeaklyInducedTorus_baseChange
    (← getMainGoal).assign (mkAppN c args)

end Langlands.Geometry.Building.MaximalUnramified
