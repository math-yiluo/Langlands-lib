import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.ZetaFunction.HasseWeil
import WeilConjectures.ZetaFunction.SmoothProper
import WeilConjectures.WeilSheaf.SmoothPurityDescentUnit
import WeilConjectures.WeilSheaf.CohomologyShift
import WeilConjectures.WeilSheaf.CohomologyAdicConstant
import WeilConjectures.WeilSheaf.Finiteness
import WeilConjectures.AlgebraicGeometry.Sites.ConstantModSheaf
import WeilConjectures.AlgebraicGeometry.Curve.BaseChange
import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerAffineLine
import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.BettiCardinalities

/-!
# Cohomology of a smooth proper curve with constant coefficients

Let `X` be a smooth proper geometrically connected curve of genus `g` over a finite field `k`
and `X_k̄` its geometric fibre. This file computes the cohomology of `X_k̄` with constant
coefficients in the two forms used by the Euler–Poincaré formula
(Raynaud 1965, p. 129 and p. 136):

* `ℓ`-adically, for the Weil realization of the monoidal unit `𝟙_` of `Dᵇc(X)⟦E⟧`, the
  compactly supported cohomology has dimensions `1, 2g, 1` in degrees `0, 1, 2` and vanishes
  in all other degrees (`compactCohomologyDimension_unit_zero`, `_one`, `_two`, `_eq_zero`);
* with coefficients in a finite field `Λ` of characteristic `ℓ ≠ char k`, the groups
  `H^i_c(X_k̄, Λ)` are finite-dimensional with the same dimensions
  (`finiteDimensional_torsionCompactCohomology_constant`,
  `finrank_torsionCompactCohomology_constant_zero`, `_one`, `_two`, `_eq_zero`).

The ingredients that hold more generally are stated separately: compactly supported and
ordinary cohomology of the unit agree on a proper `X`
(`compactCohomologyDimension_unit_of_isProper`); the cohomology of the constant sheaf of a
finite group killed by a prime `p` is determined by that of `ℤ/p`
(`natCard_sheafH_constantSheaf_of_nsmul_eq_zero`); and the dimension of `H^q(Y, Λ)` is read off
the cardinality of `H^q(Y, ℤ/p)` (`finrank_cohomology_constantTorsionSheaf`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Adic

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option synthInstance.maxHeartbeats 400000 in
/-- For `X` proper over the finite field `k`, the dimension of `H^n_c(X_k̄, 𝟙)` for the Weil
realization of the unit `𝟙_` of `Dᵇc(X)⟦E⟧` is the dimension of the ordinary cohomology
`H^n(X_k̄, ℚ̄_ℓ)` of the constant Weil sheaf `WeilSheaf.adicConstant`. -/
theorem compactCohomologyDimension_unit_of_isProper (X : Over (Spec (.of k)))
    [IsProper X.hom] (n : ℤ) :
    compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) n =
      letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
        inferInstanceAs (LocallyOfFiniteType X.hom)
      letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
      letI : QuasiSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated X.hom)
      Module.finrank (PadicAlgCl ℓ)
        ((WeilSheaf.adicConstant k ℓ X.left).cohomology n).carrier := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  have : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  unfold compactCohomologyDimension
  obtain ⟨e⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology
    (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ X.left)) n
  exact ((WeilComplex.compactlySupportedCohomologyEquivOfIso
    (WeilComplex.finiteBaseNativeDescentUnitIso (k₀ := k) (l := ℓ) (X := X.left)) n).trans
      e).toLinearEquiv.finrank_eq

section Curve

variable (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  [GeometricallyConnected X.hom]

omit [SmoothOfRelativeDimension 1 X.hom] in
set_option synthInstance.maxHeartbeats 400000 in
/-- `dim H^0_c(X_k̄, ℚ̄_ℓ) = 1` for a proper geometrically connected `X`. -/
theorem compactCohomologyDimension_unit_zero :
    compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) 0 = 1 := by
  rw [compactCohomologyDimension_unit_of_isProper]
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  have : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  have : GeometricallyConnected (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected X.hom)
  exact WeilSheaf.finrank_cohomology_zero_adicConstant (k₀ := k) (l := ℓ) (X := X.left)

set_option synthInstance.maxHeartbeats 400000 in
/-- `dim H^2_c(X_k̄, ℚ̄_ℓ) = 1` for a smooth proper geometrically connected curve: the
determinant factor `P_2 = 1 - qT` has degree one. -/
theorem compactCohomologyDimension_unit_two :
    compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) 2 = 1 := by
  rw [compactCohomologyDimension_unit_of_isProper]
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 X.hom)
  have : GeometricallyConnected (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected X.hom)
  have h := Scheme.frobeniusCharpolyRev_two_mul k ℓ X.left 1
  rw [← Scheme.natDegree_frobeniusCharpolyRev]
  have hq : ((Nat.card k : PadicAlgCl ℓ) ^ 1) ≠ 0 := by
    rw [pow_one, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  simp only [Nat.cast_one, mul_one] at h
  rw [h, Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
    rw [Polynomial.natDegree_C_mul_X _ hq]
  simp

set_option synthInstance.maxHeartbeats 400000 in
/-- `dim H^1_c(X_k̄, ℚ̄_ℓ) = 2g` for a smooth proper geometrically connected curve of genus `g`:
the determinant factor `P_1` is the image of the integral polynomial of the Weil factorization
of the zeta function, whose degree is `2g`. -/
theorem compactCohomologyDimension_unit_one :
    compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) 1 =
      2 * X.hom.genus := by
  rw [compactCohomologyDimension_unit_of_isProper]
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 X.hom)
  have : GeometricallyConnected (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected X.hom)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyIntegral X.hom := .of_smooth_of_geometricallyConnected X.hom
  obtain ⟨P, hfact, -, -, hP⟩ :=
    Scheme.exists_isWeilFactorization_of_prime (k₀ := k) (l := ℓ) (X := X.left) 1
  have hdeg := Scheme.Hom.natDegree_eq_two_mul_genus_of_isWeilFactorization X.hom hfact
  have h1 := hP 1
  rw [← hdeg, ← Scheme.natDegree_frobeniusCharpolyRev]
  have h1' : ((((1 : Fin (2 * 1 + 1)) : ℕ) : ℤ)) = 1 := rfl
  rw [h1'] at h1
  rw [← h1, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]

omit [GeometricallyConnected X.hom] in
set_option synthInstance.maxHeartbeats 400000 in
/-- `H^n_c(X_k̄, ℚ̄_ℓ) = 0` for a smooth proper curve and `n ∉ {0, 1, 2}`. -/
theorem compactCohomologyDimension_unit_eq_zero {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) n = 0 := by
  rw [compactCohomologyDimension_unit_of_isProper]
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 X.hom)
  have := WeilSheaf.subsingleton_cohomology_adicConstant (k₀ := k) (l := ℓ) X.left 1
    (i := n) (by omega)
  exact Module.finrank_zero_of_subsingleton

end Curve

end Adic

section Numerical

/-- The alternating sum of a sequence of Betti numbers `1, 2g, 1` in degrees `0, 1, 2`, zero
elsewhere, is `2 - 2g`, and the sequence has finite support. -/
theorem support_finite_and_alternatingSum_eq_two_sub_two_mul {b : ℤ → ℕ} (g : ℕ) (h0 : b 0 = 1) (h1 : b 1 = 2 * g) (h2 : b 2 = 1)
    (h : ∀ n, n ≠ 0 → n ≠ 1 → n ≠ 2 → b n = 0) :
    (Function.support b).Finite ∧
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (b n : ℤ) = 2 - 2 * (g : ℤ) := by
  have hsupp : Function.support b ⊆ (({0, 1, 2} : Finset ℤ) : Set ℤ) := by
    intro n hn
    by_contra hn'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hn'
    exact hn (h n hn'.1 hn'.2.1 hn'.2.2)
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := ({0, 1, 2} : Finset ℤ))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h0, h1, h2]
    have h2' : (2 : ℤ).negOnePow = 1 := by simpa using Int.negOnePow_two_mul 1
    rw [Int.negOnePow_zero, Int.negOnePow_one, h2']
    push_cast
    ring
  · intro n hn
    refine hsupp ?_
    intro hb
    exact hn (by simp [hb])

end Numerical

section Torsion

/-- **Constant sheaves of finite `𝔽_p`-vector spaces.** Let `M` be a finite abelian group killed
by the prime `p`, so `|M| = p^d` for some `d`. On every scheme `Y`, the constant étale sheaf `M_Y`
is a direct sum of `d` copies of `ℤ/p`, so `|H^q(Y, M)| = |H^q(Y, ℤ/p)|^d`. -/
theorem natCard_sheafH_constantSheaf_of_nsmul_eq_zero (Y : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (M : Type (u + 1)) [AddCommGroup M] [Finite M] (hM : ∀ x : M, p • x = 0) :
    ∃ d : ℕ, Nat.card M = p ^ d ∧ ∀ q : ℕ,
      Nat.card (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of M)) q) = Nat.card (Sheaf.H (Y.constantZMod p) q) ^ d := by
  classical
  let R := ULift.{u + 1} (ZMod p)
  let : Module (ZMod p) M := AddCommGroup.zmodModule hM
  let : Module R M := Module.compHom M ULift.ringEquiv.toRingHom
  let B := Module.Basis.ofVectorSpaceIndex R M
  let b : Module.Basis B R M := Module.Basis.ofVectorSpace R M
  have : Finite B := Finite.of_injective b b.injective
  let := Fintype.ofFinite B
  let a : B → ModuleCat.{u + 1} R := fun _ ↦ ModuleCat.of R R
  let T := forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1} ⋙
    constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
  let eM : (∐ a) ≅ ModuleCat.of R M :=
    (colimit.isColimit (Discrete.functor a)).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit R R B) ≪≫ b.repr.symm.toModuleIso
  let e : (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of M) ≅
      ⨁ fun _ : B ↦ Y.constantZMod p :=
    T.mapIso eM.symm ≪≫ PreservesCoproduct.iso T a ≪≫
      (biproduct.isoCoproduct (fun _ : B ↦ Y.constantZMod p)).symm
  refine ⟨Nat.card B, ?_, fun q ↦ ?_⟩
  · rw [Nat.card_congr (b.repr.toEquiv.trans Finsupp.equivFunOnFinite), Nat.card_fun,
      Nat.card_ulift, Nat.card_zmod]
  · rw [Nat.card_congr (Equiv.ofBijective _ (Sheaf.H.map_bijective_of_iso e q)),
      Nat.card_congr (Abelian.Ext.addEquivBiproduct _ (biproduct.isBilimit _) q).toEquiv,
      Nat.card_fun]

/-- A vector space over a finite field with `|Λ|^b` elements has dimension `b`. -/
theorem finiteDimensional_and_finrank_eq_of_natCard_eq_pow {Λ V : Type*} [Field Λ] [Finite Λ]
    [AddCommGroup V] [Module Λ V] {b : ℕ} (h : Nat.card V = Nat.card Λ ^ b) :
    FiniteDimensional Λ V ∧ Module.finrank Λ V = b := by
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ Nat.card_pos.ne')
  refine ⟨inferInstance, ?_⟩
  have h2 : 2 ≤ Nat.card Λ := Finite.one_lt_card
  exact Nat.pow_right_injective h2 (Module.natCard_eq_pow_finrank.symm.trans h)

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

/-- The étale cohomology `H^q(Y, Λ)` of the constant sheaf of a finite field `Λ` of
characteristic `p` on a quasi-compact quasi-separated scheme has dimension `b` if
`|H^q(Y, ℤ/p)| = p^b`. -/
theorem finrank_cohomology_constantTorsionSheaf (Y : Scheme.{u}) [CompactSpace Y]
    [QuasiSeparatedSpace Y] (q : ℕ) {b : ℕ}
    (hb : Nat.card (Sheaf.H (Y.constantZMod (ringChar Λ)) q) = ringChar Λ ^ b) :
    FiniteDimensional Λ ((Etale.cohomology (ModuleCat.{u + 1} Λ) Y q).obj
        ((DerivedCategory.singleFunctor _ 0).obj (constantTorsionSheaf Λ Y))) ∧
      Module.finrank Λ ((Etale.cohomology (ModuleCat.{u + 1} Λ) Y q).obj
        ((DerivedCategory.singleFunctor _ 0).obj (constantTorsionSheaf Λ Y))) = b := by
  have hp : Fact (ringChar Λ).Prime := ⟨CharP.prime_ringChar Λ⟩
  have hM : ∀ x : Λ, ringChar Λ • x = 0 := fun x ↦ by
    rw [nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]
  obtain ⟨d, hd, hcard⟩ := natCard_sheafH_constantSheaf_of_nsmul_eq_zero Y (ringChar Λ) Λ hM
  obtain ⟨e⟩ := Etale.nonempty_cohomology_singleFunctor_iso_sheafH Λ Y
    (constantTorsionSheaf Λ Y) q
  refine finiteDimensional_and_finrank_eq_of_natCard_eq_pow ?_
  have h1 := Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv
  have h2 := Nat.card_congr (Equiv.ofBijective _
    (Sheaf.H.map_bijective_of_iso (Etale.forget₂SheafConstantSheafIso Λ Y) q))
  refine h1.trans (h2.trans ((hcard q).trans ?_))
  rw [hb, hd, ← pow_mul, ← pow_mul, mul_comm]

end Torsion

section TorsionCurve

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- For a `k`-scheme `f : Y ⟶ Spec k` whose geometric fibre is proper over `k̄`,
`H^i_c(Y_k̄, Λ) ≅ H^i(Y_k̄, Λ)`: the pullback of the constant sheaf `Λ` to `Y_k̄` is the constant
sheaf, and compactly supported and ordinary derived global sections agree for a proper
morphism. -/
noncomputable def torsionCompactCohomologyConstantIso (Λ : Type (u + 1)) [Field Λ]
    (f : Y ⟶ Spec (.of k)) [HasCompactification f]
    [IsProper f.geometricFiberToAlgebraicClosure] (i : ℤ) :
    torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) i ≅
      (Etale.cohomology (ModuleCat.{u + 1} Λ) f.geometricFiber i).obj
        ((DerivedCategory.singleFunctor _ 0).obj (constantTorsionSheaf Λ f.geometricFiber)) :=
  (Etale.compactlySupportedCohomology (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure i).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso
      ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) f.geometricFiberProj).app
        (ModuleCat.of Λ Λ))) ≪≫
  (Functor.isoWhiskerRight (Etale.compactlySupportedGlobalSectionsIsoOfIsProper
      (ModuleCat.{u + 1} Λ) f.geometricFiberToAlgebraicClosure) _).app _

/-- A prime `ℓ` different from the characteristic of `k` is nonzero in `k̄`. -/
theorem natCast_ne_zero_algebraicClosure {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ ringChar k) :
    (ℓ : AlgebraicClosure k) ≠ 0 := by
  intro h0
  have h1 : (ℓ : k) = 0 := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_natCast, h0, map_zero]
  have h2 := ringChar.dvd h1
  rcases hℓ.eq_one_or_self_of_dvd _ h2 with h3 | h3
  · exact CharP.ringChar_ne_one h3
  · exact h h3.symm

variable (f : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyConnected f]

/-- The geometric fibre of a smooth proper geometrically connected curve is a smooth proper
connected curve of the same genus. -/
theorem geometricFiber_smooth_proper_connected_genus :
    SmoothOfRelativeDimension 1 f.geometricFiberToAlgebraicClosure ∧
      IsProper f.geometricFiberToAlgebraicClosure ∧ ConnectedSpace f.geometricFiber ∧
      f.geometricFiberToAlgebraicClosure.genus = f.genus := by
  obtain ⟨hs, -, hp, -⟩ := f.baseChangeField_isCurve (AlgebraicClosure k)
  let : Y.Over (Spec (.of k)) := ⟨f⟩
  have : GeometricallyConnected (Y ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  exact ⟨hs, hp ‹_›, connectedSpace_geometricFiber (k₀ := k) (Y := Y),
    f.genus_baseChangeField (AlgebraicClosure k)⟩

/-- **Cohomology of `ℤ/ℓ` on the geometric fibre of a curve.** For a smooth proper
geometrically connected curve `f : Y ⟶ Spec k` of genus `g` and `ℓ` invertible in `k̄`,
`|H^0(Y_k̄, ℤ/ℓ)| = |H^2(Y_k̄, ℤ/ℓ)| = ℓ`, `|H^1(Y_k̄, ℤ/ℓ)| = ℓ^{2g}` and `|H^q(Y_k̄, ℤ/ℓ)| = 1`
for `q > 2`. -/
theorem natCard_sheafH_constantZMod_geometricFiber (ℓ : ℕ)
    (hℓ : (ℓ : AlgebraicClosure k) ≠ 0) :
    Nat.card (Sheaf.H (f.geometricFiber.constantZMod ℓ) 0) = ℓ ^ 1 ∧
      Nat.card (Sheaf.H (f.geometricFiber.constantZMod ℓ) 1) = ℓ ^ (2 * f.genus) ∧
      Nat.card (Sheaf.H (f.geometricFiber.constantZMod ℓ) 2) = ℓ ^ 1 ∧
      ∀ q, 2 < q → Nat.card (Sheaf.H (f.geometricFiber.constantZMod ℓ) q) = ℓ ^ 0 := by
  obtain ⟨hs, hp, hc, hg⟩ := geometricFiber_smooth_proper_connected_genus f
  have : Smooth f.geometricFiberToAlgebraicClosure := hs.smooth
  have : IsConnectedCurve f.geometricFiberToAlgebraicClosure :=
    Scheme.isConnectedCurve_of_smoothOfRelativeDimension_one _
  obtain ⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩, h3⟩ :=
    IsConnectedCurve.sheafH_constantZMod_of_isProper f.geometricFiberToAlgebraicClosure ℓ hℓ
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact hℓ Nat.cast_zero
  have : NeZero ℓ := ⟨hℓ0⟩
  refine ⟨?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [Nat.card_congr e0.toEquiv, Nat.card_zmod, pow_one]
  · rw [Nat.card_congr e1.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hg]
  · rw [Nat.card_congr e2.toEquiv, Nat.card_zmod, pow_one]
  · have := h3 q hq
    rw [Nat.card_of_subsingleton (0 : Sheaf.H _ q), pow_zero]

section Dimension

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (hΛ : ringChar Λ ≠ ringChar k)
include hΛ

omit hΛ in
/-- If `|H^q(Y_k̄, ℤ/ℓ)| = ℓ^b` for `ℓ` the characteristic of `Λ`, then `H^q_c(Y_k̄, Λ)` is
finite-dimensional of dimension `b`. -/
theorem finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard (q : ℕ) {b : ℕ}
    (hb : Nat.card (Sheaf.H (f.geometricFiber.constantZMod (ringChar Λ)) q) = ringChar Λ ^ b) :
    FiniteDimensional Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) q) ∧
      Module.finrank Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) q) = b := by
  obtain ⟨hs, hp, hc, hg⟩ := geometricFiber_smooth_proper_connected_genus f
  have := Scheme.isNoetherian_of_isProper f.geometricFiberToAlgebraicClosure
  let e := (torsionCompactCohomologyConstantIso Λ f (q : ℤ)).toLinearEquiv
  obtain ⟨h1, h2⟩ := finrank_cohomology_constantTorsionSheaf Λ f.geometricFiber q hb
  exact ⟨LinearEquiv.finiteDimensional e.symm, e.finrank_eq.trans h2⟩

omit [Finite Λ] hΛ in
/-- `H^i_c(Y_k̄, Λ) = 0` for `i < 0`. -/
theorem subsingleton_torsionCompactCohomology_constant_of_neg {i : ℤ} (hi : i < 0) :
    Subsingleton (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) i) := by
  obtain ⟨hs, hp, hc, hg⟩ := geometricFiber_smooth_proper_connected_genus f
  have h := Etale.isZero_cohomology_singleFunctor_of_neg Λ f.geometricFiber
    (constantTorsionSheaf Λ f.geometricFiber) hi
  exact ModuleCat.isZero_iff_subsingleton.1 (h.of_iso (torsionCompactCohomologyConstantIso Λ f i))

/-- Every `H^i_c(Y_k̄, Λ)` is finite-dimensional. -/
theorem finiteDimensional_torsionCompactCohomology_constant (i : ℤ) :
    FiniteDimensional Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) i) := by
  have hℓ := natCast_ne_zero_algebraicClosure (CharP.prime_ringChar Λ) hΛ
  obtain ⟨h0, h1, h2, h3⟩ := natCard_sheafH_constantZMod_geometricFiber f _ hℓ
  rcases lt_or_ge i 0 with hi | hi
  · have := subsingleton_torsionCompactCohomology_constant_of_neg f Λ hi
    have : Finite (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) i) :=
      Finite.of_subsingleton
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rcases lt_or_ge 2 q with hq | hq
    · exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ q
        (h3 q hq)).1
    · interval_cases q
      · exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 0
          h0).1
      · exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 1
          h1).1
      · exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 2
          h2).1

/-- `dim_Λ H^0_c(Y_k̄, Λ) = 1`. -/
theorem finrank_torsionCompactCohomology_constant_zero :
    Module.finrank Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) 0) = 1 := by
  have hℓ := natCast_ne_zero_algebraicClosure (CharP.prime_ringChar Λ) hΛ
  exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 0
    (natCard_sheafH_constantZMod_geometricFiber f _ hℓ).1).2

/-- `dim_Λ H^1_c(Y_k̄, Λ) = 2g`. -/
theorem finrank_torsionCompactCohomology_constant_one :
    Module.finrank Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) 1) =
      2 * f.genus := by
  have hℓ := natCast_ne_zero_algebraicClosure (CharP.prime_ringChar Λ) hΛ
  exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 1
    (natCard_sheafH_constantZMod_geometricFiber f _ hℓ).2.1).2

/-- `dim_Λ H^2_c(Y_k̄, Λ) = 1`. -/
theorem finrank_torsionCompactCohomology_constant_two :
    Module.finrank Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) 2) = 1 := by
  have hℓ := natCast_ne_zero_algebraicClosure (CharP.prime_ringChar Λ) hΛ
  exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ 2
    (natCard_sheafH_constantZMod_geometricFiber f _ hℓ).2.2.1).2

/-- `H^i_c(Y_k̄, Λ) = 0` for `i ∉ {0, 1, 2}`. -/
theorem finrank_torsionCompactCohomology_constant_eq_zero {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1)
    (h2 : i ≠ 2) :
    Module.finrank Λ (torsionCompactCohomology Λ f (constantTorsionSheaf Λ Y) i) = 0 := by
  have hℓ := natCast_ne_zero_algebraicClosure (CharP.prime_ringChar Λ) hΛ
  rcases lt_or_ge i 0 with hi | hi
  · have := subsingleton_torsionCompactCohomology_constant_of_neg f Λ hi
    exact Module.finrank_zero_of_subsingleton
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (finiteDimensional_finrank_torsionCompactCohomology_constant_of_natCard f Λ q
      ((natCard_sheafH_constantZMod_geometricFiber f _ hℓ).2.2.2 q (by omega))).2

end Dimension

end TorsionCurve

end Langlands.Henniart.Laumon
