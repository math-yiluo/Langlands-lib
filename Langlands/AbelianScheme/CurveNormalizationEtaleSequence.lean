import Langlands.AbelianScheme.CurveComponentCohomology
import Langlands.AbelianScheme.CurveNormalizationBranchResidues
import Langlands.AbelianScheme.EtaleFiniteClosedSupportSections
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import WeilConjectures.AlgebraicGeometry.Curve.NormalizationConstantSheaf
import WeilConjectures.AlgebraicGeometry.Sites.ConstantModuleSheafForget
import WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import WeilConjectures.SixFunctors.Etale.Gabber
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Forget

/-! # The constant cyclic normalization sequence of a curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry.Etale BigOperators

noncomputable section

namespace Langlands.AbelianScheme

private abbrev coeff (n : ℕ) := ULift.{u + 1} (ZMod n)

private abbrev coeffModule (n : ℕ) : ModuleCat.{u + 1} (coeff n) :=
  ModuleCat.of _ (coeff n)

private abbrev forgetEtaleModules (X : Scheme.{u}) (n : ℕ) :=
  sheafCompose X.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} (coeff n)) AddCommGrpCat.{u + 1})

private def normalizationEtaleSequence {X Y : Scheme.{u}} (ν : Y ⟶ X) (n : ℕ) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  let α := Etale.constantSheafToLowerStar ν (coeffModule n)
  (ShortComplex.mk α (cokernel.π α) (cokernel.condition α)).map (forgetEtaleModules X n)

/-- The cokernel in the normalization sequence of cyclic constant sheaves, written
as an abelian étale sheaf. -/
abbrev normalizationEtaleQuotient {X Y : Scheme.{u}} (ν : Y ⟶ X) (n : ℕ) :=
  (normalizationEtaleSequence ν n).X₃

private theorem normalizationEtaleSequence_shortExact {X Y : Scheme.{u}} (ν : Y ⟶ X)
    [Surjective ν] (n : ℕ) : (normalizationEtaleSequence ν n).ShortExact := by
  let α := Etale.constantSheafToLowerStar ν (coeffModule n)
  haveI : Mono α := Etale.mono_constantSheafToLowerStar ν _ ν.surjective
  exact Etale.shortExact_map_forget₂ (coeff n)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel α) inferInstance inferInstance)

/-- Over an open where the normalization is an isomorphism, the cokernel of the
constant-sheaf comparison vanishes. -/
theorem isZero_upperStar_normalizationEtaleQuotient {X Y : Scheme.{u}} (ν : Y ⟶ X) [IsFinite ν]
    (V : X.Opens) [IsIso (ν ∣_ V)] (n : ℕ) :
    IsZero ((Etale.upperStar AddCommGrpCat.{u + 1} V.ι).obj (normalizationEtaleQuotient ν n)) := by
  let j := ν ∣_ V
  haveI : IsIso j := ‹IsIso (ν ∣_ V)›
  let M := coeffModule n
  let α := Etale.constantSheafToLowerStar ν M
  let α' := Etale.constantSheafToLowerStar j M
  letI : (Etale.upperStar (ModuleCat.{u + 1} (coeff n)) j).IsEquivalence :=
    Etale.isEquivalence_upperStar _ j
  haveI : IsIso α' := by
    change IsIso (Etale.constantSheafToLowerStar j M)
    rw [Etale.constantSheafToLowerStar_eq]
    infer_instance
  obtain ⟨-, -, e, -⟩ := Etale.exists_upperStar_constantSheafToLowerStar_iso
    (isPullback_morphismRestrict ν V).flip M
  let e' := asIso (Etale.upperStarForget₂Comparison (coeff n) V.ι (cokernel α))
  exact ((forgetEtaleModules V.toScheme n).map_isZero ((isZero_cokernel_of_epi α').of_iso e)).of_iso e'

private theorem card_quotient_diagonal {K : Type*} [Field K] {ι : Type*} [Fintype ι] :
    Nat.card ((ι → K) ⧸ LinearMap.range (LinearMap.pi fun _ : ι ↦ (LinearMap.id : K →ₗ[K] K))) =
      Nat.card K ^ (Fintype.card ι - 1) := by
  classical
  by_cases h : Nonempty ι
  · let i₀ := h.some
    let S := LinearMap.range (LinearMap.pi fun _ : ι ↦ (LinearMap.id : K →ₗ[K] K))
    let d := branchResidueDifferences (k := K) i₀
    have hk : S ≤ LinearMap.ker d := by
      rintro _ ⟨a, rfl⟩
      exact (branchResidueDifferences_eq_zero_iff i₀ _).mpr (fun _ _ ↦ rfl)
    let q := S.liftQ d hk
    have hq : Function.Bijective q := by
      constructor
      · apply (injective_iff_map_eq_zero _).mpr
        intro z hz
        obtain ⟨f, rfl⟩ := S.mkQ_surjective z
        apply (Submodule.Quotient.mk_eq_zero S).mpr
        refine ⟨f i₀, funext fun i ↦ ?_⟩
        exact (branchResidueDifferences_eq_zero_iff i₀ _).mp hz i₀ i
      · exact fun f ↦ by
          obtain ⟨g, hg⟩ := surjective_branchResidueDifferences i₀ f
          exact ⟨S.mkQ g, hg⟩
    letI : Unique {i : ι // i = i₀} := ⟨⟨i₀, rfl⟩, fun i ↦ Subtype.ext i.property⟩
    rw [Nat.card_congr (Equiv.ofBijective q hq), Nat.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_subtype_compl (· = i₀),
      Fintype.card_unique (α := {i : ι // i = i₀})]
  · haveI : IsEmpty ι := not_nonempty_iff.mp h
    haveI : Subsingleton (ι → K) := ⟨fun f g ↦ funext (fun i ↦ isEmptyElim i)⟩
    rw [Fintype.card_of_isEmpty, Nat.zero_sub, pow_zero]
    exact Nat.card_of_subsingleton 0

/-- The order of the normalization cokernel's geometric stalk counts one factor of the
coefficient order for every branch beyond the first. -/
theorem card_sheafFiber_normalizationEtaleQuotient {X Y : Scheme.{u}} (ν : Y ⟶ X)
    [IsFinite ν] (n : ℕ) [Fact n.Prime] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ X) :
    Nat.card (((Scheme.pointSmallEtale y).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (normalizationEtaleQuotient ν n)) = n ^ (Nat.card (ν.GeometricFiber y) - 1) := by
  let M := coeffModule n
  let α := Etale.constantSheafToLowerStar ν M
  let P := Scheme.pointSmallEtale y
  let E := forget₂ (ModuleCat.{u + 1} (coeff n)) AddCommGrpCat.{u + 1}
  haveI : PreservesColimitsOfSize.{u, u} E :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, u + 1, u, u} (coeff n)
  let e := (P.sheafFiberCompIso E).app (cokernel α)
  obtain ⟨e'⟩ := Etale.nonempty_sheafFiber_cokernel_constantSheafToLowerStar_iso ν M y
  letI : Fintype (ν.GeometricFiber y) := Fintype.ofFinite _
  refine (Nat.card_congr (e ≪≫ E.mapIso e').addCommGroupIsoToAddEquiv.toEquiv).trans ?_
  change Nat.card ((ν.GeometricFiber y → coeff n) ⧸
    LinearMap.range (LinearMap.pi fun _ ↦ (LinearMap.id : coeff n →ₗ[coeff n] coeff n))) = _
  rw [card_quotient_diagonal, Nat.card_ulift, Nat.card_zmod, Nat.card_eq_fintype_card]

private theorem natCard_range_mul_ker {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G :=
  (Nat.mul_comm _ _).trans (AddSubgroup.card_ker_mul_card_range f)

private theorem natCard_five_term {G₁ G₂ G₃ G₄ G₅ : Type*}
    [AddGroup G₁] [AddGroup G₂] [AddGroup G₃] [AddGroup G₄] [AddGroup G₅]
    (f : G₁ →+ G₂) (g : G₂ →+ G₃) (h : G₃ →+ G₄) (j : G₄ →+ G₅)
    (hf : Function.Injective f) (hfg : g.ker = f.range) (hgh : h.ker = g.range)
    (hhj : j.ker = h.range) (hj : Function.Surjective j) :
    Nat.card G₂ * Nat.card G₄ = Nat.card G₁ * Nat.card G₃ * Nat.card G₅ := by
  have hf' : Nat.card f.range = Nat.card G₁ :=
    Nat.card_congr (Equiv.ofInjective f hf).symm
  have hj' : Nat.card j.range = Nat.card G₅ :=
    Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun z ↦ by
      obtain ⟨x, rfl⟩ := hj z
      exact ⟨⟨j x, x, rfl⟩, rfl⟩⟩)
  have hg' := natCard_range_mul_ker g
  have hh' := natCard_range_mul_ker h
  have hk' := natCard_range_mul_ker j
  rw [hfg, hf'] at hg'
  rw [hgh] at hh'
  rw [hhj, hj'] at hk'
  rw [← hg', ← hh', ← hk']
  ac_rfl

private theorem card_five_term_etale {X : Scheme.{u}}
    (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) (hS : S.ShortExact)
    [Subsingleton (Sheaf.H S.X₃ 1)] :
    Nat.card (Sheaf.H S.X₂ 0) * Nat.card (Sheaf.H S.X₁ 1) =
      Nat.card (Sheaf.H S.X₁ 0) * Nat.card (Sheaf.H S.X₃ 0) * Nat.card (Sheaf.H S.X₂ 1) := by
  let f := Sheaf.H.map S.f 0
  let g := Sheaf.H.map S.g 0
  let h := Sheaf.H.δSucc hS 0
  let j := Sheaf.H.map S.f 1
  haveI := hS.mono_f
  have hf : Function.Injective f := Abelian.Ext.postcomp_mk₀_injective_of_mono _ S.f
  have hfg : g.ker = f.range := AddMonoidHom.exact_iff.mp (Sheaf.H.exact_map_map hS 0)
  have hgh : h.ker = g.range := AddMonoidHom.exact_iff.mp (Sheaf.H.exact_map_δSucc hS 0)
  have hhj : j.ker = h.range := AddMonoidHom.exact_iff.mp (Sheaf.H.exact_δSucc_map hS 0)
  have hj : Function.Surjective j := fun y ↦
    (Sheaf.H.exact_map_map hS 1 y).mp (Subsingleton.elim _ 0)
  exact natCard_five_term f g h j hf hfg hgh hhj hj

/-- The cardinality relation from the constant cyclic normalization sequence in degrees
zero and one, for a finite surjective morphism which is an isomorphism over a dense open. -/
theorem normalizationEtale_card_formula {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve p]
    (ν : Y ⟶ X) [IsFinite ν] [Surjective ν] (V : X.Opens) (hV : Dense (V : Set X))
    [IsIso (ν ∣_ V)] (n : ℕ) :
    Nat.card (Sheaf.H (Y.constantZMod n) 0) * Nat.card (Sheaf.H (X.constantZMod n) 1) =
      Nat.card (Sheaf.H (X.constantZMod n) 0) * Nat.card (Sheaf.H (normalizationEtaleQuotient ν n) 0) *
        Nat.card (Sheaf.H (Y.constantZMod n) 1) := by
  let S := normalizationEtaleSequence ν n
  obtain ⟨hfin, hcl, hsep⟩ := IsCurve.dense_open_finite_complement p V hV
  haveI : Subsingleton (Sheaf.H S.X₃ 1) :=
    Etale.subsingleton_H_of_isZero_upperStar V hfin hcl hsep _
      (isZero_upperStar_normalizationEtaleQuotient ν V n) 0
  have eX : S.X₁ ≅ X.constantZMod n := (Scheme.constantModuleSheafForgetIso X (coeff n)).app _
  have eY : (((Etale.lowerStar AddCommGrpCat.{u + 1} ν).obj (Y.constantZMod n))) ≅ S.X₂ :=
    (Etale.lowerStar AddCommGrpCat.{u + 1} ν).mapIso
      ((Scheme.constantModuleSheafForgetIso Y (coeff n)).app (coeffModule n)).symm
  have h₁ (q : ℕ) : Nat.card (Sheaf.H S.X₁ q) = Nat.card (Sheaf.H (X.constantZMod n) q) :=
    Nat.card_congr (((Sheaf.functorH _ q).mapIso eX).addCommGroupIsoToAddEquiv.toEquiv)
  have h₂ (q : ℕ) : Nat.card (Sheaf.H S.X₂ q) = Nat.card (Sheaf.H (Y.constantZMod n) q) :=
    (Nat.card_congr (((Sheaf.functorH _ q).mapIso eY.symm).addCommGroupIsoToAddEquiv.toEquiv)).trans
      (Nat.card_congr (Equiv.ofBijective _ (Etale.bijective_edgeMap_of_isFinite ν (Y.constantZMod n) q)))
  simpa only [h₁, h₂] using card_five_term_etale S (normalizationEtaleSequence_shortExact ν n)

/-- The order of the sections of the normalization cokernel is the coefficient order to
the sum of the numbers of branches minus one at the closed points of the complement. -/
theorem card_sheafH_zero_normalizationEtaleQuotient {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve p]
    (ν : Y ⟶ X) [IsFinite ν] (V : X.Opens) (hV : Dense (V : Set X))
    [IsIso (ν ∣_ V)] (n : ℕ) [Fact n.Prime] :
    let I := reducedClosedComplement V
    let Z := I.subscheme
    let i := I.subschemeι
    Nat.card (Sheaf.H (normalizationEtaleQuotient ν n) 0) =
      n ^ ∑ᶠ z : Z, (Nat.card (ν.GeometricFiber (Z.algClosurePoint z ≫ i)) - 1) := by
  let I := reducedClosedComplement V
  let Z := I.subscheme
  let i := I.subschemeι
  have hi : Set.range i.base = (V : Set X)ᶜ := V.range_closedComplement
  haveI : Finite Z := by
    haveI : Finite ↥((V : Set X)ᶜ) := (IsCurve.dense_open_finite_complement p V hV).1.to_subtype
    exact Finite.of_injective (fun z ↦ (⟨i z, hi ▸ ⟨z, rfl⟩⟩ : ↥((V : Set X)ᶜ)))
      (fun z w h ↦ i.isEmbedding.injective (congrArg Subtype.val h))
  letI : Fintype Z := Fintype.ofFinite _
  obtain ⟨e⟩ := nonempty_equiv_sheafH_zero_pi_complement p V hV _
    (isZero_upperStar_normalizationEtaleQuotient ν V n)
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_pi]
  change (∏ z : Z, Nat.card (((Scheme.pointSmallEtale (Z.algClosurePoint z ≫ i)).sheafFiber
    (A := AddCommGrpCat.{u + 1})).obj (normalizationEtaleQuotient ν n))) = n ^
    ∑ᶠ z : Z, (Nat.card (ν.GeometricFiber (Z.algClosurePoint z ≫ i)) - 1)
  rw [finsum_eq_sum_of_fintype, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun z _ ↦
    card_sheafFiber_normalizationEtaleQuotient ν n (Z.algClosurePoint z ≫ i)

end Langlands.AbelianScheme
