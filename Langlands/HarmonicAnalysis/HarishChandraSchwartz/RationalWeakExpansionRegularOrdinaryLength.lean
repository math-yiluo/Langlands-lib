import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularDecompositionSteps
import Langlands.Representation.Smooth.Contragredient.FiniteLengthProof
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The opposite length bound of the weak Jacquet modules from the ordinary one

For stable pairing data, the unitary weight part of the opposite normalized Jacquet module of the
smooth dual is no longer than the unitary weight part of the ordinary normalized Jacquet module:
the stable pairing identifies the first module with the smooth dual of the second, functionals in
the unitary weight part of a smooth dual vanish on the nonunitary weight part, and the smooth dual
of an admissible representation is no longer than the representation.

`WeakJacquetRegularOrdinaryLengthStatement` is the ordinary half of
`WeakJacquetRegularLengthStatement` (Waldspurger V.1.1, proof), and
`weakJacquetRegularLength_of_ordinary` derives the full statement from it. -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.HarishChandraSchwartz

universe uG uV uA uM uX

section ContragredientLength

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable abbrev restrictedComplexModule (M : Type uV)
    [AddCommGroup M] [Module ℂ[G] M] :
    @Module ℂ (RestrictScalars ℂ ℂ[G] M) _ AddCommGroup.toAddCommMonoid :=
  RestrictScalars.module ℂ ℂ[G] M

attribute [local instance] restrictedComplexModule

set_option backward.isDefEq.respectTransparency false in
private def moduleIntertwiner
    {M N : Type uV} [AddCommGroup M] [Module ℂ[G] M]
    [AddCommGroup N] [Module ℂ[G] N] (f : M →ₗ[ℂ[G]] N) :
    (Representation.ofModule (k := ℂ) (G := G) M).IntertwiningMap
      (Representation.ofModule (k := ℂ) (G := G) N) where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := f.map_smul (algebraMap ℂ ℂ[G] c) x
  isIntertwining' g := by ext; apply f.map_smul

set_option backward.isDefEq.respectTransparency false in
/-- For a finite-length module over the group algebra whose representation is admissible, the
smooth dual has the same length. -/
private theorem module_contragredient_length
    (hcof : CompactOpenCofinal G)
    {M : Type uV} [AddCommGroup M] [Module ℂ[G] M]
    (hM : IsFiniteLength ℂ[G] M) :
    IsAdmissible (Representation.ofModule (k := ℂ) (G := G) M) →
      Module.length ℂ[G]
        (smoothContragredient (Representation.ofModule (k := ℂ) (G := G) M)).asModule =
        Module.length ℂ[G] M := by
  induction hM with
  | @of_subsingleton M _ _ _ =>
      intro _
      have : Subsingleton (RestrictScalars ℂ ℂ[G] M) :=
        (RestrictScalars.addEquiv ℂ ℂ[G] M).injective.subsingleton
      have : Subsingleton (SmoothDual (Representation.ofModule (k := ℂ) (G := G) M)) := by
        constructor
        intro f g
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        rw [Subsingleton.elim v 0, map_zero, map_zero]
      have : Subsingleton
          (smoothContragredient (Representation.ofModule (k := ℂ) (G := G) M)).asModule :=
        (smoothContragredient
          (Representation.ofModule (k := ℂ) (G := G) M)).asModuleEquiv.injective.subsingleton
      rw [Module.length_eq_zero_iff.mpr inferInstance, Module.length_eq_zero_iff.mpr inferInstance]
  | @of_simple_quotient M _ _ N _ _ ih =>
      intro hA
      let i := moduleIntertwiner N.subtype
      let q := moduleIntertwiner N.mkQ
      have hi : Function.Injective i := N.injective_subtype
      have hq : Function.Surjective q := N.mkQ_surjective
      have hexact : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
        ext v
        constructor
        · rintro ⟨w, rfl⟩
          let x : N := RestrictScalars.addEquiv ℂ ℂ[G] N w
          change N.mkQ (x : M) = 0
          exact (Submodule.Quotient.mk_eq_zero N).mpr x.property
        · intro hv
          let x : M := RestrictScalars.addEquiv ℂ ℂ[G] M v
          have hx : x ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hv
          exact ⟨(RestrictScalars.addEquiv ℂ ℂ[G] N).symm ⟨x, hx⟩, rfl⟩
      obtain ⟨hNadm, hQadm⟩ :=
        (isAdmissible_iff_of_shortExact hcof i q hi hq hexact hA.1).mp hA
      have hNlen := ih hNadm
      have hQirr :
          (SmoothRep.of (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))
            hQadm.1).IsIrreducible :=
        (Representation.isSimpleModule_iff_irreducible_ofModule (M ⧸ N)).mp inferInstance
      have hQdualirr :=
        (SmoothRep.isIrreducible_contragredient_iff hcof
          (SmoothRep.of (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))
            hQadm.1) hQadm).mpr hQirr
      have hQlen : Module.length ℂ[G]
          (smoothContragredient
            (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))).asModule = 1 := by
        have hsimple : IsSimpleModule ℂ[G]
            (smoothContragredient
              (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))).asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule _).mp hQdualirr
        exact Module.length_eq_one_iff.mpr hsimple
      let di := contragredientMap q
      let dq := contragredientMap i
      have hdi : Function.Injective di :=
        contragredientMap_injective_of_surjective q hq
      have hdq : Function.Surjective dq :=
        contragredientMap_surjective_of_injective_of_compact_cofinal
          hcof hNadm.1 hA.1 i hi
      have hdexact : Function.Exact di dq :=
        contragredientMap_exact_of_surjective i q
          (LinearMap.exact_iff.mpr hexact.symm) hq
      let fi :
          (smoothContragredient
            (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))).asModule →ₗ[ℂ[G]]
          (smoothContragredient
            (Representation.ofModule (k := ℂ) (G := G) M)).asModule :=
        Representation.IntertwiningMap.equivLinearMapAsModule _ _ di
      let fq :
          (smoothContragredient
            (Representation.ofModule (k := ℂ) (G := G) M)).asModule →ₗ[ℂ[G]]
          (smoothContragredient
            (Representation.ofModule (k := ℂ) (G := G) N)).asModule :=
        Representation.IntertwiningMap.equivLinearMapAsModule _ _ dq
      have hfi : Function.Injective fi := by
        intro v w hvw
        exact hdi hvw
      have hfq : Function.Surjective fq := by
        intro v
        exact hdq v
      have hfexact : Function.Exact fi fq := by
        intro v
        exact hdexact v
      have hlength := Module.length_eq_add_of_exact
        (R := ℂ[G])
        (N := (smoothContragredient
          (Representation.ofModule (k := ℂ) (G := G) (M ⧸ N))).asModule)
        (M := (smoothContragredient
          (Representation.ofModule (k := ℂ) (G := G) M)).asModule)
        (P := (smoothContragredient
          (Representation.ofModule (k := ℂ) (G := G) N)).asModule)
        fi fq hfi hfq hfexact
      have hMlen := Module.length_eq_add_of_exact (R := ℂ[G]) N.subtype N.mkQ
        N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      have hQ1 : Module.length ℂ[G] (M ⧸ N) = 1 :=
        Module.length_eq_one_iff.mpr inferInstance
      rw [hlength, hQlen, hNlen, hMlen, hQ1, add_comm]

set_option backward.isDefEq.respectTransparency false in
private def toModuleRepresentation
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ρ.IntertwiningMap (Representation.ofModule (k := ℂ) (G := G) ρ.asModule) where
  toFun v := (RestrictScalars.addEquiv ℂ ℂ[G] ρ.asModule).symm (ρ.asModuleEquiv.symm v)
  map_add' v w := rfl
  map_smul' c v := by
    simp only [Representation.asModuleEquiv_symm_map_smul]
    rfl
  isIntertwining' g := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Representation.ofModule_asModule_act]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The smooth dual of an admissible representation is no longer.** For a group in which every
open subgroup contains a compact open one, the length of the smooth contragredient of an
admissible complex representation, as a module over the group algebra, is at most the length of
the representation. For finite length the two lengths are equal. -/
theorem length_smoothContragredient_le (hcof : CompactOpenCofinal G)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) :
    Module.length ℂ[G] (smoothContragredient ρ).asModule ≤ Module.length ℂ[G] ρ.asModule := by
  by_cases hfin : IsFiniteLength ℂ[G] ρ.asModule
  · let f := toModuleRepresentation ρ
    have hf : Function.Bijective f :=
      (RestrictScalars.addEquiv ℂ ℂ[G] ρ.asModule).symm.bijective.comp
        ρ.asModuleEquiv.symm.bijective
    let e := f.ofBijective hf
    have hMadm := isAdmissible_of_injective e.symm.toIntertwiningMap e.symm.injective hρ
    have hlen := module_contragredient_length hcof hfin hMadm
    let c := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (contragredientMap f)
    have hcsurj : Function.Surjective c := by
      intro v
      exact contragredientMap_surjective_of_injective_of_compact_cofinal
        hcof hρ.1 hMadm.1 f hf.1 v
    exact (Module.length_le_of_surjective c hcsurj).trans hlen.le
  · rw [← Module.length_ne_top_iff, ne_eq, not_not] at hfin
    rw [hfin]
    exact le_top

end ContragredientLength

/-- The additive group of the smooth dual, as a submodule of the algebraic dual. Instance
search does not find it below a subrepresentation of the smooth contragredient. -/
private abbrev smoothDualAddCommGroup {H : Type uM} [Group H] [TopologicalSpace H]
    {W : Type uX} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W) :
    AddCommGroup (SmoothDual σ) :=
  Submodule.addCommGroup _

attribute [local instance] smoothDualAddCommGroup

section Orthogonality

variable {M : Type uM} [Group M] [TopologicalSpace M] [NonarchimedeanGroup M]
  [WeaklyLocallyCompactSpace M] {A : Type uA} [CommGroup A]
  (j : A →* M) (hj : ∀ a, j a ∈ Subgroup.center M)
  {V : Type uX} [AddCommGroup V] [Module ℂ V]

omit [WeaklyLocallyCompactSpace M] in
/-- The contragredient action of `g` followed by a polynomial in `g - a` is the dual of the same
polynomial in `g⁻¹ - a`. -/
private theorem smoothContragredient_sub_pow_apply (σ : Representation ℂ M V) (g : M) (a : ℂ)
    (n : ℕ) (ℓ : SmoothDual σ) (w : V) :
    (((smoothContragredient σ g - a • 1) ^ n) ℓ).val w =
      ℓ.val (((σ g⁻¹ - a • 1) ^ n) w) := by
  have step : ∀ (μ : SmoothDual σ) (x : V),
      ((smoothContragredient σ g - a • 1) μ).val x = μ.val ((σ g⁻¹ - a • 1) x) := by
    intro μ x
    change μ.val (σ g⁻¹ x) - a • μ.val x = _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
  induction n generalizing ℓ w with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, step, ← Module.End.mul_apply, ← pow_succ']

/-- **Orthogonality of generalized weight spaces.** A smooth functional in the generalized weight
space of `ψ` of the smooth dual vanishes on the generalized weight space of `χ` of a smooth
representation as soon as `ψ(t) χ(t) ≠ 1` for some `t`. -/
theorem smoothDual_apply_eq_zero_of_generalizedWeightSpace (σ : Representation ℂ M V)
    (hσ : IsSmooth σ) {ψ χ : A →* ℂˣ} {t : A} (ht : (ψ t : ℂ) * (χ t : ℂ) ≠ 1)
    {ℓ : SmoothDual σ} (hℓ : ℓ ∈ generalizedWeightSpace (smoothContragredient σ) j ψ hj)
    {v : V} (hv : v ∈ generalizedWeightSpace σ j χ hj) : ℓ.val v = 0 := by
  obtain ⟨d₁, h₁⟩ := (mem_generalizedWeightSpace_of_isSmooth j ψ hj
    (isSmooth_smoothContragredient σ) ℓ).mp hℓ
  obtain ⟨d₂, h₂⟩ := (mem_generalizedWeightSpace_of_isSmooth j χ hj hσ v).mp hv
  have hac : (ψ t : ℂ) ≠ (χ t⁻¹ : ℂ) := by
    intro h
    apply ht
    rw [h, map_inv χ t, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _)]
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (ψ t : ℂ)) ^ d₁)
      ((Polynomial.X - Polynomial.C (χ t⁻¹ : ℂ)) ^ d₂) :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hac).isUnit).pow
  obtain ⟨u, w, huw⟩ := hcop
  have hp : Polynomial.aeval (σ (j t⁻¹)) ((Polynomial.X - Polynomial.C (ψ t : ℂ)) ^ d₁) =
      (σ (j t⁻¹) - (ψ t : ℂ) • 1) ^ d₁ := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have hq : Polynomial.aeval (σ (j t⁻¹)) ((Polynomial.X - Polynomial.C (χ t⁻¹ : ℂ)) ^ d₂) =
      (σ (j t⁻¹) - (χ t⁻¹ : ℂ) • 1) ^ d₂ := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have hqv : ((σ (j t⁻¹) - (χ t⁻¹ : ℂ) • 1) ^ d₂) v = 0 := h₂ t⁻¹
  have hℓ0 : ∀ x : V, ℓ.val (((σ (j t⁻¹) - (ψ t : ℂ) • 1) ^ d₁) x) = 0 := by
    intro x
    have h := smoothContragredient_sub_pow_apply σ (j t) (ψ t : ℂ) d₁ ℓ x
    rw [h₁ t, ← map_inv j t] at h
    exact h.symm
  have hv' : v = Polynomial.aeval (σ (j t⁻¹))
        ((Polynomial.X - Polynomial.C (ψ t : ℂ)) ^ d₁ * u) v +
      Polynomial.aeval (σ (j t⁻¹)) (w * (Polynomial.X - Polynomial.C (χ t⁻¹ : ℂ)) ^ d₂) v := by
    rw [← LinearMap.add_apply, ← map_add, mul_comm _ u, huw, map_one, Module.End.one_apply]
  rw [hv', map_add, map_mul, Module.End.mul_apply, hp, hℓ0, map_mul, Module.End.mul_apply, hq,
    hqv, map_zero, map_zero, add_zero]

/-- A smooth functional in the unitary weight part of the smooth dual vanishes on the nonunitary
weight part. -/
theorem smoothDual_apply_eq_zero_of_unitary_nonunitary (σ : Representation ℂ M V)
    (hσ : IsSmooth σ) {ℓ : SmoothDual σ}
    (hℓ : ℓ ∈ unitaryWeightPart j hj (smoothContragredient σ))
    {v : V} (hv : v ∈ nonunitaryWeightPart j hj σ) : ℓ.val v = 0 := by
  have key : ∀ ψ : A →* ℂˣ, (∀ a, ‖(ψ a : ℂ)‖ = 1) →
      ∀ μ ∈ generalizedWeightSpace (smoothContragredient σ) j ψ hj, μ.val v = 0 := by
    intro ψ hψ μ hμ
    have hle : (nonunitaryWeightPart j hj σ).toSubmodule ≤ LinearMap.ker μ.val := by
      refine (selectedWeightPart_toSubmodule σ j hj _).le.trans ?_
      refine iSup₂_le fun χ hχ x hx => ?_
      have hex : ∃ t, (ψ t : ℂ) * (χ t : ℂ) ≠ 1 := by
        by_contra hcon
        push Not at hcon
        apply hχ
        intro a
        have h1 := hcon a
        have h2 : (χ a : ℂ) = (ψ a : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, norm_inv, hψ a, inv_one]
      obtain ⟨t, ht⟩ := hex
      exact smoothDual_apply_eq_zero_of_generalizedWeightSpace j hj σ hσ ht hμ hx
    exact hle hv
  let ev : SmoothDual σ →ₗ[ℂ] ℂ := (smoothDualPairing σ).flip v
  have hle : (unitaryWeightPart j hj (smoothContragredient σ)).toSubmodule ≤ LinearMap.ker ev := by
    refine (selectedWeightPart_toSubmodule (smoothContragredient σ) j hj _).le.trans ?_
    exact iSup₂_le fun ψ hψ μ hμ => key ψ hψ μ hμ
  exact hle hℓ

/-- The inclusion of a subrepresentation. -/
private def subrepresentationInclusion (σ : Representation ℂ M V) (S : Subrepresentation σ) :
    S.toRepresentation.IntertwiningMap σ :=
  { toLinearMap := S.toSubmodule.subtype
    isIntertwining' := fun _ => rfl }

/-- The restriction of smooth functionals in the unitary weight part of the smooth dual to the
unitary weight part. -/
def unitaryDualRestriction (σ : Representation ℂ M V) :
    (unitaryWeightPart j hj (smoothContragredient σ)).toRepresentation.IntertwiningMap
      (smoothContragredient (unitaryWeightPart j hj σ).toRepresentation) :=
  (contragredientMap (subrepresentationInclusion σ (unitaryWeightPart j hj σ))).comp
    (subrepresentationInclusion (smoothContragredient σ)
      (unitaryWeightPart j hj (smoothContragredient σ)))

/-- For an admissible representation the restriction of the unitary weight part of the smooth
dual to the unitary weight part is injective. -/
theorem unitaryDualRestriction_injective (σ : Representation ℂ M V) (hσ : IsAdmissible σ) :
    Function.Injective (unitaryDualRestriction j hj σ) := by
  change Function.Injective (unitaryDualRestriction j hj σ).toLinearMap
  rw [injective_iff_map_eq_zero]
  intro ℓ hℓ
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hsup := (isCompl_unitaryWeightPart j hj σ hσ).codisjoint
  rw [codisjoint_iff] at hsup
  have hv : v ∈ (unitaryWeightPart j hj σ).toSubmodule ⊔
      (nonunitaryWeightPart j hj σ).toSubmodule := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  have h1 : (ℓ : SmoothDual σ).val y = 0 := by
    have h := congrArg (fun μ : SmoothDual (unitaryWeightPart j hj σ).toRepresentation =>
      μ.val ⟨y, hy⟩) hℓ
    exact h
  have h2 : (ℓ : SmoothDual σ).val z = 0 :=
    smoothDual_apply_eq_zero_of_unitary_nonunitary j hj σ hσ.1 ℓ.property hz
  rw [map_add, h1, h2, add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The unitary weight part of the smooth dual is no longer than the unitary weight part.** -/
theorem length_unitaryWeightPart_smoothContragredient_le (σ : Representation ℂ M V)
    (hσ : IsAdmissible σ) :
    Module.length (_root_.MonoidAlgebra ℂ M)
        (unitaryWeightPart j hj (smoothContragredient σ)).toRepresentation.asModule ≤
      Module.length (_root_.MonoidAlgebra ℂ M) (unitaryWeightPart j hj σ).toRepresentation.asModule := by
  have hUadm : IsAdmissible (unitaryWeightPart j hj σ).toRepresentation :=
    isAdmissible_of_injective (subrepresentationInclusion σ (unitaryWeightPart j hj σ))
      (Submodule.injective_subtype _) hσ
  let r := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (unitaryDualRestriction j hj σ)
  have hr : Function.Injective r := by
    intro v w hvw
    exact unitaryDualRestriction_injective j hj σ hσ hvw
  exact (Module.length_le_of_injective r hr).trans
    (length_smoothContragredient_le (compactOpenCofinal_of_nonarchimedean (M := M)) _ hUadm)

set_option backward.isDefEq.respectTransparency false in
/-- Lengths of unitary weight parts do not increase along an injective intertwiner. -/
theorem length_unitaryWeightPart_le_of_injective {W : Type uV} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ M V} {τ : Representation ℂ M W} (f : σ.IntertwiningMap τ)
    (hf : Function.Injective f) :
    Module.length (_root_.MonoidAlgebra ℂ M) (unitaryWeightPart j hj σ).toRepresentation.asModule ≤
      Module.length (_root_.MonoidAlgebra ℂ M) (unitaryWeightPart j hj τ).toRepresentation.asModule := by
  let g := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (selectedWeightMap j hj (fun χ => ∀ a, ‖(χ a : ℂ)‖ = 1) f)
  have hg : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hvw
  exact Module.length_le_of_injective g hg

end Orthogonality

section StablePairing

open Langlands.Jacquet

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : StablePairingData G) [NonarchimedeanGroup D.M] [WeaklyLocallyCompactSpace D.M]
  {A : Type uA} [CommGroup A] (j : A →* D.M) (hj : ∀ a, j a ∈ Subgroup.center D.M)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- **The opposite unitary weight part is no longer than the ordinary one.** For stable pairing
data admitting a smooth representation `ρ`, a modulus `δ` of open kernel and admissibility of
the ordinary normalized Jacquet module, the unitary weight part of the opposite normalized
Jacquet module of the smooth dual has length at most that of the unitary weight part of the
ordinary normalized Jacquet module. The stable pairing identifies the opposite module with the
smooth dual of the ordinary one. -/
theorem length_unitaryWeightPart_opposite_le (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hA : D.Admits ρ hρ) (δ : D.M →* NNRealˣ) (hδ : IsOpen (δ.ker : Set D.M))
    (hadm : IsAdmissible (normalizedActionOfModulus ρ D.Nbar D.M D.hMNbar δ)) :
    Module.length (_root_.MonoidAlgebra ℂ D.M)
        (unitaryWeightPart j hj (D.oppositeNormalizedAction ρ δ)).toRepresentation.asModule ≤
      Module.length (_root_.MonoidAlgebra ℂ D.M)
        (unitaryWeightPart j hj
          (normalizedActionOfModulus ρ D.Nbar D.M D.hMNbar δ)).toRepresentation.asModule := by
  obtain ⟨b, hb⟩ := D.exists_isStablePairing hA
  obtain ⟨E, -⟩ := hb.exists_equiv hA (ContinuousMulEquiv.refl _)
    (fun m => (((inverseHalfCharacter δ)⁻¹ m : ℂˣ) : ℂ)) (inverseHalfCharacter δ)
    (fun m => by
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _)])
    (isOpen_ker_inverseHalfCharacter δ hδ) (D.oppositeNormalizedAction ρ δ)
    (LinearEquiv.refl ℂ _)
    (fun m x => by
      obtain ⟨ℓ, rfl⟩ := Jacquet.mk_surjective _ _ x
      rfl)
    (normalizedActionOfModulus ρ D.Nbar D.M D.hMNbar δ) (fun m y => by
      obtain ⟨v, rfl⟩ := Jacquet.mk_surjective _ _ y
      rfl)
  exact (length_unitaryWeightPart_le_of_injective j hj E.toIntertwiningMap E.injective).trans
    (length_unitaryWeightPart_smoothContragredient_le j hj _ hadm)

end StablePairing

end Langlands.HarishChandraSchwartz

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily Langlands.Jacquet
open Langlands.Aubert.FiniteProduct (representation)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)

set_option hygiene false in
local notation "decomp" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "closedU" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ =>
  (normalizedInductionFunctor decomp closedU).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "Indices" => WeylIndex i ν (rootSet i ν I) (rootSet i ν I')
set_option hygiene false in
local notation "Jord" => normalizedActionOfModulus (induced χ).representation D.Nbar D.M D.hMNbar
  (standardRadicalModulus i ν (rootSet i ν I'))
set_option hygiene false in
local notation "Jopp" => D.oppositeNormalizedAction (induced χ).representation
  (standardRadicalModulus i ν (rootSet i ν I'))

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- **The length of the unitary weight part of the ordinary Jacquet module at a regular point**
(Waldspurger V.1.1, proof, with Lemmas III.3.2 and III.3.3). For `π` square integrable modulo
the split centre, a regular unitary twist `χ`, an adapted compact-open normal basis and
admissibility of the induced representation, the unitary weight part of the ordinary normalized
Jacquet module of the induced representation, for `standardCasselmanPairingData`, has length at
most the number of Weyl indices as a module over the group algebra of `M'(F)`. -/
def WeakJacquetRegularOrdinaryLengthStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  ∀ χ ∈ regularUnitaryTwists i ν I π.obj,
  ∀ {K₀ : Subgroup (rationalPoints G)} {B : Set (Subgroup (rationalPoints G))}
    (hB : CompactOpenNormalBasis K₀ B)
    (hmem : ∀ L ∈ B, StandardParabolicBasisMember i ν (rootSet i ν I') qA L)
    (_ : (induced χ).IsAdmissible),
    let D := standardCasselmanPairingData hG hi hν hζ' hB hA hmem
    letI : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
    let j : rationalPoints A.toGrp →* D.M := standardComponentHom hA
    have hj (a : rationalPoints A.toGrp) : j a ∈ Subgroup.center D.M :=
      Subgroup.mem_center_iff.mpr fun m => (standardComponentHom_commute hA a m).symm
    Module.length (MonoidAlgebra ℂ D.M) (unitaryWeightPart j hj Jord).toRepresentation.asModule ≤
      Nat.card Indices

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
set_option maxHeartbeats 3000000 in
/-- The length bound for the opposite Jacquet module of the smooth dual follows from the bound
for the ordinary Jacquet module: the stable pairing identifies the opposite module with the
smooth dual of the ordinary one, whose unitary weight part is no longer than the unitary weight
part of the ordinary module. -/
theorem weakJacquetRegularLength_of_ordinary [BorelSpace (𝐌 ⧸ CM)]
    (h : WeakJacquetRegularOrdinaryLengthStatement hG hi hν I I' hζ' sc hs π mu hA) :
    WeakJacquetRegularLengthStatement hG hi hν I I' hζ' sc hs π mu hA := by
  intro hsq χ hχ K₀ B hB hmem hρ D j hj
  let : WeaklyLocallyCompactSpace D.M := standardLeviPoints_weaklyLocallyCompact I'
  have hord := h hsq χ hχ hB hmem hρ
  have hadm := standardCasselmanPairingData_normalizedActions_isAdmissible hG hi hν hζ' hB hA
    hmem (induced χ) hρ
  have hopp := length_unitaryWeightPart_opposite_le D j hj (induced χ).representation
    (induced χ).isSmooth (standardCasselmanPairingData_admits hG hi hν hζ' hB hA hmem _ hρ)
    (standardRadicalModulus i ν (rootSet i ν I')) isOpen_ker_standardRadicalModulus hadm.1
  exact ⟨hord, hopp.trans hord⟩

end Langlands.HarishChandraSchwartz.WeakExpansion
