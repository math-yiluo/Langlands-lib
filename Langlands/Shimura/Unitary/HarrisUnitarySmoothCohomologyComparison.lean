import Langlands.Analysis.SmoothFormResolution
import Langlands.Shimura.Unitary.HarrisUnitaryBallCutoff
import Langlands.Shimura.Unitary.HarrisUnitaryFormDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryFormInverse
import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction

/-!
# Group cohomology of cocompact discrete subgroups of the norm-one Harris group

For a discrete cocompact subgroup `Δ` of the norm-one group `G` and a finite-dimensional
representation `ρ` of `G` with differential `ξ`, the group cohomology of `ρ|Δ` is the relative
Lie algebra cohomology `H^*(𝔤, K; C^∞(Δ\G) ⊗ W)` of the stabilizer pair, with the Lie algebra
acting on smooth functions on `Δ\G` by the differential of right translation
(`harrisUnitarySmoothLieAction`). This is Borel–Wallach, *Continuous cohomology*, VII.2.7,
specialized to the norm-one group acting on the negative-line ball.

The proof has two halves.

* Group cohomology of `Δ` with coefficients in `F` (a normed space identified with `W` by `e`)
  is computed by the `Δ`-invariant closed forms on the ball modulo exterior derivatives of
  invariant forms (`nonempty_groupCohomologyEquivInvariantForms`), because the ball is convex
  and the action of `Δ` on the ball admits a smooth cutoff (`nonempty_harrisBallOrbitCutoff`).
* Invariant forms vanishing outside the ball are relative cochains. The pullback
  `harrisFormCochain` sends an invariant form to an alternating map on the complexified Lie
  algebra that depends only on the restriction of the form to the ball. It intertwines the
  exterior derivative with the Chevalley–Eilenberg differential
  (`chevalleyEilenbergDifferential_harrisFormCochain`). The forward map
  `harrisInvariantsCochain` is `harrisFormCochain` on the invariant elements of
  `smoothSections`, the invariant forms that vanish outside the ball. Its values vanish on the
  compact Lie algebra, are equivariant for the compact subgroup, and are relative by the Cartan
  criterion `mem_relativeCochains_of_differential` (`harrisInvariantsCochain_mem`). It is
  injective (`harrisInvariantsCochain_injective`). With codomain restricted to the relative
  `K`-equivariant cochains it is also surjective: `harrisCochainInvariant` sends such a cochain
  to the invariant zero extension `harrisCochainForm`, whose cochain is the given one. Hence
  closed invariant forms in `smoothSections` correspond to cocycles
  (`harrisClosedCocycleEquiv`), and exterior derivatives of invariant forms to coboundaries
  (`map_range_harrisFormDerivative`).
-/

noncomputable section

open Set
open scoped ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

/-! ## Relative cohomology from a model of the cocycles

The instance arguments of the two equivalences below are implicit binders, so that they are
read off from the types of the given equivalence and of the expected result instead of being
synthesized. This lets them apply when the module structures on the cocycles agree with the
synthesized ones only after unfolding. -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L) {V : Type*} {instV : AddCommGroup V} {modV : Module ℂ V}
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {M : Type*}

/-- A module isomorphic to the cocycles of degree zero is isomorphic to the relative cohomology
of degree zero, since there are no coboundaries of degree zero. -/
def cohomologyZeroEquivOfCocycles {instM : AddCommMonoid M} {modM : Module ℂ M}
    (φ : M ≃ₗ[ℂ] P.cocycles ρ π 0) : M ≃ₗ[ℂ] P.cohomology ρ π 0 :=
  φ.trans (Submodule.quotEquivOfEqBot _ rfl).symm

/-- If `φ` identifies a module with the cocycles of degree `q + 1` and carries the submodule `N`
onto the coboundaries, then the quotient by `N` is isomorphic to the relative cohomology of
degree `q + 1`. -/
def cohomologySuccEquivOfCocycles {instM : AddCommGroup M} {modM : Module ℂ M} {q : ℕ}
    (N : Submodule ℂ M)
    (φ : M ≃ₗ[ℂ] P.cocycles ρ π (q + 1))
    (h : N.map φ.toLinearMap = P.coboundaries ρ π (q + 1)) :
    (M ⧸ N) ≃ₗ[ℂ] P.cohomology ρ π (q + 1) :=
  Submodule.Quotient.equiv _ _ φ h

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis CategoryTheory

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Ub" => harrisNegativeBallSet r
local notation "P" => harrisUnitaryStabilizerPair (r + 1) I d

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))
  (ρ : Representation ℂ (HarrisUnitaryGroup (r + 1) I d) W) (e : W ≃ₗ[ℂ] F)

/-! ## The action of the subgroup on the ball and the transported coefficients -/

omit [Fintype I] in
/-- The action maps of elements of the subgroup are smooth on the ball. -/
theorem contDiffOn_harrisBallMap_subgroup (δ : Δ) :
    ContDiffOn ℝ ∞ (harrisBallMap (δ : G)) Ub :=
  contDiffOn_harrisBallMap _

omit [Fintype I] in
/-- The action maps of elements of the subgroup restrict to the action on the ball. -/
theorem harrisBallMap_subgroup_val (δ : Δ) (z : HarrisNegativeBall r) :
    harrisBallMap (δ : G) z.val = (δ • z).val :=
  harrisBallMap_val _ z

/-- The restriction of `ρ` to `Δ`, transported to `F` by `e`. -/
def harrisTransportedRep : Representation ℂ Δ F where
  toFun δ := e.conj (ρ δ)
  map_one' := by
    ext x
    simp [LinearEquiv.conj_apply]
  map_mul' δ δ' := by
    ext x
    simp [LinearEquiv.conj_apply]

omit [Fintype I] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] in
theorem harrisTransportedRep_apply (δ : Δ) (x : F) :
    harrisTransportedRep Δ ρ e δ x = e (ρ δ (e.symm x)) := by
  simp [harrisTransportedRep, LinearEquiv.conj_apply]

/-- The restriction of `ρ` to `Δ` is isomorphic to the transported representation. -/
def harrisTransportedRepIso :
    Rep.of (ρ.comp Δ.subtype) ≅ Rep.of (harrisTransportedRep Δ ρ e) :=
  Rep.mkIso (Representation.Equiv.mk e fun δ => LinearMap.ext fun x => by
    change e (ρ δ x) = harrisTransportedRep Δ ρ e δ (e x)
    rw [harrisTransportedRep_apply, e.symm_apply_apply])

local notation "τΔ" => harrisTransportedRep Δ ρ e
local notation "hUb" => isOpen_harrisNegativeBallSet r
local notation "hφΔ" => contDiffOn_harrisBallMap_subgroup Δ
local notation "hφUΔ" => harrisBallMap_subgroup_val Δ

/-! ## Invariant smooth forms

From here on a smooth form is an element of `smoothSections`: a form smooth on the ball and
zero outside it. Invariant smooth forms and invariant closed forms are the invariants of the
twisted actions `formRep` and `closedFormRep` on these zero extensions. -/

omit [Fintype I] in
/-- A smooth form fixed by the twisted action of `Δ` is an invariant form in the sense of
`harrisInvariantForms`. -/
theorem mem_harrisInvariantForms_of_mem_invariants {q : ℕ}
    {α : smoothSections Ub (V [⋀^Fin q]→L[ℝ] F)}
    (hα : α ∈ (formRep τΔ hUb hφΔ hφUΔ q).invariants) :
    α.val ∈ harrisInvariantForms Δ ρ e q := by
  refine ⟨α.property.1, fun δ z hz w => ?_⟩
  have hδz : harrisBallMap (δ : G) z ∈ Ub := mapsTo_action hφUΔ δ hz
  have hzz : harrisBallMap ((δ⁻¹ : Δ) : G) (harrisBallMap (δ : G) z) = z := by
    rw [← action_mul_apply hφUΔ δ⁻¹ δ hz, inv_mul_cancel]
    exact (hφUΔ 1 ⟨z, hz⟩).trans (congrArg Subtype.val (one_smul Δ _))
  have hw : (fun i => fderiv ℝ (harrisBallMap ((δ⁻¹ : Δ) : G)) (harrisBallMap (δ : G) z)
      (fderiv ℝ (harrisBallMap (δ : G)) z (w i))) = w :=
    funext fun i => fderiv_harrisBallMap_inv_apply (δ : G) hz (w i)
  have h : formAction τΔ Ub (fun δ : Δ => harrisBallMap (δ : G)) δ α.val
      (harrisBallMap (δ : G) z) (fun i => fderiv ℝ (harrisBallMap (δ : G)) z (w i)) =
      α.val (harrisBallMap (δ : G) z) (fun i => fderiv ℝ (harrisBallMap (δ : G)) z (w i)) :=
    congrArg (fun β : smoothSections Ub (V [⋀^Fin q]→L[ℝ] F) =>
      β.val (harrisBallMap (δ : G) z) (fun i => fderiv ℝ (harrisBallMap (δ : G)) z (w i))) (hα δ)
  rw [formAction_apply_of_mem τΔ δ _ hδz] at h
  rw [← h, harrisTransportedRep_apply, e.symm_apply_apply]
  exact congrArg (fun t => ρ (δ : G) (e.symm t)) (congrArg₂ (fun a b => α.val a b) hzz hw)

omit [Fintype I] in
/-- An invariant form in the sense of `harrisInvariantForms` that vanishes off the ball is
fixed by the twisted action of `Δ`. -/
theorem mem_invariants_of_mem_harrisInvariantForms {q : ℕ}
    {α : smoothSections Ub (V [⋀^Fin q]→L[ℝ] F)} (hα : α.val ∈ harrisInvariantForms Δ ρ e q) :
    α ∈ (formRep τΔ hUb hφΔ hφUΔ q).invariants := by
  intro δ
  apply Subtype.ext
  funext x
  change formAction τΔ Ub (fun δ : Δ => harrisBallMap (δ : G)) δ α.val x = α.val x
  by_cases hx : x ∈ Ub
  · ext w
    rw [formAction_apply_of_mem τΔ δ _ hx, harrisTransportedRep_apply]
    have hx' : harrisBallMap ((δ⁻¹ : Δ) : G) x ∈ Ub := mapsTo_action hφUΔ δ⁻¹ hx
    have hxx : harrisBallMap (δ : G) (harrisBallMap ((δ⁻¹ : Δ) : G) x) = x := by
      rw [← action_mul_apply hφUΔ δ δ⁻¹ hx, mul_inv_cancel]
      exact (hφUΔ 1 ⟨x, hx⟩).trans (congrArg Subtype.val (one_smul Δ _))
    have hww : (fun i => fderiv ℝ (harrisBallMap (δ : G)) (harrisBallMap ((δ⁻¹ : Δ) : G) x)
        (fderiv ℝ (harrisBallMap ((δ⁻¹ : Δ) : G)) x (w i))) = w := funext fun i => by
      have h := fderiv_harrisBallMap_inv_apply ((δ⁻¹ : Δ) : G) hx (w i)
      rw [Subgroup.coe_inv, inv_inv] at h
      exact h
    have h := hα.2 δ hx' (fun i => fderiv ℝ (harrisBallMap ((δ⁻¹ : Δ) : G)) x (w i))
    rw [← h, e.apply_symm_apply]
    exact congrArg₂ (fun a b => α.val a b) hxx hww
  · rw [formAction_of_not_mem τΔ δ _ hx, α.property.2 x hx]

/-- The inclusion of invariant smooth forms into invariant forms. -/
def harrisInvariantsToForms (q : ℕ) :
    (formRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ] harrisInvariantForms Δ ρ e q :=
  LinearMap.codRestrict _ ((smoothSections Ub (V [⋀^Fin q]→L[ℝ] F)).subtype ∘ₗ
      (formRep τΔ hUb hφΔ hφUΔ q).invariants.subtype)
    fun α => mem_harrisInvariantForms_of_mem_invariants Δ ρ e α.property

/-- The inclusion of invariant closed forms into invariant smooth forms. -/
def harrisClosedToInvariants (q : ℕ) :
    (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ] (formRep τΔ hUb hφΔ hφUΔ q).invariants :=
  ((Rep.invariantsFunctor ℂ Δ).map (closedFormInclusion τΔ hUb hφΔ hφUΔ q)).hom

/-- The exterior derivative of invariant smooth forms, with values in invariant closed forms. -/
def harrisInvariantsDerivative (q : ℕ) :
    (formRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ]
      (closedFormRep τΔ hUb hφΔ hφUΔ (q + 1)).invariants :=
  ((Rep.invariantsFunctor ℂ Δ).map (formDerivativeHom τΔ hUb hφΔ hφUΔ q)).hom

omit [Fintype I] in
/-- The exterior derivative of an invariant smooth form is an invariant form. -/
theorem formDerivative_mem_harrisInvariantForms {q : ℕ}
    (α : (formRep τΔ hUb hφΔ hφUΔ q).invariants) :
    formDerivative (U := Ub) α.val.val ∈ harrisInvariantForms Δ ρ e (q + 1) :=
  mem_harrisInvariantForms_of_mem_invariants Δ ρ e
    (harrisClosedToInvariants Δ ρ e (q + 1) (harrisInvariantsDerivative Δ ρ e q α)).property

omit [Fintype I] in
/-- The exterior derivative of an invariant closed form vanishes. -/
theorem formDerivative_eq_zero_of_closed {q : ℕ}
    (γ : (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants) :
    formDerivative (U := Ub) γ.val.val = 0 := by
  funext x
  by_cases hx : x ∈ Ub
  · rw [formDerivative, indicator_of_mem hx]
    exact γ.val.property.2 x hx
  · rw [formDerivative, indicator_of_notMem hx]
    rfl

/-! ## Invariant forms and relative cochains -/

variable {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ W} [Module.Finite ℂ W]
  (hξ : IsHarrisUnitaryDifferential ρ ξ)

local notation "Q" => harrisUnitarySmoothQuotient (r + 1) I d Δ
local notation "ρK" => Representation.tprod (harrisUnitarySmoothCompactAction (r + 1) I d Δ)
  (MonoidHom.comp ρ (Subgroup.subtype (harrisUnitaryCompact (r + 1) I d)))
local notation "πQ" => lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξ

/-- The alternating map on the complexified Lie algebra attached to an invariant smooth form. -/
def harrisInvariantsCochain (q : ℕ) :
    (formRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W) :=
  harrisFormCochain Δ e hξ q ∘ₗ harrisInvariantsToForms Δ ρ e q

/-- The Chevalley–Eilenberg differential of the cochain of an invariant smooth form is the
cochain of its exterior derivative. -/
theorem chevalleyEilenbergDifferential_harrisInvariantsCochain {q : ℕ}
    (α : (formRep τΔ hUb hφΔ hφUΔ q).invariants) :
    chevalleyEilenbergDifferential πQ q (harrisInvariantsCochain Δ ρ e hξ q α) =
      ⇑(harrisInvariantsCochain Δ ρ e hξ (q + 1)
        (harrisClosedToInvariants Δ ρ e (q + 1) (harrisInvariantsDerivative Δ ρ e q α))) :=
  chevalleyEilenbergDifferential_harrisFormCochain hξ (harrisInvariantsToForms Δ ρ e q α)
    (formDerivative_mem_harrisInvariantForms Δ ρ e α)

/-- The alternating map of an invariant smooth form is a relative `K`-equivariant cochain. -/
theorem harrisInvariantsCochain_mem {q : ℕ} (α : (formRep τΔ hUb hφΔ hφUΔ q).invariants) :
    harrisInvariantsCochain Δ ρ e hξ q α ∈ HarishChandraPair.cochains P ρK πQ q := by
  refine ⟨mem_relativeCochains_of_differential _ _
    (fun x i hx => harrisFormCochain_eq_zero_of_mem hξ _ x i hx) (fun x hx => ?_),
    fun k x => harrisFormCochain_ad hξ _ k.property x⟩
  rw [chevalleyEilenbergDifferential_harrisInvariantsCochain]
  exact harrisFormCochain_eq_zero_of_mem hξ _ x 0 hx

/-- The alternating map of an invariant smooth form determines the form. -/
theorem harrisInvariantsCochain_injective (q : ℕ) :
    Function.Injective (harrisInvariantsCochain Δ ρ e hξ q) := by
  refine (injective_iff_map_eq_zero _).mpr fun α hα => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ Ub
  · exact apply_eq_zero_of_harrisFormCochain_eq_zero (harrisInvariantsToForms Δ ρ e q α) hα hz
  · exact α.val.property.2 z hz

/-- The form of a relative `K`-equivariant cochain is a smooth form fixed by `Δ`. -/
theorem harrisCochainForm_mem_invariants {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc : c ∈ HarishChandraPair.cochains P ρK πQ q) :
    (⟨harrisCochainForm e hξ c, harrisCochainForm_mem_smoothSections c⟩ :
      smoothSections Ub (V [⋀^Fin q]→L[ℝ] F)) ∈ (formRep τΔ hUb hφΔ hφUΔ q).invariants :=
  mem_invariants_of_mem_harrisInvariantForms Δ ρ e
    (harrisCochainForm_mem hc.1.1 fun k hk x => hc.2 ⟨k, hk⟩ x)

/-- The form of a relative `K`-equivariant cochain, as an invariant smooth form. -/
def harrisCochainInvariant {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc : c ∈ HarishChandraPair.cochains P ρK πQ q) : (formRep τΔ hUb hφΔ hφUΔ q).invariants :=
  ⟨⟨harrisCochainForm e hξ c, harrisCochainForm_mem_smoothSections c⟩,
    harrisCochainForm_mem_invariants Δ ρ e hξ (c := c) hc⟩

/-- The alternating map of an invariant form equal to the form of a cochain is the cochain. -/
theorem harrisInvariantsCochain_eq_of_val_eq {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc : c ∈ HarishChandraPair.cochains P ρK πQ q) (β : (formRep τΔ hUb hφΔ hφUΔ q).invariants)
    (hβ : β.val.val = harrisCochainForm e hξ c) : harrisInvariantsCochain Δ ρ e hξ q β = c :=
  (LinearMap.comp_apply _ _ _).trans ((congrArg (harrisFormCochain Δ e hξ q) (Subtype.ext hβ)).trans
    (harrisFormCochain_harrisCochainForm hc.1.1 fun k hk x => hc.2 ⟨k, hk⟩ x))

/-- The form of a cocycle is closed. -/
theorem extDeriv_harrisCochainForm_eq_zero {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc : c ∈ HarishChandraPair.cochains P ρK πQ q) (hd : chevalleyEilenbergDifferential πQ q c = 0) {z : V}
    (hz : z ∈ Ub) : extDeriv (harrisCochainForm e hξ c) z = 0 := by
  let β := harrisCochainInvariant Δ ρ e hξ (c := c) hc
  have hdβ := formDerivative_mem_harrisInvariantForms Δ ρ e β
  have hCE := chevalleyEilenbergDifferential_harrisFormCochain hξ
    (harrisInvariantsToForms Δ ρ e q β) hdβ
  have hβ : harrisFormCochain Δ e hξ q (harrisInvariantsToForms Δ ρ e q β) = c :=
    harrisInvariantsCochain_eq_of_val_eq Δ ρ e hξ hc β rfl
  rw [hβ, hd] at hCE
  have h0 : harrisFormCochain Δ e hξ (q + 1) ⟨_, hdβ⟩ = 0 :=
    DFunLike.coe_injective (hCE.symm.trans (funext fun _ => rfl))
  have h1 : formDerivative (U := Ub) (harrisCochainForm e hξ c) z = 0 :=
    apply_eq_zero_of_harrisFormCochain_eq_zero ⟨_, hdβ⟩ h0 hz
  rwa [formDerivative, indicator_of_mem hz] at h1

/-! ## Closed invariant forms and cocycles -/

/-- The alternating map attached to an invariant closed form. -/
def harrisClosedCochain (q : ℕ) :
    (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ] L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W) :=
  harrisInvariantsCochain Δ ρ e hξ q ∘ₗ harrisClosedToInvariants Δ ρ e q

/-- The alternating map of an invariant closed form is a cocycle. -/
theorem harrisClosedCochain_mem {q : ℕ} (γ : (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants) :
    harrisClosedCochain Δ ρ e hξ q γ ∈ HarishChandraPair.cocycles P ρK πQ q := by
  refine ⟨harrisInvariantsCochain_mem Δ ρ e hξ _, ?_⟩
  change chevalleyEilenbergDifferential πQ q (harrisClosedCochain Δ ρ e hξ q γ) = 0
  have hdα := formDerivative_mem_harrisInvariantForms Δ ρ e (harrisClosedToInvariants Δ ρ e q γ)
  have hCE := chevalleyEilenbergDifferential_harrisFormCochain hξ
    (harrisInvariantsToForms Δ ρ e q (harrisClosedToInvariants Δ ρ e q γ)) hdα
  have h0 : (⟨_, hdα⟩ : harrisInvariantForms Δ ρ e (q + 1)) = 0 :=
    Subtype.ext (formDerivative_eq_zero_of_closed Δ ρ e γ)
  refine hCE.trans ((congrArg (fun β => ⇑(harrisFormCochain Δ e hξ (q + 1) β)) h0).trans ?_)
  simp

/-- Invariant closed forms as cocycles. -/
def harrisClosedCocycle (q : ℕ) :
    (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants →ₗ[ℂ] HarishChandraPair.cocycles P ρK πQ q :=
  LinearMap.codRestrict _ (harrisClosedCochain Δ ρ e hξ q) (harrisClosedCochain_mem Δ ρ e hξ)

theorem harrisClosedCocycle_bijective (q : ℕ) :
    Function.Bijective (harrisClosedCocycle Δ ρ e hξ q) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun γ hγ => ?_
    have h : harrisInvariantsCochain Δ ρ e hξ q (harrisClosedToInvariants Δ ρ e q γ) = 0 :=
      congrArg Subtype.val hγ
    have h' := harrisInvariantsCochain_injective Δ ρ e hξ q (h.trans (map_zero _).symm)
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun β : (formRep τΔ hUb hφΔ hφUΔ q).invariants => β.val.val) h'
  · intro z
    have hc : (z : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)) ∈ HarishChandraPair.cochains P ρK πQ q := z.property.1
    have hd : chevalleyEilenbergDifferential πQ q z = 0 := z.property.2
    let α := harrisCochainForm e hξ (z : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W))
    have hinv := (harrisCochainInvariant Δ ρ e hξ (c := (z : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W))) hc).property
    have hclosed : α ∈ closedForms F hUb q :=
      ⟨harrisCochainForm_mem_smoothSections _, fun x hx =>
        extDeriv_harrisCochainForm_eq_zero Δ ρ e hξ (c := (z : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W))) hc hd hx⟩
    refine ⟨⟨⟨α, hclosed⟩, fun δ => Subtype.ext
      (show formAction τΔ Ub (fun δ : Δ => harrisBallMap (δ : G)) δ α = α from
        congrArg Subtype.val (hinv δ))⟩, ?_⟩
    exact Subtype.ext (harrisInvariantsCochain_eq_of_val_eq Δ ρ e hξ hc _ rfl)

/-- Invariant closed forms are isomorphic to cocycles. -/
def harrisClosedCocycleEquiv (q : ℕ) :
    (closedFormRep τΔ hUb hφΔ hφUΔ q).invariants ≃ₗ[ℂ] HarishChandraPair.cocycles P ρK πQ q :=
  LinearEquiv.ofBijective _ (harrisClosedCocycle_bijective Δ ρ e hξ q)

/-- Exterior derivatives of invariant forms correspond to coboundaries. -/
theorem map_range_harrisFormDerivative (q : ℕ) :
    (LinearMap.range (harrisInvariantsDerivative Δ ρ e q)).map
        (harrisClosedCocycleEquiv Δ ρ e hξ (q + 1)).toLinearMap =
      HarishChandraPair.coboundaries P ρK πQ (q + 1) := by
  ext z
  constructor
  · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
    exact ⟨harrisInvariantsCochain Δ ρ e hξ q β, harrisInvariantsCochain_mem Δ ρ e hξ β,
      chevalleyEilenbergDifferential_harrisInvariantsCochain Δ ρ e hξ β⟩
  · rintro ⟨h, hh, hz⟩
    let β := harrisCochainInvariant Δ ρ e hξ (c := h) hh
    refine ⟨harrisInvariantsDerivative Δ ρ e q β, ⟨β, rfl⟩, ?_⟩
    apply Subtype.ext
    apply DFunLike.coe_injective
    refine (chevalleyEilenbergDifferential_harrisInvariantsCochain Δ ρ e hξ β).symm.trans ?_
    rw [harrisInvariantsCochain_eq_of_val_eq Δ ρ e hξ hh β rfl]
    exact hz

/-! ## The comparison -/

/-- Invariant closed forms of degree zero are the relative cohomology of degree zero. -/
def harrisClosedCohomologyEquivZero :
    (closedFormRep τΔ hUb hφΔ hφUΔ 0).invariants ≃ₗ[ℂ] HarishChandraPair.cohomology P ρK πQ 0 :=
  HarishChandraPair.cohomologyZeroEquivOfCocycles P (harrisClosedCocycleEquiv Δ ρ e hξ 0)

/-- Group cohomology of the restriction of `ρ` is group cohomology of the transported
representation. -/
def harrisTransportedCohomologyEquiv (i : ℕ) :
    groupCohomology (Rep.of (ρ.comp Δ.subtype)) i ≃ₗ[ℂ] groupCohomology (Rep.of τΔ) i :=
  ((groupCohomology.functor ℂ Δ i).mapIso (harrisTransportedRepIso Δ ρ e)).toLinearEquiv

include e hξ in
/-- For a discrete cocompact subgroup, group cohomology with coefficients in the restriction of
`ρ` is the relative Lie algebra cohomology of smooth functions on the quotient tensored with
the coefficients. -/
theorem nonempty_groupCohomology_equiv_harrisTensorCohomology [DiscreteTopology Δ]
    [CompactSpace (Langlands.QuotientIntegration.LeftQuotient Δ)] (i : ℕ) :
    Nonempty (groupCohomology (Rep.of (ρ.comp Δ.subtype)) i ≃ₗ[ℂ]
      HarishChandraPair.tensorCohomology P (harrisUnitarySmoothCompactAction (r + 1) I d Δ)
        (harrisUnitarySmoothLieAction Δ) (ρ.comp (harrisUnitaryCompact (r + 1) I d).subtype)
        ξ i) := by
  have hc := convex_harrisNegativeBallSet r
  have h0 : (0 : V) ∈ Ub := (harrisBallOrigin r).property
  rcases i with _ | q
  · obtain ⟨E1⟩ := nonempty_groupCohomologyZeroEquivInvariantForms τΔ hUb hφΔ hφUΔ hc h0
    exact ⟨(harrisTransportedCohomologyEquiv Δ ρ e 0).trans
      (E1.trans (harrisClosedCohomologyEquivZero Δ ρ e hξ))⟩
  · exact (nonempty_harrisBallOrbitCutoff Δ).elim fun w =>
      (nonempty_groupCohomologyEquivInvariantForms τΔ hUb hφΔ hφUΔ hc h0 w q).map fun E1 =>
        (harrisTransportedCohomologyEquiv Δ ρ e (q + 1)).trans
          (E1.trans (HarishChandraPair.cohomologySuccEquivOfCocycles P
            (M := (closedFormRep τΔ hUb hφΔ hφUΔ (q + 1)).invariants) (instM := inferInstance) _
            (harrisClosedCocycleEquiv Δ ρ e hξ (q + 1)) (map_range_harrisFormDerivative Δ ρ e hξ q)))

end Langlands.Shimura

namespace Langlands.Shimura

/-- The smooth comparison for discrete cocompact subgroups of the norm-one group: the Lie
action is the differential of right translation on smooth functions on the quotient. -/
theorem harrisUnitarySmoothGroupCohomology (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (d : I) : HarrisUnitarySmoothGroupCohomologyStatement n I d := by
  intro hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  intro Δ _ _
  refine ⟨harrisUnitarySmoothLieAction Δ,
    isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction, ?_⟩
  intro W _ _ _ ρ ξ hξ i
  exact nonempty_groupCohomology_equiv_harrisTensorCohomology Δ ρ
    (Module.finBasis ℂ W).equivFun hξ i

end Langlands.Shimura
