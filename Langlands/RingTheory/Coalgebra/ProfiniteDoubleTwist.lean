import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistCoalgebra
import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistBialgebra
import Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistAntipode
import Langlands.RingTheory.Coalgebra.DoubleTwistStructureMaps
import Langlands.RingTheory.HopfAlgebra.Exhaustion
import Langlands.Cohomology.Profinite.OpenNormal
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The central double twist over a profinite group

Let `R` be a commutative ring, `M` an additive commutative group, `H` a commutative Hopf algebra
over `R` with a central bialgebra homomorphism `r : H → R[M]`, `E` a group with twisting data
`D : DoubleTwistDatum R M E`, and `Γ` a compact totally disconnected topological group with a
homomorphism `π : Γ → E` whose kernel is open. This module defines the double twist of `H` over
`Γ` with the twisting data `D` pulled back along `π`:

* `ProfiniteDoubleTwist r D π hπ` is the `R`-module of locally constant functions `Γ → H`, with
  the fibrewise twisted product `(F ⋆ G)(γ) = ∑_{a, b} τ_{π γ}(a, b) F(γ)_a G(γ)_b`;
* `ProfiniteDoubleTwist.comul` is the comultiplication, characterized by
  `evalPair_comul`: under the pointwise evaluation `evalPair` of tensors,
  `Δ F` becomes `(γ₁, γ₂) ↦ Δ_H(∑_m σ_m(π γ₁, π γ₂) F(γ₁ γ₂)_m)`; `evalPair` is injective
  (`evalPair_injective`);
* `ProfiniteDoubleTwist.counit` is `F ↦ ε_H(F(1))` and `ProfiniteDoubleTwist.antipode` is
  `F ↦ (γ ↦ S_H(∑_m κ_m(π γ) F(γ⁻¹)_m))` with `κ_m(e) = (σ_m(e⁻¹, e) τ_e(-m, m))⁻¹`;
* `ProfiniteDoubleTwist.hopfAlgebra` is the resulting Hopf algebra structure.

Every locally constant function on `Γ` factors through a finite quotient `Γ/U` by an open normal
subgroup `U` contained in `ker π` (a `Level`). On `Γ/U` the pulled-back data
`D.comap (levelHom π U)` give the double twist over a finite group of
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`, whose Hopf axioms are proved in the
Library (`doubleTwistCoalgebraStatement`, `doubleTwistBialgebra`,
`doubleTwistAntipodeStatement`). The comultiplication of a function is defined as the
comultiplication at a level through which it factors, inflated back to `Γ`; it does not depend
on the level because `evalPair` is injective. The inflations `inflate` are algebra homomorphisms
compatible with the comultiplications, counits and antipodes, and their ranges exhaust the
double twist, so the Hopf axioms follow (`Langlands.RingTheory.HopfAlgebra.Exhaustion`).

The module also gives:

* `locallyConstantTensorEquiv R Γ V`, the `R`-linear isomorphism
  `LocallyConstant Γ R ⊗[R] V ≃ LocallyConstant Γ V`, `f ⊗ v ↦ (γ ↦ f(γ) v)`, for any `R`-module
  `V` and compact totally disconnected group `Γ`, and its specialization `tensorEquiv` from
  `LocallyConstant Γ R ⊗[R] H` to the double twist;
* the structure maps on pure tensors `f ⊗ x` with `x` of weight `m`:
  `tensorEquiv_tmul_mul_tensorEquiv_tmul`, `evalPair_comul_tensorEquiv_tmul`,
  `counit_tensorEquiv_tmul`, `antipode_tensorEquiv_tmul`;
* the algebra homomorphisms `fibreOne : F ↦ F(1)` to `H`, compatible with the comultiplications
  and counits (`map_fibreOne_comul`, `counit_eq_counit_comp_fibreOne`), and
  `constMap : f ↦ f ⊗ 1` from the locally constant functions `Γ → R`
  (`evalPair_comul_constMap`, `counit_constMap`);
* the pull-back of the double twist over `E` (`pullback`): `F ↦ F ∘ π` is an algebra
  homomorphism `DoubleTwist r D → ProfiniteDoubleTwist r D π hπ` compatible with the
  comultiplications (for finite `E`) and counits.
-/

noncomputable section

universe u v w x y

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

/-! ### Pulling back twisting data -/

section Comap

variable {R : Type u} [CommRing R] {M : Type v} [AddMonoid M] {E : Type x} [Group E]
  {E' : Type y} [Group E']

/-- The twisting data `D` pulled back along a homomorphism `f : E' → E`:
`σ'_m(a, b) = σ_m(f a, f b)` and `τ'_e = τ_{f e}`. -/
@[simps]
def DoubleTwistDatum.comap (D : DoubleTwistDatum R M E) (f : E' →* E) :
    DoubleTwistDatum R M E' where
  σ := fun m a b => D.σ m (f a) (f b)
  τ := fun e => D.τ (f e)
  σ_one_left := fun m e => by rw [map_one]; exact D.σ_one_left m (f e)
  σ_one_right := fun m e => by rw [map_one]; exact D.σ_one_right m (f e)
  σ_cocycle := fun m a b c => by simp only [map_mul]; exact D.σ_cocycle m (f a) (f b) (f c)
  isSymmetricCocycle_τ := fun e => D.isSymmetricCocycle_τ (f e)
  τ_one := fun a b => by rw [map_one]; exact D.τ_one a b
  compat := fun a b e₁ e₂ => by simp only [map_mul]; exact D.compat a b (f e₁) (f e₂)

theorem DoubleTwistDatum.comap_antipodeScalar {M : Type v} [AddGroup M]
    (D : DoubleTwistDatum R M E) (f : E' →* E) (m : M) (e : E') :
    (D.comap f).antipodeScalar m e = D.antipodeScalar m (f e) := by
  simp only [DoubleTwistDatum.antipodeScalar, DoubleTwistDatum.comap_σ,
    DoubleTwistDatum.comap_τ, map_inv]

end Comap

/-! ### Evaluation of the finite double twist at pairs of fibres -/

section FiniteLevel

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] {H : Type w} [CommRing H]
  [HopfAlgebra R H] (r : H →ₐc[R] AddMonoidAlgebra R M) {E : Type x} [Group E]
  (D : DoubleTwistDatum R M E) [DecidableEq E]

theorem evalFibre_comp_ofFibre (a e : E) :
    evalFibre r D a ∘ₗ ofFibre r D e = if e = a then LinearMap.id else 0 := by
  split_ifs with h
  · subst h
    exact LinearMap.ext fun x => evalFibre_ofFibre_same r D e x
  · exact LinearMap.ext fun x => evalFibre_ofFibre_of_ne r D h x

/-- The antipode at the fibre over `e`: `S(F)(e) = S_H(∑_m κ_m(e) F(e⁻¹)_m)`. -/
theorem evalFibre_doubleTwistAntipode [Fintype E] (e : E) (F : DoubleTwist r D) :
    evalFibre r D e (doubleTwistAntipode r D F) =
      HopfAlgebra.antipode R (weightScale (coaction r).toLinearMap
        (fun m => (D.antipodeScalar m e : R)) (evalFibre r D e⁻¹ F)) := by
  rw [doubleTwistAntipode, LinearMap.sum_apply, map_sum, Finset.sum_eq_single e]
  · exact evalFibre_ofFibre_same r D e _
  · intro e' _ he'
    exact evalFibre_ofFibre_of_ne r D he' _
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [Fintype E]

/-- The comultiplication at a pair of fibres:
`(ev_a ⊗ ev_b)(Δ F) = Δ_H(∑_m σ_m(a, b) F(a b)_m)`. -/
theorem map_evalFibre_doubleTwistComul (a b : E) (F : DoubleTwist r D) :
    TensorProduct.map (evalFibre r D a) (evalFibre r D b) (doubleTwistComul r D F) =
      Coalgebra.comul (R := R) (weightScale (coaction r).toLinearMap
        (fun m => (D.σ m a b : R)) (evalFibre r D (a * b) F)) := by
  rw [doubleTwistComul, LinearMap.sum_apply, map_sum, Finset.sum_eq_single a]
  · rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single b]
    · rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← TensorProduct.map_comp, evalFibre_comp_ofFibre, evalFibre_comp_ofFibre, ite_eq_left rfl,
        ite_eq_left rfl, TensorProduct.map_id, LinearMap.id_apply]
      rfl
    · intro e₂ _ he₂
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← TensorProduct.map_comp, evalFibre_comp_ofFibre r D b e₂, ite_eq_right he₂,
        TensorProduct.map_zero_right, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro e₁ _ he₁
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun e₂ _ => ?_
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
      ← TensorProduct.map_comp, evalFibre_comp_ofFibre r D a e₁, ite_eq_right he₁,
      TensorProduct.map_zero_left, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eq_sum_map_evalFibre (s : DoubleTwist r D ⊗[R] DoubleTwist r D) :
    s = ∑ a : E, ∑ b : E, TensorProduct.map (ofFibre r D a) (ofFibre r D b)
      (TensorProduct.map (evalFibre r D a) (evalFibre r D b) s) := by
  induction s using TensorProduct.inductionOn with
  | tmul F G =>
    simp_rw [TensorProduct.map_tmul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
      sum_ofFibre_evalFibre]
  | add s t hs ht =>
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hs ht

/-- An element of `T ⊗ T` vanishing at every pair of fibres is zero. -/
theorem tensor_eq_zero_of_map_evalFibre (s : DoubleTwist r D ⊗[R] DoubleTwist r D)
    (h : ∀ a b, TensorProduct.map (evalFibre r D a) (evalFibre r D b) s = 0) : s = 0 := by
  rw [eq_sum_map_evalFibre r D s]
  simp [h]

end FiniteLevel

/-! ### Levels of a profinite group -/

section Levels

variable {Γ : Type x} [Group Γ] [TopologicalSpace Γ]

theorem isLocallyConstant_of_mul_mem [IsTopologicalGroup Γ] {X : Type*} {f : Γ → X}
    (U : Subgroup Γ)
    (hU : IsOpen (U : Set Γ)) (h : ∀ g u, u ∈ U → f (g * u) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), ?_,
    fun x hx => ?_⟩
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe, one_mem]
  · have := h g (g⁻¹ * x) hx
    rwa [mul_inv_cancel_left] at this

variable {E : Type y} [Group E] (π : Γ →* E)

theorem isLocallyConstant_of_isOpen_ker [IsTopologicalGroup Γ] (hπ : IsOpen (π.ker : Set Γ)) : IsLocallyConstant π :=
  isLocallyConstant_of_mul_mem π.ker hπ fun g u hu => by
    rw [map_mul, MonoidHom.mem_ker.1 hu, mul_one]

/-- The levels for `π`: the open normal subgroups of `Γ` contained in the kernel of `π`. -/
abbrev Level : Type x :=
  {U : OpenNormalSubgroup Γ // U.toSubgroup ≤ π.ker}

variable {π}

/-- The finite quotient `Γ/U` at a level `U`. -/
abbrev Level.Quotient (U : Level π) : Type x :=
  Γ ⧸ U.1.toSubgroup

/-- The homomorphism `Γ/U → E` induced by `π`. -/
def levelHom (U : Level π) : U.Quotient →* E :=
  QuotientGroup.lift U.1.toSubgroup π U.2

theorem levelHom_mk (U : Level π) (g : Γ) : levelHom U (g : U.Quotient) = π g :=
  rfl

/-- The intersection of two levels. -/
def Level.inf (U V : Level π) : Level π :=
  ⟨U.1 ⊓ V.1, fun _ hg => U.2 hg.1⟩

/-- A function on `Γ` is invariant under a level `U` if it is constant on the cosets `g U`. -/
def Level.IsInvariant {X : Type*} (U : Level π) (f : Γ → X) : Prop :=
  ∀ g u, u ∈ U.1.toSubgroup → f (g * u) = f g

theorem Level.IsInvariant.inf_left {X : Type*} {U : Level π} {f : Γ → X} (hf : U.IsInvariant f)
    (V : Level π) : (U.inf V).IsInvariant f :=
  fun g u hu => hf g u hu.1

theorem Level.IsInvariant.inf_right {X : Type*} {V : Level π} {f : Γ → X} (hf : V.IsInvariant f)
    (U : Level π) : (U.inf V).IsInvariant f :=
  fun g u hu => hf g u hu.2

theorem Level.IsInvariant.apply_out {X : Type*} {U : Level π} {f : Γ → X} (hf : U.IsInvariant f)
    (g : Γ) : f (g : U.Quotient).out = f g := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.1.toSubgroup g
  rw [hu]
  exact hf g u u.2

theorem Level.isInvariant_comp_mk {X : Type*} (U : Level π) (f : U.Quotient → X) :
    U.IsInvariant fun g => f (g : U.Quotient) := fun g u hu =>
  congrArg f (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 hu, mul_one])

theorem Level.isLocallyConstant_comp_mk [IsTopologicalGroup Γ] {X : Type*} (U : Level π) (f : U.Quotient → X) :
    IsLocallyConstant fun g : Γ => f (g : U.Quotient) :=
  isLocallyConstant_of_mul_mem U.1.toSubgroup U.1.isOpen' (U.isInvariant_comp_mk f)

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

instance (U : Level π) : Finite U.Quotient :=
  Subgroup.quotient_finite_of_isOpen _ U.1.isOpen'

/-- A `Fintype` structure on the finite quotient at a level, chosen by `Fintype.ofFinite`. -/
noncomputable abbrev Level.fintype (U : Level π) : Fintype U.Quotient :=
  Fintype.ofFinite _

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- Decidable equality on the quotient at a level, by choice. -/
noncomputable abbrev Level.decidableEq (U : Level π) : DecidableEq U.Quotient :=
  Classical.decEq _

variable (π) in
/-- Every locally constant function on `Γ` is invariant under some level. -/
theorem exists_level_isInvariant (hπ : IsOpen (π.ker : Set Γ)) {X : Type*} {f : Γ → X}
    (hf : IsLocallyConstant f) : ∃ U : Level π, U.IsInvariant f := by
  obtain ⟨V, hV⟩ := ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant
    (ι := Unit) (f := fun x => f (x ())) (hf.comp_continuous (continuous_apply ()))
  let K : OpenNormalSubgroup Γ :=
    { toSubgroup := π.ker, isOpen' := hπ, isNormal' := π.normal_ker }
  refine ⟨⟨V ⊓ K, fun _ hg => hg.2⟩, fun g u hu => ?_⟩
  exact (hV (fun _ => g) (fun _ => g * u) fun _ => by
    simp only [inv_mul_cancel_left]; exact hu.1).symm

end Levels

/-! ### Levels of locally constant functions -/

section LevelMaps

variable {R : Type u} [CommRing R] {Γ : Type x} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {E : Type y} [Group E] {π : Γ →* E}
  (V : Type w) [AddCommGroup V] [Module R V]

/-- Inflation `f̄ ↦ f̄ ∘ (Γ → Γ/U)` of functions on a level to locally constant functions. -/
def inflateLevel (U : Level π) : (U.Quotient → V) →ₗ[R] LocallyConstant Γ V where
  toFun f := ⟨fun g => f (g : U.Quotient), U.isLocallyConstant_comp_mk f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction `F ↦ (q ↦ F(q.out))` of locally constant functions to a level, using the chosen
representatives of the cosets. -/
def restrictLevel (U : Level π) : LocallyConstant Γ V →ₗ[R] (U.Quotient → V) where
  toFun F q := F q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V}

@[simp]
theorem inflateLevel_apply (U : Level π) (f : U.Quotient → V) (g : Γ) :
    inflateLevel (R := R) V U f g = f (g : U.Quotient) :=
  rfl

omit [IsTopologicalGroup Γ] in
@[simp]
theorem restrictLevel_apply (U : Level π) (F : LocallyConstant Γ V) (q : U.Quotient) :
    restrictLevel (R := R) V U F q = F q.out :=
  rfl

theorem restrictLevel_inflateLevel (U : Level π) (f : U.Quotient → V) :
    restrictLevel (R := R) V U (inflateLevel (R := R) V U f) = f :=
  funext fun q => congrArg f (QuotientGroup.out_eq' q)

theorem inflateLevel_restrictLevel {U : Level π} {F : LocallyConstant Γ V}
    (hF : U.IsInvariant F) : inflateLevel (R := R) V U (restrictLevel (R := R) V U F) = F :=
  LocallyConstant.ext fun g => hF.apply_out g

/-- The projection onto the functions invariant under the level `U`. -/
def projLevel (U : Level π) : LocallyConstant Γ V →ₗ[R] LocallyConstant Γ V :=
  inflateLevel V U ∘ₗ restrictLevel V U

theorem projLevel_of_isInvariant {U : Level π} {F : LocallyConstant Γ V}
    (hF : U.IsInvariant F) : projLevel (R := R) U F = F :=
  inflateLevel_restrictLevel hF

theorem projLevel_projLevel_inf_left (U W : Level π) :
    projLevel (R := R) (V := V) (U.inf W) ∘ₗ projLevel U = projLevel U :=
  LinearMap.ext fun F => projLevel_of_isInvariant
    ((U.isInvariant_comp_mk (restrictLevel (R := R) V U F)).inf_left W)

theorem projLevel_projLevel_inf_right (U W : Level π) :
    projLevel (R := R) (V := V) (U.inf W) ∘ₗ projLevel W = projLevel W :=
  LinearMap.ext fun F => projLevel_of_isInvariant
    ((W.isInvariant_comp_mk (restrictLevel (R := R) V W F)).inf_right U)

variable (R V) in
/-- The linear map `f ⊗ v ↦ (γ ↦ f(γ) • v)` from `LocallyConstant Γ R ⊗[R] V` to the locally
constant functions `Γ → V`. -/
def tensorToLocallyConstant : LocallyConstant Γ R ⊗[R] V →ₗ[R] LocallyConstant Γ V :=
  TensorProduct.lift (LinearMap.mk₂ R (fun f v => f.map fun c => c • v)
    (fun _ _ _ => LocallyConstant.ext fun _ => add_smul _ _ _)
    (fun _ _ _ => LocallyConstant.ext fun _ => smul_assoc _ _ _)
    (fun _ _ _ => LocallyConstant.ext fun _ => smul_add _ _ _)
    (fun _ _ _ => LocallyConstant.ext fun _ => smul_comm _ _ _))

omit [Group Γ] [IsTopologicalGroup Γ] in
@[simp]
theorem tensorToLocallyConstant_tmul (f : LocallyConstant Γ R) (v : V) (g : Γ) :
    tensorToLocallyConstant R V (f ⊗ₜ v) g = f g • v :=
  rfl

variable [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

attribute [local instance] Level.fintype Level.decidableEq

omit [TotallyDisconnectedSpace Γ] in
/-- At a level `U`, `tensorToLocallyConstant` is inflation composed with the isomorphism
`(Γ/U → R) ⊗ V ≃ (Γ/U → V)`. -/
theorem tensorToLocallyConstant_map_inflateLevel (U : Level π) (s : (U.Quotient → R) ⊗[R] V) :
    tensorToLocallyConstant R V (TensorProduct.map (inflateLevel (R := R) R U) LinearMap.id s) =
      inflateLevel (R := R) V U (TensorProduct.piScalarRight R R V U.Quotient
        (TensorProduct.comm R (U.Quotient → R) V s)) := by
  induction s using TensorProduct.inductionOn with
  | tmul f v =>
    refine LocallyConstant.ext fun g => ?_
    rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, tensorToLocallyConstant_tmul, inflateLevel_apply,
      inflateLevel_apply, LinearMap.id_apply]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, map_add, hs, ht]

variable (hπ : IsOpen (π.ker : Set Γ))
include hπ

/-- Every element of `LocallyConstant Γ V ⊗ N` is fixed by the projection to some level. -/
theorem exists_level_tensor {N : Type*} [AddCommGroup N] [Module R N]
    (t : LocallyConstant Γ V ⊗[R] N) :
    ∃ U : Level π, TensorProduct.map (projLevel U) LinearMap.id t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul F x =>
    obtain ⟨U, hU⟩ := exists_level_isInvariant π hπ F.isLocallyConstant
    exact ⟨U, by rw [TensorProduct.map_tmul, projLevel_of_isInvariant hU, LinearMap.id_apply]⟩
  | add s t hs ht =>
    obtain ⟨U, hU⟩ := hs
    obtain ⟨W, hW⟩ := ht
    refine ⟨U.inf W, ?_⟩
    rw [map_add]
    congr 1
    · conv_lhs => rw [← hU]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, projLevel_projLevel_inf_left,
        LinearMap.id_comp]
      exact hU
    · conv_lhs => rw [← hW]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, projLevel_projLevel_inf_right,
        LinearMap.id_comp]
      exact hW

/-- Every element of `LocallyConstant Γ V ⊗ LocallyConstant Γ V'` is fixed by the projection to
some level in both factors. -/
theorem exists_level_tensor₂ {V' : Type*} [AddCommGroup V'] [Module R V']
    (t : LocallyConstant Γ V ⊗[R] LocallyConstant Γ V') :
    ∃ U : Level π, TensorProduct.map (projLevel U) (projLevel U) t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul F G =>
    obtain ⟨U, hU⟩ := exists_level_isInvariant π hπ F.isLocallyConstant
    obtain ⟨W, hW⟩ := exists_level_isInvariant π hπ G.isLocallyConstant
    exact ⟨U.inf W, by rw [TensorProduct.map_tmul, projLevel_of_isInvariant (hU.inf_left W),
      projLevel_of_isInvariant (hW.inf_right U)]⟩
  | add s t hs ht =>
    obtain ⟨U, hU⟩ := hs
    obtain ⟨W, hW⟩ := ht
    refine ⟨U.inf W, ?_⟩
    rw [map_add]
    congr 1
    · conv_lhs => rw [← hU]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, projLevel_projLevel_inf_left,
        projLevel_projLevel_inf_left]
      exact hU
    · conv_lhs => rw [← hW]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, projLevel_projLevel_inf_right,
        projLevel_projLevel_inf_right]
      exact hW

/-- `tensorToLocallyConstant` is injective. -/
theorem tensorToLocallyConstant_injective :
    Function.Injective (tensorToLocallyConstant (Γ := Γ) R V) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨U, hU⟩ := exists_level_tensor (R := R) (V := R) hπ t
  have hs : TensorProduct.map (inflateLevel (R := R) R U) LinearMap.id
      (TensorProduct.map (restrictLevel (R := R) R U) LinearMap.id t) = t := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    exact hU
  have h0 := congrArg (restrictLevel (R := R) V U)
    ((tensorToLocallyConstant_map_inflateLevel U _).symm.trans ((congrArg _ hs).trans ht))
  rw [restrictLevel_inflateLevel, map_zero, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff] at h0
  rw [← hs, h0, map_zero]

/-- `tensorToLocallyConstant` is surjective. -/
theorem tensorToLocallyConstant_surjective :
    Function.Surjective (tensorToLocallyConstant (Γ := Γ) R V) := by
  intro F
  obtain ⟨U, hU⟩ := exists_level_isInvariant π hπ F.isLocallyConstant
  refine ⟨TensorProduct.map (inflateLevel (R := R) R U) LinearMap.id
    ((TensorProduct.comm R (U.Quotient → R) V).symm
      ((TensorProduct.piScalarRight R R V U.Quotient).symm (restrictLevel (R := R) V U F))), ?_⟩
  rw [tensorToLocallyConstant_map_inflateLevel, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact inflateLevel_restrictLevel hU

end LevelMaps

section TensorEquiv

variable (R : Type u) [CommRing R] (Γ : Type x) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
  (V : Type w) [AddCommGroup V] [Module R V]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
private theorem isOpen_ker_one : IsOpen ((1 : Γ →* Unit).ker : Set Γ) := by
  rw [MonoidHom.ker_one, Subgroup.coe_top]
  exact isOpen_univ

/-- The `R`-linear isomorphism `LocallyConstant Γ R ⊗[R] V ≃ LocallyConstant Γ V`,
`f ⊗ v ↦ (γ ↦ f(γ) • v)`, for a compact totally disconnected group `Γ`. -/
def locallyConstantTensorEquiv : LocallyConstant Γ R ⊗[R] V ≃ₗ[R] LocallyConstant Γ V :=
  LinearEquiv.ofBijective (tensorToLocallyConstant R V)
    ⟨tensorToLocallyConstant_injective (isOpen_ker_one Γ),
      tensorToLocallyConstant_surjective (isOpen_ker_one Γ)⟩

variable {R Γ V}

@[simp]
theorem locallyConstantTensorEquiv_tmul (f : LocallyConstant Γ R) (v : V) (g : Γ) :
    locallyConstantTensorEquiv R Γ V (f ⊗ₜ v) g = f g • v :=
  rfl

end TensorEquiv

/-! ### The double twist over a profinite group -/

section Profinite

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] {H : Type w} [CommRing H]
  [HopfAlgebra R H] (r : H →ₐc[R] AddMonoidAlgebra R M)
  {Γ : Type x} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {E : Type y} [Group E] (D : DoubleTwistDatum R M E) (π : Γ →* E)
  (hπ : IsOpen (π.ker : Set Γ))

/-- The central double twist of `H` over `Γ` with the twisting data `D` pulled back along `π`:
the locally constant functions `Γ → H`, with the fibrewise twisted product
`(F ⋆ G)(γ) = twistMul (coaction r) τ_{π γ} (F γ) (G γ)`. -/
@[nolint unusedArguments]
def ProfiniteDoubleTwist (_r : H →ₐc[R] AddMonoidAlgebra R M) (_D : DoubleTwistDatum R M E)
    (π : Γ →* E) (_hπ : IsOpen (π.ker : Set Γ)) : Type (max x w) :=
  LocallyConstant Γ H

namespace ProfiniteDoubleTwist

instance : AddCommGroup (ProfiniteDoubleTwist r D π hπ) :=
  inferInstanceAs (AddCommGroup (LocallyConstant Γ H))

instance : Module R (ProfiniteDoubleTwist r D π hπ) :=
  inferInstanceAs (Module R (LocallyConstant Γ H))

instance : FunLike (ProfiniteDoubleTwist r D π hπ) Γ H :=
  inferInstanceAs (FunLike (LocallyConstant Γ H) Γ H)

/-- The identification of the double twist with the locally constant functions. -/
def toLocallyConstant : ProfiniteDoubleTwist r D π hπ ≃ₗ[R] LocallyConstant Γ H :=
  LinearEquiv.refl R (LocallyConstant Γ H)

omit [IsTopologicalGroup Γ] in
@[simp]
theorem toLocallyConstant_apply (F : ProfiniteDoubleTwist r D π hπ) (g : Γ) :
    toLocallyConstant r D π hπ F g = F g :=
  rfl

omit [IsTopologicalGroup Γ] in
@[ext]
theorem ext {F G : ProfiniteDoubleTwist r D π hπ} (h : ∀ g, F g = G g) : F = G :=
  LocallyConstant.ext h

omit [IsTopologicalGroup Γ] in
@[simp]
theorem add_apply (F G : ProfiniteDoubleTwist r D π hπ) (g : Γ) : (F + G) g = F g + G g :=
  rfl

omit [IsTopologicalGroup Γ] in
@[simp]
theorem smul_apply (c : R) (F : ProfiniteDoubleTwist r D π hπ) (g : Γ) : (c • F) g = c • F g :=
  rfl

omit [IsTopologicalGroup Γ] in
@[simp]
theorem zero_apply (g : Γ) : (0 : ProfiniteDoubleTwist r D π hπ) g = 0 :=
  rfl

/-- The fibrewise twisted product of two locally constant functions. -/
def twistedMul (F G : LocallyConstant Γ H) : LocallyConstant Γ H :=
  ⟨fun g => twistMul (coaction r) (fun a b => (D.τ (π g) a b : R)) (F g) (G g),
    ((isLocallyConstant_of_isOpen_ker π hπ).prodMk
      (F.isLocallyConstant.prodMk G.isLocallyConstant)).comp
      fun p => twistMul (coaction r) (fun a b => (D.τ p.1 a b : R)) p.2.1 p.2.2⟩

instance : CommRing (ProfiniteDoubleTwist r D π hπ) :=
  { (inferInstance : AddCommGroup (ProfiniteDoubleTwist r D π hπ)) with
    mul := twistedMul r D π hπ
    one := (1 : LocallyConstant Γ H)
    mul_assoc := fun F G K => LocallyConstant.ext fun g =>
      twistMul_assoc (isComodule_coaction r)
        (D.isSymmetricCocycle_τ (π g)).toIsNormalizedCocycle (F g) (G g) (K g)
    one_mul := fun F => LocallyConstant.ext fun g =>
      one_twistMul (isComodule_coaction r)
        (D.isSymmetricCocycle_τ (π g)).toIsNormalizedCocycle (F g)
    mul_one := fun F => LocallyConstant.ext fun g =>
      twistMul_one (isComodule_coaction r)
        (D.isSymmetricCocycle_τ (π g)).toIsNormalizedCocycle (F g)
    left_distrib := fun F G K => LocallyConstant.ext fun g =>
      map_add (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R)) (F g)) (G g) (K g)
    right_distrib := fun F G K => LocallyConstant.ext fun g =>
      LinearMap.map_add₂ (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R))) (F g) (G g)
        (K g)
    zero_mul := fun F => LocallyConstant.ext fun g =>
      LinearMap.map_zero₂ (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R))) (F g)
    mul_zero := fun F => LocallyConstant.ext fun g =>
      map_zero (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R)) (F g))
    mul_comm := fun F G => LocallyConstant.ext fun g =>
      twistMul_comm (isComodule_coaction r) (D.isSymmetricCocycle_τ (π g)).symm (F g) (G g) }

instance : Algebra R (ProfiniteDoubleTwist r D π hπ) :=
  Algebra.ofModule
    (fun c F G => LocallyConstant.ext fun g =>
      LinearMap.map_smul₂ (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R))) c (F g) (G g))
    (fun c F G => LocallyConstant.ext fun g =>
      map_smul (twistMul (coaction r) (fun a b => (D.τ (π g) a b : R)) (F g)) c (G g))

/-- The product is the fibrewise twisted product. -/
theorem mul_apply (F G : ProfiniteDoubleTwist r D π hπ) (g : Γ) :
    (F * G) g = twistMul (coaction r) (fun a b => (D.τ (π g) a b : R)) (F g) (G g) :=
  rfl

@[simp]
theorem one_apply (g : Γ) : (1 : ProfiniteDoubleTwist r D π hπ) g = 1 :=
  rfl

/-- Evaluation `F ↦ F(γ)` at a point of `Γ`. -/
def evalAt (g : Γ) : ProfiniteDoubleTwist r D π hπ →ₗ[R] H :=
  LocallyConstant.evalₗ R g

@[simp]
theorem evalAt_apply (g : Γ) (F : ProfiniteDoubleTwist r D π hπ) : evalAt r D π hπ g F = F g :=
  rfl

/-- The pointwise evaluation of tensors: `F ⊗ G ↦ ((γ₁, γ₂) ↦ F(γ₁) ⊗ G(γ₂))`. -/
def evalPair :
    ProfiniteDoubleTwist r D π hπ ⊗[R] ProfiniteDoubleTwist r D π hπ →ₗ[R] Γ → Γ → H ⊗[R] H :=
  LinearMap.pi fun g₁ => LinearMap.pi fun g₂ =>
    TensorProduct.map (evalAt r D π hπ g₁) (evalAt r D π hπ g₂)

theorem evalPair_apply (t : ProfiniteDoubleTwist r D π hπ ⊗[R] ProfiniteDoubleTwist r D π hπ)
    (g₁ g₂ : Γ) :
    evalPair r D π hπ t g₁ g₂ = TensorProduct.map (evalAt r D π hπ g₁) (evalAt r D π hπ g₂) t :=
  rfl

@[simp]
theorem evalPair_tmul (F G : ProfiniteDoubleTwist r D π hπ) (g₁ g₂ : Γ) :
    evalPair r D π hπ (F ⊗ₜ G) g₁ g₂ = F g₁ ⊗ₜ G g₂ :=
  rfl

/-! #### Levels -/

variable [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

attribute [local instance] Level.fintype Level.decidableEq

/-- Inflation from the double twist over the finite quotient `Γ/U`, with the pulled-back data
`D.comap (levelHom U)`: `F̄ ↦ F̄ ∘ (Γ → Γ/U)`, an algebra homomorphism. -/
def inflate (U : Level π) :
    DoubleTwist r (D.comap (levelHom U)) →ₐ[R] ProfiniteDoubleTwist r D π hπ where
  toFun F := inflateLevel (R := R) H U F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem inflate_apply (U : Level π) (F : DoubleTwist r (D.comap (levelHom U))) (g : Γ) :
    inflate r D π hπ U F g = evalFibre r _ (g : U.Quotient) F :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem evalAt_comp_inflate (U : Level π) (g : Γ) :
    evalAt r D π hπ g ∘ₗ (inflate r D π hπ U).toLinearMap =
      evalFibre r (D.comap (levelHom U)) (g : U.Quotient) :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem evalPair_map_inflate (U : Level π)
    (s : DoubleTwist r (D.comap (levelHom U)) ⊗[R] DoubleTwist r (D.comap (levelHom U)))
    (g₁ g₂ : Γ) :
    evalPair r D π hπ (TensorProduct.map (inflate r D π hπ U).toLinearMap
        (inflate r D π hπ U).toLinearMap s) g₁ g₂ =
      TensorProduct.map (evalFibre r _ (g₁ : U.Quotient)) (evalFibre r _ (g₂ : U.Quotient)) s := by
  rw [evalPair_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, evalAt_comp_inflate,
    evalAt_comp_inflate]

/-- Restriction to a level, as a map to the double twist over `Γ/U`. -/
def restrict (U : Level π) :
    ProfiniteDoubleTwist r D π hπ →ₗ[R] DoubleTwist r (D.comap (levelHom U)) :=
  restrictLevel (R := R) H U

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem inflate_restrict {U : Level π} {F : ProfiniteDoubleTwist r D π hπ}
    (hF : U.IsInvariant F) : inflate r D π hπ U (restrict r D π hπ U F) = F :=
  inflateLevel_restrictLevel (R := R) (V := H) hF

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem map_inflate_restrict (U : Level π) :
    (inflate r D π hπ U).toLinearMap ∘ₗ restrict r D π hπ U = projLevel (R := R) (V := H) U :=
  rfl

theorem exists_level (F : ProfiniteDoubleTwist r D π hπ) : ∃ U : Level π, U.IsInvariant F :=
  exists_level_isInvariant π hπ (LocallyConstant.isLocallyConstant (toLocallyConstant r D π hπ F))

/-- Pointwise evaluation of tensors is injective. -/
theorem evalPair_injective : Function.Injective (evalPair r D π hπ) := by
  refine (injective_iff_map_eq_zero (evalPair r D π hπ)).2 fun t ht => ?_
  obtain ⟨U, hU⟩ := exists_level_tensor₂ (R := R) (V := H) (V' := H) hπ t
  have hU' : TensorProduct.map (inflate r D π hπ U).toLinearMap (inflate r D π hπ U).toLinearMap
      (TensorProduct.map (restrict r D π hπ U) (restrict r D π hπ U) t) = t := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, map_inflate_restrict]
    exact hU
  have hs : TensorProduct.map (restrict r D π hπ U) (restrict r D π hπ U) t = 0 := by
    refine tensor_eq_zero_of_map_evalFibre r _ _ fun a b => ?_
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← evalPair_map_inflate r D π hπ U, hU', ht]
    rfl
  rw [← hU', hs, map_zero]

/-! #### The structure maps -/

/-- The value at `(γ₁, γ₂)` of the comultiplication of `F`:
`Δ_H(∑_m σ_m(π γ₁, π γ₂) F(γ₁ γ₂)_m)`. -/
def comulValue (F : ProfiniteDoubleTwist r D π hπ) (g₁ g₂ : Γ) : H ⊗[R] H :=
  Coalgebra.comul (R := R) (weightScale (coaction r).toLinearMap
    (fun m => (D.σ m (π g₁) (π g₂) : R)) (F (g₁ * g₂)))

omit [TotallyDisconnectedSpace Γ] in
theorem evalPair_map_inflate_doubleTwistComul (U : Level π)
    (F : DoubleTwist r (D.comap (levelHom U))) (g₁ g₂ : Γ) :
    evalPair r D π hπ (TensorProduct.map (inflate r D π hπ U).toLinearMap
        (inflate r D π hπ U).toLinearMap (doubleTwistComul r _ F)) g₁ g₂ =
      comulValue r D π hπ (inflate r D π hπ U F) g₁ g₂ := by
  rw [evalPair_map_inflate, map_evalFibre_doubleTwistComul]
  rfl

/-- The comultiplication, computed at a level through which the function factors. -/
def comulAux (F : ProfiniteDoubleTwist r D π hπ) :
    ProfiniteDoubleTwist r D π hπ ⊗[R] ProfiniteDoubleTwist r D π hπ :=
  TensorProduct.map (inflate r D π hπ (exists_level r D π hπ F).choose).toLinearMap
    (inflate r D π hπ (exists_level r D π hπ F).choose).toLinearMap
    (doubleTwistComul r _ (restrict r D π hπ (exists_level r D π hπ F).choose F))

theorem evalPair_comulAux (F : ProfiniteDoubleTwist r D π hπ) :
    evalPair r D π hπ (comulAux r D π hπ F) = comulValue r D π hπ F := by
  funext g₁ g₂
  rw [comulAux, evalPair_map_inflate_doubleTwistComul,
    inflate_restrict r D π hπ (exists_level r D π hπ F).choose_spec]

/-- The comultiplication of the double twist over `Γ`. -/
def comul :
    ProfiniteDoubleTwist r D π hπ →ₗ[R]
      ProfiniteDoubleTwist r D π hπ ⊗[R] ProfiniteDoubleTwist r D π hπ where
  toFun := comulAux r D π hπ
  map_add' F G := evalPair_injective r D π hπ <| by
    rw [map_add, evalPair_comulAux, evalPair_comulAux, evalPair_comulAux]
    funext g₁ g₂
    simp only [comulValue, add_apply, map_add, Pi.add_apply]
  map_smul' c F := evalPair_injective r D π hπ <| by
    rw [map_smul, evalPair_comulAux, evalPair_comulAux]
    funext g₁ g₂
    simp only [comulValue, smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The comultiplication under pointwise evaluation of tensors:
`(Δ F)(γ₁, γ₂) = Δ_H(∑_m σ_m(π γ₁, π γ₂) F(γ₁ γ₂)_m)`. -/
theorem evalPair_comul (F : ProfiniteDoubleTwist r D π hπ) (g₁ g₂ : Γ) :
    evalPair r D π hπ (comul r D π hπ F) g₁ g₂ =
      Coalgebra.comul (R := R) (weightScale (coaction r).toLinearMap
        (fun m => (D.σ m (π g₁) (π g₂) : R)) (F (g₁ * g₂))) :=
  congrFun (congrFun (evalPair_comulAux r D π hπ F) g₁) g₂

theorem comul_comp_inflate (U : Level π) :
    comul r D π hπ ∘ₗ (inflate r D π hπ U).toLinearMap =
      TensorProduct.map (inflate r D π hπ U).toLinearMap (inflate r D π hπ U).toLinearMap ∘ₗ
        doubleTwistComul r _ :=
  LinearMap.ext fun F => evalPair_injective r D π hπ <| funext fun g₁ => funext fun g₂ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, evalPair_comul,
      evalPair_map_inflate_doubleTwistComul]
    rfl

/-- The counit `F ↦ ε_H(F(1))`. -/
def counit : ProfiniteDoubleTwist r D π hπ →ₗ[R] R :=
  Coalgebra.counit (R := R) (A := H) ∘ₗ evalAt r D π hπ 1

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem counit_apply (F : ProfiniteDoubleTwist r D π hπ) :
    counit r D π hπ F = Coalgebra.counit (R := R) (F 1) :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem counit_comp_inflate (U : Level π) :
    counit r D π hπ ∘ₗ (inflate r D π hπ U).toLinearMap = doubleTwistCounit r _ :=
  rfl

/-- The function `γ ↦ S_H(∑_m κ_m(π γ) F(γ⁻¹)_m)`. -/
def antipodeAux (F : ProfiniteDoubleTwist r D π hπ) : ProfiniteDoubleTwist r D π hπ :=
  (⟨fun g => HopfAlgebra.antipode R (weightScale (coaction r).toLinearMap
      (fun m => (D.antipodeScalar m (π g) : R)) (F g⁻¹)),
    ((isLocallyConstant_of_isOpen_ker π hπ).prodMk
      ((LocallyConstant.isLocallyConstant (toLocallyConstant r D π hπ F)).comp_continuous
        continuous_inv)).comp
      fun p => HopfAlgebra.antipode R (weightScale (coaction r).toLinearMap
        (fun m => (D.antipodeScalar m p.1 : R)) p.2)⟩ : LocallyConstant Γ H)

/-- The antipode `F ↦ (γ ↦ S_H(∑_m κ_m(π γ) F(γ⁻¹)_m))`. -/
def antipode : ProfiniteDoubleTwist r D π hπ →ₗ[R] ProfiniteDoubleTwist r D π hπ where
  toFun := antipodeAux r D π hπ
  map_add' F G := ext r D π hπ fun g => by
    simp only [antipodeAux, add_apply, map_add]
    rfl
  map_smul' c F := ext r D π hπ fun g => by
    simp only [antipodeAux, smul_apply, map_smul, RingHom.id_apply]
    rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem antipode_apply (F : ProfiniteDoubleTwist r D π hπ) (g : Γ) :
    antipode r D π hπ F g = HopfAlgebra.antipode R (weightScale (coaction r).toLinearMap
      (fun m => (D.antipodeScalar m (π g) : R)) (F g⁻¹)) :=
  rfl

omit [TotallyDisconnectedSpace Γ] in
theorem antipode_comp_inflate (U : Level π) :
    antipode r D π hπ ∘ₗ (inflate r D π hπ U).toLinearMap =
      (inflate r D π hπ U).toLinearMap ∘ₗ doubleTwistAntipode r _ :=
  LinearMap.ext fun F => ext r D π hπ fun g => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, antipode_apply, AlgHom.toLinearMap_apply,
      inflate_apply]
    show _ = evalFibre r _ (g : U.Quotient) (doubleTwistAntipode r _ F)
    rw [evalFibre_doubleTwistAntipode]
    simp only [DoubleTwistDatum.comap_antipodeScalar, levelHom_mk]
    rfl

/-! #### The Hopf algebra -/

section Hopf

variable [Fact (IsCentral r)]

/-- The Hopf algebra structure of the double twist over the finite quotient at a level, from
the proved double-twist axioms. -/
private local instance levelHopfAlgebra (U : Level π) :
    HopfAlgebra R (DoubleTwist r (D.comap (levelHom U))) :=
  DoubleTwist.hopfAlgebra (doubleTwistCoalgebraStatement R M H U.Quotient r Fact.out _)
    (doubleTwistBialgebra R M H U.Quotient r Fact.out _)
    (doubleTwistAntipodeStatement R M H U.Quotient r Fact.out _)

theorem isHopfExhaustion :
    HopfAlgebra.IsHopfExhaustion (fun U : Level π => DoubleTwist r (D.comap (levelHom U)))
      (fun U => inflate r D π hπ U) (comul r D π hπ) (counit r D π hπ) (antipode r D π hπ) where
  comul_comp := fun U => comul_comp_inflate r D π hπ U
  counit_comp := fun U => counit_comp_inflate r D π hπ U
  antipode_comp := fun U => antipode_comp_inflate r D π hπ U
  exists_mem_range := fun F G => by
    obtain ⟨U, hU⟩ := exists_level r D π hπ F
    obtain ⟨W, hW⟩ := exists_level r D π hπ G
    exact ⟨U.inf W, restrict r D π hπ _ F, restrict r D π hπ _ G,
      inflate_restrict r D π hπ (hU.inf_left W), inflate_restrict r D π hπ (hW.inf_right U)⟩

omit [Fact (IsCentral r)] in
/-- The Hopf algebra structure of the double twist over `Γ`, for a central `r`. -/
abbrev hopfAlgebra (hr : IsCentral r) : HopfAlgebra R (ProfiniteDoubleTwist r D π hπ) :=
  haveI : Fact (IsCentral r) := ⟨hr⟩
  HopfAlgebra.hopfAlgebraOfExhaustion (isHopfExhaustion r D π hπ)

end Hopf

theorem hopfAlgebra_comul (hr : IsCentral r) :
    (hopfAlgebra r D π hπ hr).comul = comul r D π hπ :=
  rfl

theorem hopfAlgebra_counit (hr : IsCentral r) :
    (hopfAlgebra r D π hπ hr).counit = counit r D π hπ :=
  rfl

theorem hopfAlgebra_antipode (hr : IsCentral r) :
    (hopfAlgebra r D π hπ hr).antipode = antipode r D π hπ :=
  rfl

/-! #### Pure tensors -/

/-- The `R`-linear isomorphism `LocallyConstant Γ R ⊗[R] H ≃ ProfiniteDoubleTwist r D π hπ`,
`f ⊗ x ↦ (γ ↦ f(γ) x)`. -/
def tensorEquiv : LocallyConstant Γ R ⊗[R] H ≃ₗ[R] ProfiniteDoubleTwist r D π hπ :=
  (locallyConstantTensorEquiv R Γ H).trans (toLocallyConstant r D π hπ).symm

@[simp]
theorem tensorEquiv_tmul (f : LocallyConstant Γ R) (x : H) (g : Γ) :
    tensorEquiv r D π hπ (f ⊗ₜ x) g = f g • x :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- The locally constant function `γ ↦ τ_{π γ}(a, b)`. -/
def twistFunction (a b : M) : LocallyConstant Γ R :=
  ⟨fun g => (D.τ (π g) a b : R),
    (isLocallyConstant_of_isOpen_ker π hπ).comp fun e => (D.τ e a b : R)⟩

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem twistFunction_apply (a b : M) (g : Γ) :
    twistFunction D π hπ a b g = (D.τ (π g) a b : R) :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- The locally constant function `γ ↦ κ_m(π γ)` of the antipode. -/
def antipodeFunction (m : M) : LocallyConstant Γ R :=
  ⟨fun g => (D.antipodeScalar m (π g) : R),
    (isLocallyConstant_of_isOpen_ker π hπ).comp fun e => (D.antipodeScalar m e : R)⟩

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem antipodeFunction_apply (m : M) (g : Γ) :
    antipodeFunction D π hπ m g = (D.antipodeScalar m (π g) : R) :=
  rfl

/-- The product of pure tensors: for `x` of weight `m` and `y` of weight `m'`,
`(f ⊗ x)(g ⊗ y) = τ(m, m') f g ⊗ x y` with `τ(m, m')(γ) = τ_{π γ}(m, m')`. -/
theorem tensorEquiv_tmul_mul_tensorEquiv_tmul {m m' : M} (f g : LocallyConstant Γ R) {x y : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap m)
    (hy : y ∈ weightSubmodule (coaction r).toLinearMap m') :
    tensorEquiv r D π hπ (f ⊗ₜ x) * tensorEquiv r D π hπ (g ⊗ₜ y) =
      tensorEquiv r D π hπ ((twistFunction D π hπ m m' * f * g) ⊗ₜ (x * y)) := by
  ext γ
  rw [mul_apply, tensorEquiv_tmul, tensorEquiv_tmul, tensorEquiv_tmul, LinearMap.map_smul₂,
    map_smul, twistMul_of_mem hx hy, smul_smul, smul_smul, LocallyConstant.mul_apply,
    LocallyConstant.mul_apply, twistFunction_apply]
  congr 1
  ring

/-- The comultiplication of a pure tensor under pointwise evaluation: for `x` of weight `m`,
`Δ(f ⊗ x)(γ₁, γ₂) = σ_m(π γ₁, π γ₂) f(γ₁ γ₂) Δ_H(x)`. -/
theorem evalPair_comul_tensorEquiv_tmul {m : M} (f : LocallyConstant Γ R) {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap m) (g₁ g₂ : Γ) :
    evalPair r D π hπ (comul r D π hπ (tensorEquiv r D π hπ (f ⊗ₜ x))) g₁ g₂ =
      ((D.σ m (π g₁) (π g₂) : R) * f (g₁ * g₂)) • Coalgebra.comul (R := R) x := by
  rw [evalPair_comul, tensorEquiv_tmul, map_smul, weightScale_of_mem _ _ hx, smul_smul, map_smul]
  congr 1
  ring

/-- The counit of a pure tensor: `ε(f ⊗ x) = f(1) ε_H(x)`. -/
theorem counit_tensorEquiv_tmul (f : LocallyConstant Γ R) (x : H) :
    counit r D π hπ (tensorEquiv r D π hπ (f ⊗ₜ x)) = f 1 * Coalgebra.counit (R := R) x := by
  rw [counit_apply, tensorEquiv_tmul, map_smul, smul_eq_mul]

/-- The antipode of a pure tensor: for `x` of weight `m`,
`S(f ⊗ x) = κ_m f(·⁻¹) ⊗ S_H(x)` with `κ_m(γ) = κ_m(π γ)`. -/
theorem antipode_tensorEquiv_tmul {m : M} (f : LocallyConstant Γ R) {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap m) :
    antipode r D π hπ (tensorEquiv r D π hπ (f ⊗ₜ x)) =
      tensorEquiv r D π hπ ((antipodeFunction D π hπ m *
        f.comap ⟨fun g => g⁻¹, continuous_inv⟩) ⊗ₜ HopfAlgebra.antipode R x) := by
  ext γ
  rw [antipode_apply, tensorEquiv_tmul, tensorEquiv_tmul, map_smul, weightScale_of_mem _ _ hx,
    map_smul, map_smul, smul_smul, LocallyConstant.mul_apply, LocallyConstant.coe_comap_apply,
    antipodeFunction_apply]
  congr 1
  exact mul_comm _ _

/-! #### Evaluation at the identity, constants and pull-back -/

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- Evaluation at the identity `F ↦ F(1)`, an algebra homomorphism to `H`. -/
def fibreOne : ProfiniteDoubleTwist r D π hπ →ₐ[R] H where
  toFun F := F 1
  map_one' := rfl
  map_mul' F G := by
    show twistMul (coaction r) (fun a b => (D.τ (π 1) a b : R)) (F 1) (G 1) = F 1 * G 1
    simp only [map_one, D.τ_one, Units.val_one]
    exact twistMul_one_cocycle (isComodule_coaction r) _ _
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem fibreOne_apply (F : ProfiniteDoubleTwist r D π hπ) : fibreOne r D π hπ F = F 1 :=
  rfl

/-- Evaluation at the identity is compatible with the comultiplications. -/
theorem map_fibreOne_comul (F : ProfiniteDoubleTwist r D π hπ) :
    TensorProduct.map (fibreOne r D π hπ).toLinearMap (fibreOne r D π hπ).toLinearMap
      (comul r D π hπ F) = Coalgebra.comul (R := R) (fibreOne r D π hπ F) := by
  change evalPair r D π hπ (comul r D π hπ F) 1 1 = _
  rw [evalPair_comul, mul_one]
  simp only [map_one, D.σ_one_left, Units.val_one]
  rw [weightScale_one]
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- The counit is the counit of `H` after evaluation at the identity. -/
theorem counit_eq_counit_comp_fibreOne :
    counit r D π hπ = Coalgebra.counit (R := R) (A := H) ∘ₗ (fibreOne r D π hπ).toLinearMap :=
  rfl

/-- The constant functions `f ↦ f ⊗ 1 = (γ ↦ f(γ) • 1)`, an algebra homomorphism from the
locally constant functions with their pointwise product. -/
def constMap : LocallyConstant Γ R →ₐ[R] ProfiniteDoubleTwist r D π hπ where
  toFun f := tensorEquiv r D π hπ (f ⊗ₜ 1)
  map_one' := ext r D π hπ fun g => by
    rw [tensorEquiv_tmul, LocallyConstant.one_apply, one_smul, one_apply]
  map_mul' f g := by
    rw [tensorEquiv_tmul_mul_tensorEquiv_tmul r D π hπ f g (one_mem_weightSubmodule (coaction r))
      (one_mem_weightSubmodule (coaction r)), mul_one]
    refine ext r D π hπ fun γ => ?_
    rw [tensorEquiv_tmul, tensorEquiv_tmul, LocallyConstant.mul_apply, LocallyConstant.mul_apply,
      LocallyConstant.mul_apply, twistFunction_apply, D.τ_zero_zero, Units.val_one, one_mul]
  map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
  map_add' f g := by rw [TensorProduct.add_tmul, map_add]
  commutes' c := ext r D π hπ fun g => by
    rw [tensorEquiv_tmul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LocallyConstant.smul_apply, LocallyConstant.one_apply, smul_eq_mul, mul_one]
    rfl

@[simp]
theorem constMap_apply (f : LocallyConstant Γ R) (g : Γ) : constMap r D π hπ f g = f g • 1 :=
  rfl

/-- The comultiplication of a constant function: `Δ(f ⊗ 1)(γ₁, γ₂) = f(γ₁ γ₂) (1 ⊗ 1)`. -/
theorem evalPair_comul_constMap (f : LocallyConstant Γ R) (g₁ g₂ : Γ) :
    evalPair r D π hπ (comul r D π hπ (constMap r D π hπ f)) g₁ g₂ =
      f (g₁ * g₂) • (1 : H ⊗[R] H) := by
  rw [constMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    evalPair_comul_tensorEquiv_tmul r D π hπ f (one_mem_weightSubmodule (coaction r)),
    D.σ_zero, Units.val_one, one_mul, Bialgebra.comul_one]

/-- The counit of a constant function: `ε(f ⊗ 1) = f(1)`. -/
theorem counit_constMap (f : LocallyConstant Γ R) : counit r D π hπ (constMap r D π hπ f) = f 1 := by
  rw [constMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    counit_tensorEquiv_tmul, Bialgebra.counit_one, mul_one]

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- Pull-back along `π`: `F ↦ F ∘ π`, an algebra homomorphism from the double twist over `E`. -/
def pullback : DoubleTwist r D →ₐ[R] ProfiniteDoubleTwist r D π hπ where
  toFun F := (⟨fun g => evalFibre r D (π g) F,
    (isLocallyConstant_of_isOpen_ker π hπ).comp fun e => evalFibre r D e F⟩ : LocallyConstant Γ H)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem pullback_apply (F : DoubleTwist r D) (g : Γ) :
    pullback r D π hπ F g = evalFibre r D (π g) F :=
  rfl

/-- Pull-back along `π` is compatible with the comultiplications. -/
theorem comul_pullback [Fintype E] [DecidableEq E] (F : DoubleTwist r D) :
    comul r D π hπ (pullback r D π hπ F) =
      TensorProduct.map (pullback r D π hπ).toLinearMap (pullback r D π hπ).toLinearMap
        (doubleTwistComul r D F) := by
  refine evalPair_injective r D π hπ (funext fun g₁ => funext fun g₂ => ?_)
  rw [evalPair_comul, evalPair_apply, TensorProduct.map_map]
  change _ = TensorProduct.map (evalFibre r D (π g₁)) (evalFibre r D (π g₂))
    (doubleTwistComul r D F)
  rw [map_evalFibre_doubleTwistComul, ← map_mul]
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- Pull-back along `π` is compatible with the counits. -/
theorem counit_pullback (F : DoubleTwist r D) :
    counit r D π hπ (pullback r D π hπ F) = doubleTwistCounit r D F := by
  rw [counit_apply, pullback_apply, map_one]
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
/-- Evaluation at the identity after pull-back is evaluation at the identity fibre. -/
theorem fibreOne_pullback (F : DoubleTwist r D) :
    fibreOne r D π hπ (pullback r D π hπ F) = evalFibre r D 1 F := by
  rw [fibreOne_apply, pullback_apply, map_one]

end ProfiniteDoubleTwist

end Profinite

end Langlands.RingTheory.GroupAlgebraComodule
