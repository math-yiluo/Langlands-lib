import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityStatement
import Langlands.Covering.KazhdanPatterson.KPScalarValueBounds
import Langlands.Covering.KazhdanPatterson.KPUnramifiedWeylTwist

/-! # Laurent families of genuine intertwiners and their composition -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open GeneralLinear.PositiveSpherical (maximalCompact)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurent_eq_zero_of_eval_on_open)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Finite Laurent functions on the parameter torus -/

/-- A function on `(ℂˣ)ʳ` given by one finite Laurent polynomial. -/
def IsFiniteLaurentFunction {r : ℕ} (φ : (Fin r → ℂˣ) → ℂ) : Prop :=
  ∃ p : AddMonoidAlgebra ℂ (Fin r → ℤ), ∀ z, φ z = finiteLaurentEvaluation z p

namespace IsFiniteLaurentFunction

variable {r : ℕ} {φ ψ : (Fin r → ℂˣ) → ℂ}

theorem const (c : ℂ) : IsFiniteLaurentFunction (fun _ : Fin r → ℂˣ => c) :=
  ⟨algebraMap ℂ _ c, fun z => ((finiteLaurentEvaluation z).commutes c).symm⟩

theorem add (hφ : IsFiniteLaurentFunction φ) (hψ : IsFiniteLaurentFunction ψ) :
    IsFiniteLaurentFunction (fun z => φ z + ψ z) := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  exact ⟨p + q, fun z => by beta_reduce; rw [map_add, hp, hq]⟩

theorem mul (hφ : IsFiniteLaurentFunction φ) (hψ : IsFiniteLaurentFunction ψ) :
    IsFiniteLaurentFunction (fun z => φ z * ψ z) := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  exact ⟨p * q, fun z => by beta_reduce; rw [map_mul, hp, hq]⟩

theorem sub (hφ : IsFiniteLaurentFunction φ) (hψ : IsFiniteLaurentFunction ψ) :
    IsFiniteLaurentFunction (fun z => φ z - ψ z) := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  exact ⟨p - q, fun z => by beta_reduce; rw [map_sub, hp, hq]⟩

theorem sum {ι : Type*} (S : Finset ι) {φ : ι → (Fin r → ℂˣ) → ℂ}
    (h : ∀ i ∈ S, IsFiniteLaurentFunction (φ i)) :
    IsFiniteLaurentFunction (fun z => ∑ i ∈ S, φ i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (r := r) 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A Laurent monomial. -/
theorem monomial (m : Fin r → ℤ) :
    IsFiniteLaurentFunction (fun z => ((∏ i, z i ^ m i : ℂˣ) : ℂ)) :=
  ⟨AddMonoidAlgebra.single m 1, fun z => by
    simp only [Plancherel.finiteLaurentEvaluation_single, one_mul, Units.coe_prod]⟩

/-- Permuting the variables preserves finite Laurent functions. -/
theorem comp_perm (π : Fin r ≃ Fin r) (hφ : IsFiniteLaurentFunction φ) :
    IsFiniteLaurentFunction (fun z => φ (fun i => z (π i))) := by
  obtain ⟨p, hp⟩ := hφ
  have key : ∀ p : AddMonoidAlgebra ℂ (Fin r → ℤ), ∃ q : AddMonoidAlgebra ℂ (Fin r → ℤ),
      ∀ z, finiteLaurentEvaluation (fun i => z (π i)) p = finiteLaurentEvaluation z q := by
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun z => by simp⟩
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', fun z => by rw [map_add, map_add, hp', hq']⟩
    | single m a =>
      refine ⟨AddMonoidAlgebra.single (fun j => m (π.symm j)) a, fun z => ?_⟩
      rw [Plancherel.finiteLaurentEvaluation_single, Plancherel.finiteLaurentEvaluation_single,
        ← Equiv.prod_comp π (fun j => ((z j ^ m (π.symm j) : ℂˣ) : ℂ))]
      simp only [Equiv.symm_apply_apply]
  obtain ⟨q, hq⟩ := key p
  exact ⟨q, fun z => (hp _).trans (hq z)⟩

/-- Two finite Laurent functions agreeing on a nonempty open set agree everywhere. -/
theorem eq_of_eqOn_open (hφ : IsFiniteLaurentFunction φ) (hψ : IsFiniteLaurentFunction ψ)
    {U : Set (Fin r → ℂˣ)} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ z ∈ U, φ z = ψ z) :
    φ = ψ := by
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨q, hq⟩ := hψ
  have he := finiteLaurent_eq_zero_of_eval_on_open (p - q) hU hne (by
    intro z hz
    rw [map_sub, ← hp, ← hq, h z hz, sub_self])
  funext z
  rw [hp, hq, sub_eq_zero.mp he]

end IsFiniteLaurentFunction

/-! ### Finite determination of fixed vectors by scalar values -/

section Determination

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

private theorem scalarValue_zero (x : σ.Extension) :
    P.scalarValue hn (0 : letI := D.topology; (P.principalSeries hn).obj) x = 0 :=
  rfl

private theorem scalarValue_add (f g : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    P.scalarValue hn (f + g) x = P.scalarValue hn f x + P.scalarValue hn g x :=
  rfl

private theorem scalarValue_smul (c : ℂ) (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) :
    P.scalarValue hn (c • f) x = c * P.scalarValue hn f x :=
  rfl

private theorem scalarValue_sum {ι : Type*} (S : Finset ι)
    (f : ι → letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    P.scalarValue hn (∑ i ∈ S, f i) x = ∑ i ∈ S, P.scalarValue hn (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact P.scalarValue_zero hn x
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, P.scalarValue_add hn, ih]

/-- Scalar values of vectors with right `U`-invariant scalar values are determined by finitely
    many of them: by the Iwasawa decomposition every point is `u a c` with `c` in a compact set,
    which finitely many right `U`-cosets cover. -/
theorem exists_finset_eq_zero_of_scalarValue :
    letI := D.topology
    ∀ U : OpenSubgroup σ.Extension, ∃ X : Finset σ.Extension,
      ∀ f : (P.principalSeries hn).obj,
        (∀ k ∈ U, ∀ x, P.scalarValue hn f (x * k) = P.scalarValue hn f x) →
        (∀ x ∈ X, P.scalarValue hn f x = 0) → f = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro U
  obtain ⟨π₀, hπ₀, hπ₁⟩ := FML.ord_surjective_nonzero F 1
  let π : Fˣ := Units.mk0 π₀ hπ₀
  have hπ : FML.ord F (π : F) = 1 := hπ₁
  have hC := P.isCompact_cosetCompact hn
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun c : P.cosetCompact => (fun y => (c : σ.Extension)⁻¹ * y) ⁻¹' (U : Set σ.Extension))
    (fun c => U.isOpen.preimage (continuous_const.mul continuous_id))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
      change (y : σ.Extension)⁻¹ * y ∈ U
      rw [inv_mul_cancel]
      exact one_mem U⟩)
  refine ⟨t.map (Function.Embedding.subtype _), ?_⟩
  intro f hU hX
  apply P.scalarValue_injective hn
  funext y
  rw [scalarValue_zero]
  obtain ⟨u, hu, a, j, k, hk, hy, -⟩ := P.exists_decomposition hn hπ y
  have hc := P.mem_cosetCompact j hk
  obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.mp (ht hc)
  have hci' : (i : σ.Extension)⁻¹ *
      (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k) ∈ U :=
    hci
  have h0 : P.scalarValue hn f
      (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k) = 0 := by
    rw [← mul_inv_cancel_left (i : σ.Extension)
      (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k),
      hU _ hci', hX]
    exact Finset.mem_map_of_mem _ hi
  have hn0 := P.nnnorm_scalarValue_mul hn f hu a
    (((P.cosetRep j : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * k)
  rw [h0, nnnorm_zero, mul_zero, ← hy] at hn0
  exact nnnorm_eq_zero.mp hn0

/-- Vectors with right `U`-invariant scalar values are combinations of finitely many fixed
    vectors, with their scalar values at finitely many points as coefficients. -/
theorem exists_scalarValue_expansion :
    letI := D.topology
    ∀ U : OpenSubgroup σ.Extension, ∃ (X : Finset σ.Extension)
      (e : σ.Extension → (P.principalSeries hn).obj),
      ∀ f : (P.principalSeries hn).obj,
        (∀ k ∈ U, ∀ x, P.scalarValue hn f (x * k) = P.scalarValue hn f x) →
        f = ∑ x ∈ X, P.scalarValue hn f x • e x := by
  let : TopologicalSpace σ.Extension := D.topology
  intro U
  classical
  obtain ⟨X, hX⟩ := P.exists_finset_eq_zero_of_scalarValue hn U
  let V : Submodule ℂ (P.principalSeries hn).obj :=
    { carrier := {f | ∀ k ∈ U, ∀ x, P.scalarValue hn f (x * k) = P.scalarValue hn f x}
      add_mem' := by
        intro f g hf hg k hk x
        simp only [scalarValue_add, hf k hk x, hg k hk x]
      zero_mem' := by
        intro k _ x
        simp only [scalarValue_zero]
      smul_mem' := by
        intro c f hf k hk x
        simp only [scalarValue_smul, hf k hk x] }
  let L : V →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f x => P.scalarValue hn f.val x
      map_add' := fun f g => by funext x; exact scalarValue_add hn P _ _ _
      map_smul' := fun c f => by funext x; exact scalarValue_smul hn P _ _ _ }
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    apply hX f.val f.property
    intro x hx
    exact congrFun hf ⟨x, hx⟩
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective L hL
  refine ⟨X, fun x => if hx : x ∈ X then (M (Pi.single ⟨x, hx⟩ 1)).val else 0, ?_⟩
  intro f hf
  have hv : (⟨f, hf⟩ : V) = M (L ⟨f, hf⟩) := by
    rw [← LinearMap.comp_apply, hM, LinearMap.id_apply]
  have hsum : L ⟨f, hf⟩ = ∑ x : X, L ⟨f, hf⟩ x • (Pi.single x 1 : X → ℂ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg Subtype.val hv
  rw [hsum, map_sum] at h
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul] at h
  rw [← Finset.sum_attach X]
  convert h using 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [x.property, ↓reduceDIte]
  rfl

end KPPrincipalSeriesCharacter

end Determination

/-! ### Transport of targets -/

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Transport of the target of an intertwiner along an equality of inducing data. Kept as a
    separate definition, so that two transported intertwiners are compared through the data,
    the equality proof and the transported intertwiner. -/
def KPPrincipalSeriesIntertwiner.castTarget {A B B' : KPPrincipalSeriesCharacter σ D ε}
    (e : B = B') (J : KPPrincipalSeriesIntertwiner hn A B) : KPPrincipalSeriesIntertwiner hn A B' :=
  Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn A) J e

namespace KPPrincipalSeriesIntertwiner

theorem castTarget_self {A B : KPPrincipalSeriesCharacter σ D ε} (e : B = B)
    (J : KPPrincipalSeriesIntertwiner hn A B) : castTarget hn e J = J :=
  rfl

theorem castTarget_eq_eqNdrec {A B B' : KPPrincipalSeriesCharacter σ D ε} (e : B = B')
    (J : KPPrincipalSeriesIntertwiner hn A B) :
    castTarget hn e J = Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn A) J e :=
  rfl

theorem castTarget_comp {A B C C' : KPPrincipalSeriesCharacter σ D ε} (e : C = C')
    (J : KPPrincipalSeriesIntertwiner hn B C) (K : KPPrincipalSeriesIntertwiner hn A B) :
    castTarget hn e (J.comp K) = (castTarget hn e J).comp K := by
  subst e
  rfl

theorem castTarget_smul {A B B' : KPPrincipalSeriesCharacter σ D ε} (e : B = B') (a : ℂ)
    (J : KPPrincipalSeriesIntertwiner hn A B) :
    castTarget hn e (a • J) = a • castTarget hn e J := by
  subst e
  rfl

/-- Transport of the target does not change scalar values. -/
theorem scalarValue_castTarget_apply {A B B' : KPPrincipalSeriesCharacter σ D ε} (e : B = B')
    (J : KPPrincipalSeriesIntertwiner hn A B) (f : letI := D.topology; (A.principalSeries hn).obj)
    (x : σ.Extension) :
    B'.scalarValue hn (castTarget hn e J f) x = B.scalarValue hn (J f) x := by
  subst e
  rfl

end KPPrincipalSeriesIntertwiner

end Transport

/-! ### Laurent families of intertwiners -/

section Families

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) (hn : (n : F) ≠ 0)

/-- The unramified sections preserve right invariance of scalar values under elements of the
    integral subgroup. -/
theorem KPPrincipalSeriesCharacter.unramifiedSectionEquiv_scalarValue_mul_integral
    (P : KPPrincipalSeriesCharacter σ D ε) (z : Fin (s + 1) → ℂˣ)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x k : σ.Extension)
    (hk : projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s)
    (hf : P.scalarValue hn f (x * k) = P.scalarValue hn f x) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z f) (x * k) =
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z f) x := by
  rw [P.unramifiedSectionEquiv_scalarValue, P.unramifiedSectionEquiv_scalarValue, hf,
    kpUnramifiedMultiplier, kpUnramifiedMultiplier, map_mul,
    kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ hk]

/-- An intertwiner preserves right invariance of scalar values under one element. -/
theorem KPPrincipalSeriesCharacter.scalarValue_intertwiner_mul {A B : KPPrincipalSeriesCharacter σ D ε}
    (J : KPPrincipalSeriesIntertwiner hn A B) (f : letI := D.topology; (A.principalSeries hn).obj)
    (k : σ.Extension) (hf : ∀ y, A.scalarValue hn f (y * k) = A.scalarValue hn f y)
    (y : σ.Extension) :
    B.scalarValue hn (J f) (y * k) = B.scalarValue hn (J f) y := by
  let : TopologicalSpace σ.Extension := D.topology
  have hfix : (A.principalSeries hn).obj.representation k f = f := by
    apply A.scalarValue_injective hn
    funext y'
    exact hf y'
  rw [← B.scalarValue_action hn k y (J f), ← Representation.IntertwiningMap.isIntertwining, hfix]

/-- A family of intertwiners out of the unramified twists of `P` is Laurent if, for every vector
    of the original principal series and every point, the scalar value of the image of its
    unramified section is a finite Laurent function of the parameters. -/
def IsKPLaurentIntertwinerFamily (P : KPPrincipalSeriesCharacter σ D ε)
    (T : (Fin (s + 1) → ℂˣ) → KPPrincipalSeriesCharacter σ D ε)
    (R : ∀ z, KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z) (T z)) : Prop :=
  letI := D.topology
  ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
    IsFiniteLaurentFunction (fun z =>
      (T z).scalarValue hn (R z (P.unramifiedSectionEquiv hϖ hn z f)) x)

/-- Transport of the targets of a Laurent family along equalities of inducing data. -/
theorem IsKPLaurentIntertwinerFamily.castTarget {P : KPPrincipalSeriesCharacter σ D ε}
    {T T' : (Fin (s + 1) → ℂˣ) → KPPrincipalSeriesCharacter σ D ε}
    {R : ∀ z, KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z) (T z)}
    (e : ∀ z, T z = T' z) (h : IsKPLaurentIntertwinerFamily hϖ hn P T R) :
    IsKPLaurentIntertwinerFamily hϖ hn P T'
      (fun z => KPPrincipalSeriesIntertwiner.castTarget hn (e z) (R z)) := by
  intro f x
  obtain ⟨p, hp⟩ := h f x
  exact ⟨p, fun z =>
    (KPPrincipalSeriesIntertwiner.scalarValue_castTarget_apply hn (e z) (R z) _ x).trans (hp z)⟩

/-- Two Laurent families with the same targets which agree on a nonempty open set of parameters
    agree everywhere. -/
theorem IsKPLaurentIntertwinerFamily.eq_of_eqOn {P : KPPrincipalSeriesCharacter σ D ε}
    {T : (Fin (s + 1) → ℂˣ) → KPPrincipalSeriesCharacter σ D ε}
    {R R' : ∀ z, KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z) (T z)}
    (h : IsKPLaurentIntertwinerFamily hϖ hn P T R) (h' : IsKPLaurentIntertwinerFamily hϖ hn P T R')
    {U : Set (Fin (s + 1) → ℂˣ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hRR : ∀ z ∈ U, R z = R' z) : R = R' := by
  let : TopologicalSpace σ.Extension := D.topology
  funext z
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨f, rfl⟩ := (P.unramifiedSectionEquiv hϖ hn z).surjective v
  apply (T z).scalarValue_injective hn
  funext x
  have he := IsFiniteLaurentFunction.eq_of_eqOn_open (h f x) (h' f x) hU hne fun z' hz' =>
    congrArg (fun I : KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z') (T z') =>
        (T z').scalarValue hn (I (P.unramifiedSectionEquiv hϖ hn z' f)) x) (hRR z' hz')
  exact congrFun he z

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse Iwasawa multiplier at permuted parameters is a Laurent monomial. -/
theorem isFiniteLaurentFunction_kpUnramifiedMultiplier_inv (π : Fin (s + 1) ≃ Fin (s + 1))
    (y : σ.Extension) :
    IsFiniteLaurentFunction (fun z : Fin (s + 1) → ℂˣ =>
      ((kpUnramifiedMultiplier hϖ (fun i => z (π i)) y : ℂˣ) : ℂ)⁻¹) := by
  obtain ⟨p, hp⟩ := IsFiniteLaurentFunction.comp_perm π
    (IsFiniteLaurentFunction.monomial
      (fun i => -GeneralLinear.Iwasawa.exponent hϖ (projection σ y) i))
  refine ⟨p, fun z => Eq.trans ?_ (hp z)⟩
  simp only [kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier, zpow_neg,
    Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

/-- Composition of Laurent families. The second family is evaluated at the permuted parameters
    for which its source is the target of the first. The proof expands the intermediate vectors,
    whose scalar values are invariant under one open subgroup for all parameters, in finitely many
    fixed vectors with their scalar values as coefficients. -/
theorem IsKPLaurentIntertwinerFamily.comp {P Q : KPPrincipalSeriesCharacter σ D ε}
    {T₁ T₂ : (Fin (s + 1) → ℂˣ) → KPPrincipalSeriesCharacter σ D ε}
    {R₁ : ∀ z, KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ Q z) (T₁ z)}
    {R₂ : ∀ z, KPPrincipalSeriesIntertwiner hn
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z) (T₂ z)}
    (π : Fin (s + 1) ≃ Fin (s + 1))
    (hT : ∀ z, T₂ z = KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ Q
      (fun i => z (π i)))
    (h₁ : IsKPLaurentIntertwinerFamily hϖ hn Q T₁ R₁)
    (h₂ : IsKPLaurentIntertwinerFamily hϖ hn P T₂ R₂) :
    IsKPLaurentIntertwinerFamily hϖ hn P (fun z => T₁ (fun i => z (π i)))
      (fun z => (R₁ (fun i => z (π i))).comp
        (KPPrincipalSeriesIntertwiner.castTarget hn (hT z) (R₂ z))) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f x
  obtain ⟨U₀, hU₀⟩ := P.scalarValue_exists_openSubgroup hn f
  let K : OpenSubgroup σ.Extension :=
    (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s).comap (projection σ)
      D.continuous_projection
  obtain ⟨X, e, he⟩ := Q.exists_scalarValue_expansion hn (U₀ ⊓ K)
  have hexp (z : Fin (s + 1) → ℂˣ) :
      (T₁ (fun i => z (π i))).scalarValue hn
          ((R₁ (fun i => z (π i))).comp
            (KPPrincipalSeriesIntertwiner.castTarget hn (hT z) (R₂ z))
            (P.unramifiedSectionEquiv hϖ hn z f)) x =
        ∑ y ∈ X, ((kpUnramifiedMultiplier hϖ (fun i => z (π i)) y : ℂˣ) : ℂ)⁻¹ *
          (T₂ z).scalarValue hn (R₂ z (P.unramifiedSectionEquiv hϖ hn z f)) y *
          (T₁ (fun i => z (π i))).scalarValue hn
            (R₁ (fun i => z (π i)) (Q.unramifiedSectionEquiv hϖ hn (fun i => z (π i)) (e y))) x := by
    obtain ⟨v, hva⟩ : ∃ v, KPPrincipalSeriesIntertwiner.castTarget hn (hT z) (R₂ z)
          (P.unramifiedSectionEquiv hϖ hn z f) =
        Q.unramifiedSectionEquiv hϖ hn (fun i => z (π i)) v :=
      ⟨_, (LinearEquiv.apply_symm_apply _ _).symm⟩
    have hvy (y : σ.Extension) : Q.scalarValue hn v y =
        ((kpUnramifiedMultiplier hϖ (fun i => z (π i)) y : ℂˣ) : ℂ)⁻¹ *
          (T₂ z).scalarValue hn (R₂ z (P.unramifiedSectionEquiv hϖ hn z f)) y := by
      have h := Q.unramifiedSectionEquiv_scalarValue hϖ hn (fun i => z (π i)) v y
      rw [← hva, KPPrincipalSeriesIntertwiner.scalarValue_castTarget_apply] at h
      rw [eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)]
      exact h.symm
    have hinv : ∀ k ∈ U₀ ⊓ K, ∀ y, Q.scalarValue hn v (y * k) = Q.scalarValue hn v y := by
      intro k hk y
      obtain ⟨hk₀, hkK⟩ := OpenSubgroup.mem_inf.mp hk
      have hkK' : projection σ k ∈
          Conductor.integralSubgroup (ValuativeRel.valuation F).integer s := hkK
      rw [hvy, hvy, kpUnramifiedMultiplier, kpUnramifiedMultiplier, map_mul,
        kpUnramifiedIwasawaMultiplier_mul_integral hϖ _ _ hkK',
        KPPrincipalSeriesCharacter.scalarValue_intertwiner_mul hn (R₂ z) _ k
          (fun y' => P.unramifiedSectionEquiv_scalarValue_mul_integral hϖ hn z f y' k hkK'
            (hU₀ ⟨k, hk₀⟩ y')) y]
    rw [Representation.IntertwiningMap.comp_apply, hva, he v hinv, map_sum, map_sum,
      KPPrincipalSeriesCharacter.scalarValue_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, map_smul, KPPrincipalSeriesCharacter.scalarValue_smul, hvy]
  obtain ⟨p, hp⟩ := IsFiniteLaurentFunction.sum X fun y _ =>
    ((isFiniteLaurentFunction_kpUnramifiedMultiplier_inv hϖ π y).mul (h₂ f y)).mul
      (IsFiniteLaurentFunction.comp_perm π (h₁ (e y) x))
  exact ⟨p, fun z => (hexp z).trans (hp z)⟩

end Families

end Langlands.KazhdanPatterson
